# Algebra Phase 4D — Annihilators & Finitely Presented PID Module Duality
#
# Mathematical contracts:
# - For a subspace U <= V of a finite-dimensional vector space V, the annihilator
#     U^0 = { phi in V* : phi(u) = 0 for all u in U }
#   is computed exactly via GEN4C nullspace of C_U^T (where columns of C_U are the
#   basis coordinates of U in V's basis), with independent verification of:
#     (1) every basis functional of U^0 annihilates every basis vector of U;
#     (2) linear independence of the basis of U^0;
#     (3) completeness dim(U^0) = dim(V) - dim(U).
# - For a finitely presented R-module M = R^m / im(A) over an EffectiveEuclideanDomain R
#   (Phase 4C), its dual module M* = Hom_R(M, R) is effectively represented by
#     M* = { f in R^m : A^T f = 0 } = ker(A^T),
#   computed via Phase 4C `pid_kernel_basis` (Smith Normal Form).
# - Torsion elements of M are annihilated by every f in Hom_R(M, R), so
#     M = R^s ⊕ T(M)  ==>  M* ≅ R^s  and  M** ≅ R^s.
#   The natural biduality map J_M : M -> M** has kernel equal to T(M) and is NOT
#   an isomorphism whenever M has nontrivial torsion (e.g. Z/6Z or Z ⊕ Z/6Z).

# ---------------------------------------------------------------------------
# 1. Subspace Annihilators U^0 <= V*
# ---------------------------------------------------------------------------

"""
    SubspaceAnnihilator

The annihilator `U⁰ = {φ ∈ V* : φ(u) = 0 ∀u ∈ U}` as a `VectorSubspace` of `V*`.
"""
struct SubspaceAnnihilator
    subspace::VectorSubspace
    dual_space::EffectiveDualSpace
    annihilator::VectorSubspace       # subspace of Vstar.space
    dim_V::Int
    dim_U::Int
    dim_annihilator::Int
    verified::Bool
    reason::String
end

Base.show(io::IO, ann::SubspaceAnnihilator) =
    print(io, "SubspaceAnnihilator(($(ann.subspace.name))⁰ ≤ $(ann.dual_space.name), dim=$(ann.dim_annihilator), verified=$(ann.verified))")

"""
    construct_annihilator(U::VectorSubspace, Vstar::EffectiveDualSpace) -> SubspaceAnnihilator

Constructs the annihilator `U⁰ ≤ V*` using exact GEN4C nullspace solving and
independently verifies annihilation, linear independence, and `dim U⁰ = dim V - dim U`.
"""
function construct_annihilator(
        U::VectorSubspace,
        Vstar::EffectiveDualSpace)::SubspaceAnnihilator
    U.ambient.space_id == Vstar.primal.space_id ||
        throw(ArgumentError("Subspace '$(U.name)' ambient space does not match primal of '$(Vstar.name)'."))

    d = Vstar.field
    B = Vstar.primal_basis
    n = length(B)
    k = subspace_dimension(U)

    # Rows of M are coordinates of basis vectors of U in B: M * c = 0 iff φ_c(u) = 0 ∀u ∈ U
    M = Matrix{Any}(undef, k, n)
    for i in 1:k
        ci = _p4d_coords_in_basis(B, U.basis.vectors[i])
        for j in 1:n
            M[i, j] = ci[j]
        end
    end

    ns_vecs = _p4d_nullspace_basis(d, M)
    ann_gens = Any[
        construct_linear_functional(Vstar, v; name="α_$(idx)")
        for (idx, v) in enumerate(ns_vecs)
    ]
    ann_sub = span_subspace(Vstar.space, ann_gens; name="($(U.name))⁰")
    ann = SubspaceAnnihilator(U, Vstar, ann_sub, n, k, subspace_dimension(ann_sub), false, "")
    chk = verify_annihilator(ann)
    return SubspaceAnnihilator(U, Vstar, ann_sub, n, k, subspace_dimension(ann_sub), chk.passed, chk.reason)
end

"""
    verify_annihilator(ann::SubspaceAnnihilator) -> NamedTuple

Independently verifies:
1. Every basis functional `φ ∈ U⁰` satisfies `φ(u) = 0` for every basis vector `u ∈ U`.
2. The basis of `U⁰` is linearly independent (`ann.annihilator.verified`).
3. Completeness: `dim U⁰ == dim V - dim U`.
"""
function verify_annihilator(ann::SubspaceAnnihilator)
    d = ann.dual_space.field
    U = ann.subspace
    for (i, φ) in enumerate(ann.annihilator.basis.vectors)
        for (j, u) in enumerate(U.basis.vectors)
            val = evaluate_functional(φ, u)
            if !coeff_iszero(d, val)
                return (passed=false,
                    reason="Annihilator basis functional $(i) does not annihilate U basis vector $(j): got $(val).")
            end
        end
    end
    if !ann.annihilator.verified
        return (passed=false, reason="Annihilator subspace basis is not verified linearly independent.")
    end
    expected_dim = ann.dim_V - ann.dim_U
    if ann.dim_annihilator != expected_dim
        return (passed=false,
            reason="Dimension mismatch: dim(U⁰)=$(ann.dim_annihilator) != dim(V)-dim(U)=$(expected_dim).")
    end
    return (passed=true,
        reason="Verified U⁰ annihilates U, is linearly independent, and satisfies dim(U⁰)=$(ann.dim_annihilator)=$(ann.dim_V)-$(ann.dim_U).")
end

"""
    verify_double_annihilator(U::VectorSubspace, J_V::DoubleDualNaturalMap) -> NamedTuple

Computes `U⁰ ≤ V*` and `(U⁰)⁰ ≤ V**` and independently verifies `J_V(U) = (U⁰)⁰`.
"""
function verify_double_annihilator(U::VectorSubspace, J_V::DoubleDualNaturalMap)
    U.ambient.space_id == J_V.primal.space_id ||
        throw(ArgumentError("Subspace U does not belong to J_V.primal."))
    ann1 = construct_annihilator(U, J_V.dual)
    ann2 = construct_annihilator(ann1.annihilator, J_V.double_dual)
    JV_U_gens = Any[J_V(u) for u in U.basis.vectors]
    JV_U = span_subspace(J_V.double_dual.space, JV_U_gens; name="J_V($(U.name))")
    eq1 = is_subspace_of(JV_U, ann2.annihilator)
    eq2 = is_subspace_of(ann2.annihilator, JV_U)
    ok = ann1.verified && ann2.verified && (eq1.is_subspace === true) && (eq2.is_subspace === true)
    return (passed=ok, ann1=ann1, ann2=ann2, image_JV_U=JV_U,
        reason=ok ? "Verified J_V(U) = (U⁰)⁰ (dim=$(subspace_dimension(U)))." :
                    "Double annihilator equality J_V(U) = (U⁰)⁰ failed.")
end

# ---------------------------------------------------------------------------
# 2. Finitely Presented PID Module Duality M* = Hom_R(M, R)
# ---------------------------------------------------------------------------

"""
    PIDModuleDual{E}

The dual module `M* = Hom_R(M, R)` of a finitely presented `R`-module `M = R^m / im(A)`
over an `EffectiveEuclideanDomain{E}`, represented by the exact free `R`-basis of
`ker(A^T) ⊆ R^m` computed via Phase 4C Smith Normal Form.
"""
struct PIDModuleDual{E}
    primal::FinitelyPresentedModule{E}
    primal_decomp::PIDModuleDecomposition{E}
    ring::EffectiveEuclideanDomain{E}
    dual_basis_vectors::Vector{Vector{E}}    # free R-basis of ker(A^T) ⊆ R^m
    dual_module::FinitelyPresentedModule{E}  # R^s / im(0) ≅ M*
    dual_rank::Int
    verified::Bool
    reason::String
end

Base.show(io::IO, Md::PIDModuleDual) =
    print(io, "PIDModuleDual(($(Md.primal.name))* ≅ $(Md.ring.contract.name)^$(Md.dual_rank), verified=$(Md.verified))")

function _ring_matrix_transpose(A::RingMatrix{E})::RingMatrix{E} where {E}
    M = Matrix{E}(undef, A.ncols, A.nrows)
    for i in 1:A.nrows, j in 1:A.ncols
        M[j, i] = A[i, j]
    end
    return ring_matrix(A.ring, M)
end

"""
    construct_pid_module_dual(M::FinitelyPresentedModule{E}) -> PIDModuleDual{E}

Computes `M* = Hom_R(M, R) = {f ∈ R^m : A^T f = 0}` for `M = R^m / im(A)` using
Phase 4C `pid_kernel_basis` (Smith Normal Form).
"""
function construct_pid_module_dual(M::FinitelyPresentedModule{E})::PIDModuleDual{E} where {E}
    R = M.ring
    decomp = decompose_presented_module(M)
    At = _ring_matrix_transpose(M.relation_matrix)
    ker_res = pid_kernel_submodule(At)
    basis_vecs = ker_res.basis_vectors
    s = length(basis_vecs)

    # M* is free of rank s: represented as R^s / im(0_{s×0})
    zero_rel = ring_matrix(R, Matrix{E}(undef, s, 0))
    dual_mod = finitely_presented_module(zero_rel; name="($(M.name))*")

    Md = PIDModuleDual{E}(M, decomp, R, basis_vecs, dual_mod, s, false, "")
    chk = verify_pid_module_dual(Md)
    return PIDModuleDual{E}(M, decomp, R, basis_vecs, dual_mod, s, chk.passed, chk.reason)
end

"""
    evaluate_pid_functional(R::EffectiveEuclideanDomain{E}, f::AbstractVector{E}, v::AbstractVector{E}) -> E

Evaluates `f ∈ Hom_R(M, R)` (represented by `f ∈ ker(A^T) ⊆ R^m`) on a representative `v ∈ R^m`.
"""
function evaluate_pid_functional(
        R::EffectiveEuclideanDomain{E},
        f::AbstractVector{E},
        v::AbstractVector{E})::E where {E}
    length(f) == length(v) || throw(DimensionMismatch("Functional length $(length(f)) != vector length $(length(v))."))
    acc = pid_zero(R)
    for i in eachindex(f)
        acc = pid_add(R, acc, pid_mul(R, f[i], v[i]))
    end
    return acc
end

"""
    verify_pid_module_dual(Md::PIDModuleDual{E}) -> NamedTuple

Independently verifies:
1. Every dual basis vector `f_k ∈ ker(A^T)` annihilates every column of `A` (so `f_k`
   is well-defined on `M = R^m / im(A)`).
2. `dual_rank == free_rank(M)` (torsion summands contribute 0 to `Hom_R(M, R)`).
3. Every torsion generator of `M` is annihilated by every `f_k`.
"""
function verify_pid_module_dual(Md::PIDModuleDual{E}) where {E}
    R = Md.ring
    A = Md.primal.relation_matrix
    At = _ring_matrix_transpose(A)
    for (k, f) in enumerate(Md.dual_basis_vectors)
        prod = ring_mat_vec_mul(At, f)
        for entry in prod
            if !pid_iszero(R, entry)
                return (passed=false, reason="Dual basis vector $(k) fails A^T f = 0.")
            end
        end
    end
    if Md.dual_rank != Md.primal_decomp.free_rank
        return (passed=false,
            reason="Dual rank $(Md.dual_rank) != primal free rank $(Md.primal_decomp.free_rank).")
    end
    # Verify torsion generators are annihilated by every dual basis vector
    for j in eachindex(Md.primal_decomp.torsion_factors)
        t_coords = E[i == j ? pid_one(R) : pid_zero(R) for i in eachindex(Md.primal_decomp.torsion_factors)]
        f_coords = E[pid_zero(R) for _ in 1:Md.primal_decomp.free_rank]
        t_gen = from_standard_coords(Md.primal_decomp, f_coords, t_coords)
        for (k, f) in enumerate(Md.dual_basis_vectors)
            val = evaluate_pid_functional(R, f, t_gen)
            if !pid_iszero(R, val)
                return (passed=false,
                    reason="Dual basis vector $(k) failed to annihilate torsion generator $(j): got $(val).")
            end
        end
    end
    return (passed=true,
        reason="Verified A^T f = 0, rank(M*)=free_rank(M)=$(Md.dual_rank), and all torsion generators annihilated.")
end

"""
    pid_biduality_analysis(M::FinitelyPresentedModule{E}) -> NamedTuple

Constructs `M* = Hom_R(M, R)` and `M** = Hom_R(M*, R)`, evaluates the natural map
`J_M : M → M**` on representatives (`J_M(v) = [f_1(v), ..., f_s(v)]`), and classifies
reflexivity: `J_M` is an isomorphism iff `M` is torsion-free (`is_free == true`).
"""
function pid_biduality_analysis(M::FinitelyPresentedModule{E}) where {E}
    Md = construct_pid_module_dual(M)
    Mdd = construct_pid_module_dual(Md.dual_module)
    R = M.ring
    decomp = Md.primal_decomp
    J_map = v -> E[evaluate_pid_functional(R, f, v) for f in Md.dual_basis_vectors]

    # Verify kernel contains all torsion generators
    torsion_in_kernel = true
    for j in eachindex(decomp.torsion_factors)
        t_coords = E[i == j ? pid_one(R) : pid_zero(R) for i in eachindex(decomp.torsion_factors)]
        f_coords = E[pid_zero(R) for _ in 1:decomp.free_rank]
        t_gen = from_standard_coords(decomp, f_coords, t_coords)
        if any(x -> !pid_iszero(R, x), J_map(t_gen))
            torsion_in_kernel = false
            break
        end
    end
    is_reflexive = decomp.is_free && Md.verified && Mdd.verified
    return (
        primal = M,
        dual = Md,
        double_dual = Mdd,
        natural_map = J_map,
        torsion_in_kernel = torsion_in_kernel,
        is_reflexive = is_reflexive,
        reason = is_reflexive ?
            "M is free of rank $(decomp.free_rank); natural map J_M : M → M** is an isomorphism." :
            "M has nontrivial torsion ($(length(decomp.torsion_factors)) factor(s)); ker(J_M) = T(M) ≠ 0, so M is NOT reflexive."
    )
end
