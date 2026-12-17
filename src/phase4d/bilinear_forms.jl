# Algebra Phase 4D — Bilinear Pairings, Bilinear Forms, Radicals,
# Congruence Basis Changes & Form-to-Dual Induced Maps
#
# Mathematical contracts:
# - General bilinear pairing B : V × W -> K over a shared verified field K:
#     B(v, w) = v^T G w   in column coordinates relative to verified bases B_V, B_W.
#   Supports rectangular G (dim V != dim W).
# - Basis change v = P v', w = Q w' transforms G -> G' = P^T G Q (equivalence),
#   and for same-space forms (V = W, P = Q): G' = P^T G P (congruence), strictly
#   distinguished from operator similarity P^{-1} A P.
# - Left radical Rad_L(B) = {v in V : B(v, w) = 0 ∀w} = ker(G^T),
#   Right radical Rad_R(B) = {w in W : B(v, w) = 0 ∀v} = ker(G).
#   Left-nondegenerate and right-nondegenerate are distinguished when dim V != dim W.
# - Explicitly distinguishes symmetric (G^T = G), skew-symmetric (G^T = -G), and
#   alternating (G^T = -G AND G[i, i] = 0 for all i — critical in char 2!).
# - Induced dual maps L_B : V -> W* (v ↦ B(v, -)) and R_B : W -> V* (w ↦ B(-, w))
#   return genuine EffectiveLinearMaps consumable by Dual Spaces.

# ---------------------------------------------------------------------------
# 1. BilinearPairing
# ---------------------------------------------------------------------------

"""
    BilinearPairing

A `K`-bilinear pairing `B : V × W → K` represented in column coordinates by `G`
with respect to verified bases `basis_V` and `basis_W`: `B(v, w) = [v]^T G [w]`.
When `V === W` (same `space_id`), this represents a bilinear form on `V`.
"""
struct BilinearPairing
    pairing_id::UInt64
    name::String
    left_space::EffectiveVectorSpace
    right_space::EffectiveVectorSpace
    left_basis::VectorSpaceBasis
    right_basis::VectorSpaceBasis
    field::CoefficientDomain
    gram::Matrix{Any}                 # dim(V) × dim(W)
    is_same_space::Bool
end

Base.show(io::IO, B::BilinearPairing) =
    print(io, "BilinearPairing($(B.name): $(B.left_space.name) × $(B.right_space.name) → $(coeff_domain_name(B.field)), $(size(B.gram,1))×$(size(B.gram,2)))")

"""
    bilinear_pairing(V, W, G; left_basis=nothing, right_basis=nothing, name="B") -> BilinearPairing
"""
function bilinear_pairing(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        G::AbstractMatrix;
        left_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        right_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::String = "B")::BilinearPairing
    _assert_same_scalar_field(V, W, "bilinear_pairing")
    BV = left_basis === nothing ? _p4d_default_basis(V) : left_basis
    BW = right_basis === nothing ? _p4d_default_basis(W) : right_basis
    BV.space.space_id == V.space_id || throw(ArgumentError("left_basis does not belong to V."))
    BW.space.space_id == W.space_id || throw(ArgumentError("right_basis does not belong to W."))
    m, n = length(BV), length(BW)
    size(G) == (m, n) ||
        throw(DimensionMismatch("Gram matrix size $(size(G)) != ($(m)×$(n))."))
    d = V.scalar_field.coeff_domain
    G_ex = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        G_ex[i, j] = coeff_coerce(d, G[i, j])
    end
    pid = hash((:BilinearPairing, V.space_id, W.space_id, BV.basis_id, BW.basis_id, G_ex))
    return BilinearPairing(pid, name, V, W, BV, BW, d, G_ex, V.space_id == W.space_id)
end

"""
    bilinear_form(V, G; basis=nothing, name="B") -> BilinearPairing

Constructs a bilinear form `B : V × V → K` on a single space `V`.
"""
function bilinear_form(
        V::EffectiveVectorSpace,
        G::AbstractMatrix;
        basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::String = "B")::BilinearPairing
    BV = basis === nothing ? _p4d_default_basis(V) : basis
    return bilinear_pairing(V, V, G; left_basis=BV, right_basis=BV, name=name)
end

"""
    evaluate_bilinear(B::BilinearPairing, v, w)

Evaluates `B(v, w) = [v]_{B_V}^T G [w]_{B_W}`.
"""
function evaluate_bilinear(B::BilinearPairing, v, w)
    _assert_vector_in_space(B.left_space, v, "evaluate_bilinear (left)")
    _assert_vector_in_space(B.right_space, w, "evaluate_bilinear (right)")
    d = B.field
    vc = _p4d_coords_in_basis(B.left_basis, v)
    wc = _p4d_coords_in_basis(B.right_basis, w)
    Gw = _p4d_mat_vec_mul(d, B.gram, wc)
    acc = coeff_zero(d)
    for i in eachindex(vc)
        acc = coeff_add(d, acc, coeff_mul(d, vc[i], Gw[i]))
    end
    return acc
end

(B::BilinearPairing)(v, w) = evaluate_bilinear(B, v, w)

# ---------------------------------------------------------------------------
# 2. Symmetry, Skew-Symmetry, Alternation & Basis Change (Congruence)
# ---------------------------------------------------------------------------

"""
    inspect_bilinear_properties(B::BilinearPairing) -> NamedTuple

Inspects symmetry, skew-symmetry, alternation (explicitly checking diagonal = 0
for characteristic 2), rank, left/right radicals, and nondegeneracy.
"""
function inspect_bilinear_properties(B::BilinearPairing)
    d = B.field
    G = B.gram
    m, n = size(G)
    same = B.is_same_space && (B.left_basis.basis_id == B.right_basis.basis_id)

    is_sym = false
    is_skew = false
    is_alt = false
    if same && m == n
        is_sym = true
        is_skew = true
        is_alt = true
        for i in 1:n
            if !coeff_iszero(d, G[i, i])
                is_alt = false
            end
            for j in i:n
                if !coeff_equal(d, G[i, j], G[j, i])
                    is_sym = false
                end
                if !coeff_equal(d, G[i, j], coeff_neg(d, G[j, i]))
                    is_skew = false
                    is_alt = false
                end
            end
        end
    end

    rads = compute_radicals(B)
    return (
        is_same_space = same,
        is_symmetric = is_sym,
        is_skew_symmetric = is_skew,
        is_alternating = is_alt,
        rank = rads.rank,
        left_radical = rads.left_radical,
        right_radical = rads.right_radical,
        is_left_nondegenerate = rads.is_left_nondegenerate,
        is_right_nondegenerate = rads.is_right_nondegenerate,
        is_nondegenerate = rads.is_nondegenerate,
        verified = rads.verified,
    )
end

"""
    change_basis_bilinear(B::BilinearPairing, new_left_basis::VectorSpaceBasis,
        new_right_basis::VectorSpaceBasis; name=nothing) -> NamedTuple

Computes the transformed Gram matrix `G' = P^T G Q` under basis change `v = P v'`,
`w = Q w'` (congruence `P^T G P` when `V = W` and bases match), and independently
verifies `B'(e'_i, f'_j) = B(e'_i, f'_j)` for all new basis pairs.
"""
function change_basis_bilinear(
        B::BilinearPairing,
        new_left_basis::VectorSpaceBasis,
        new_right_basis::VectorSpaceBasis;
        name::Union{Nothing, String} = nothing)
    new_left_basis.space.space_id == B.left_space.space_id ||
        throw(ArgumentError("new_left_basis does not belong to B.left_space."))
    new_right_basis.space.space_id == B.right_space.space_id ||
        throw(ArgumentError("new_right_basis does not belong to B.right_space."))
    d = B.field
    m = length(new_left_basis)
    n = length(new_right_basis)
    # Columns of P are coordinates of new_left_basis in old left_basis
    P = Matrix{Any}(undef, length(B.left_basis), m)
    for j in 1:m
        cj = _p4d_coords_in_basis(B.left_basis, new_left_basis.vectors[j])
        for i in 1:length(B.left_basis)
            P[i, j] = cj[i]
        end
    end
    Q = Matrix{Any}(undef, length(B.right_basis), n)
    for j in 1:n
        cj = _p4d_coords_in_basis(B.right_basis, new_right_basis.vectors[j])
        for i in 1:length(B.right_basis)
            Q[i, j] = cj[i]
        end
    end
    Pt = _p4d_mat_transpose(P)
    G_new = _p4d_mat_mul(d, _p4d_mat_mul(d, Pt, B.gram), Q)
    nm = name === nothing ? "$(B.name)'" : name
    B_new = bilinear_pairing(B.left_space, B.right_space, G_new;
        left_basis=new_left_basis, right_basis=new_right_basis, name=nm)

    # Independent verification on all new basis pairs
    ok = true
    for i in 1:m, j in 1:n
        v = new_left_basis.vectors[i]
        w = new_right_basis.vectors[j]
        if !coeff_equal(d, evaluate_bilinear(B_new, v, w), evaluate_bilinear(B, v, w))
            ok = false
            break
        end
    end
    is_congruence = B.is_same_space && (new_left_basis.basis_id == new_right_basis.basis_id)
    return (
        transformed = B_new,
        P = P,
        Q = Q,
        transformation_kind = is_congruence ? :congruence : :bilinear_equivalence,
        verified = ok,
        reason = ok ? "Verified G' = P^T G Q matches original pairing on all new basis pairs." :
                      "Basis change verification failed."
    )
end

change_basis_bilinear(B::BilinearPairing, new_basis::VectorSpaceBasis; name=nothing) =
    change_basis_bilinear(B, new_basis, new_basis; name=name)

# ---------------------------------------------------------------------------
# 3. Left & Right Radicals
# ---------------------------------------------------------------------------

"""
    compute_radicals(B::BilinearPairing) -> NamedTuple

Computes:
- `Rad_L(B) = ker(G^T) ≤ V`
- `Rad_R(B) = ker(G) ≤ W`
- `rank(B)`
- `is_left_nondegenerate`, `is_right_nondegenerate`, `is_nondegenerate`
with independent verification that every radical basis vector pairs to 0 with all
basis vectors of the opposite space.
"""
function compute_radicals(B::BilinearPairing)
    d = B.field
    G = B.gram
    Gt = _p4d_mat_transpose(G)

    ns_L = _p4d_nullspace_basis(d, Gt)
    ns_R = _p4d_nullspace_basis(d, G)

    left_vecs = Any[_p4d_reconstruct_in_basis(B.left_basis, c) for c in ns_L]
    right_vecs = Any[_p4d_reconstruct_in_basis(B.right_basis, c) for c in ns_R]

    rad_L = span_subspace(B.left_space, left_vecs; name="Rad_L($(B.name))")
    rad_R = span_subspace(B.right_space, right_vecs; name="Rad_R($(B.name))")

    rk_from_L = length(B.left_basis) - subspace_dimension(rad_L)
    rk_from_R = length(B.right_basis) - subspace_dimension(rad_R)

    # Independent verification
    ok = (rk_from_L == rk_from_R) && rad_L.verified && rad_R.verified
    if ok
        for v in rad_L.basis.vectors, w in B.right_basis.vectors
            if !coeff_iszero(d, evaluate_bilinear(B, v, w))
                ok = false; break
            end
        end
    end
    if ok
        for v in B.left_basis.vectors, w in rad_R.basis.vectors
            if !coeff_iszero(d, evaluate_bilinear(B, v, w))
                ok = false; break
            end
        end
    end

    left_nd = subspace_dimension(rad_L) == 0
    right_nd = subspace_dimension(rad_R) == 0
    return (
        left_radical = rad_L,
        right_radical = rad_R,
        left_radical_dim = subspace_dimension(rad_L),
        right_radical_dim = subspace_dimension(rad_R),
        rank = rk_from_R,
        is_left_nondegenerate = left_nd,
        is_right_nondegenerate = right_nd,
        is_nondegenerate = left_nd && right_nd,
        verified = ok,
    )
end

# ---------------------------------------------------------------------------
# 4. Induced Maps to Dual Spaces: v ↦ B(v, -) and w ↦ B(-, w)
# ---------------------------------------------------------------------------

"""
    left_induced_dual_map(B::BilinearPairing, Wstar::EffectiveDualSpace; name=nothing) -> NamedTuple

Constructs `L_B : V → W*`, `v ↦ B(v, -)`, as a genuine `EffectiveLinearMap` into `Wstar.space`.
When `B` is nondegenerate (and `dim V == dim W`), also constructs and verifies the inverse map.
"""
function left_induced_dual_map(
        B::BilinearPairing,
        Wstar::EffectiveDualSpace;
        name::Union{Nothing, String} = nothing)
    Wstar.primal.space_id == B.right_space.space_id ||
        throw(ArgumentError("Wstar primal space does not match B.right_space."))
    Wstar.primal_basis.basis_id == B.right_basis.basis_id ||
        throw(ArgumentError("Wstar primal_basis must match B.right_basis."))
    d = B.field
    Gt = _p4d_mat_transpose(B.gram)
    nm = name === nothing ? "L_$(B.name)" : name

    apply_fn = v -> begin
        vc = _p4d_coords_in_basis(B.left_basis, v)
        coords = _p4d_mat_vec_mul(d, Gt, vc)
        construct_linear_functional(Wstar, coords; name="$(nm)(v)")
    end
    lmap = effective_linear_map(B.left_space, Wstar.space, apply_fn;
        name=nm, qualification=:algebraic_derivation)

    # Independent verification: L_B(e_i)(f_j) == B(e_i, f_j)
    ok = true
    for ei in B.left_basis.vectors
        φ = lmap(ei)
        for fj in B.right_basis.vectors
            if !coeff_equal(d, evaluate_functional(φ, fj), evaluate_bilinear(B, ei, fj))
                ok = false; break
            end
        end
        ok || break
    end

    inv_res = _p4d_mat_inv(d, Gt)
    inv_map = nothing
    if inv_res.invertible
        Gt_inv = inv_res.inverse
        inv_fn = φ -> begin
            φ isa EffectiveLinearFunctional || throw(ArgumentError("Expected EffectiveLinearFunctional."))
            φ.dual_space_id == Wstar.dual_id || throw(ArgumentError("Functional not in Wstar."))
            vc = _p4d_mat_vec_mul(d, Gt_inv, φ.coords)
            _p4d_reconstruct_in_basis(B.left_basis, vc)
        end
        inv_map = effective_linear_map(Wstar.space, B.left_space, inv_fn;
            name="($(nm))⁻¹", qualification=:algebraic_derivation)
    end
    return (linear_map=lmap, inverse_map=inv_map, is_isomorphism=inv_res.invertible && ok, verified=ok)
end

"""
    right_induced_dual_map(B::BilinearPairing, Vstar::EffectiveDualSpace; name=nothing) -> NamedTuple

Constructs `R_B : W → V*`, `w ↦ B(-, w)`, as a genuine `EffectiveLinearMap` into `Vstar.space`.
"""
function right_induced_dual_map(
        B::BilinearPairing,
        Vstar::EffectiveDualSpace;
        name::Union{Nothing, String} = nothing)
    Vstar.primal.space_id == B.left_space.space_id ||
        throw(ArgumentError("Vstar primal space does not match B.left_space."))
    Vstar.primal_basis.basis_id == B.left_basis.basis_id ||
        throw(ArgumentError("Vstar primal_basis must match B.left_basis."))
    d = B.field
    G = B.gram
    nm = name === nothing ? "R_$(B.name)" : name

    apply_fn = w -> begin
        wc = _p4d_coords_in_basis(B.right_basis, w)
        coords = _p4d_mat_vec_mul(d, G, wc)
        construct_linear_functional(Vstar, coords; name="$(nm)(w)")
    end
    lmap = effective_linear_map(B.right_space, Vstar.space, apply_fn;
        name=nm, qualification=:algebraic_derivation)

    ok = true
    for fj in B.right_basis.vectors
        φ = lmap(fj)
        for ei in B.left_basis.vectors
            if !coeff_equal(d, evaluate_functional(φ, ei), evaluate_bilinear(B, ei, fj))
                ok = false; break
            end
        end
        ok || break
    end

    inv_res = _p4d_mat_inv(d, G)
    inv_map = nothing
    if inv_res.invertible
        G_inv = inv_res.inverse
        inv_fn = φ -> begin
            φ isa EffectiveLinearFunctional || throw(ArgumentError("Expected EffectiveLinearFunctional."))
            φ.dual_space_id == Vstar.dual_id || throw(ArgumentError("Functional not in Vstar."))
            wc = _p4d_mat_vec_mul(d, G_inv, φ.coords)
            _p4d_reconstruct_in_basis(B.right_basis, wc)
        end
        inv_map = effective_linear_map(Vstar.space, B.right_space, inv_fn;
            name="($(nm))⁻¹", qualification=:algebraic_derivation)
    end
    return (linear_map=lmap, inverse_map=inv_map, is_isomorphism=inv_res.invertible && ok, verified=ok)
end
