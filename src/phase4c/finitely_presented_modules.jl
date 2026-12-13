# Algebra Phase 4C — Finitely Presented Modules over PIDs, Structure Theorem,
# Bidirectional Isomorphisms, Torsion, Annihilators & Induced Homomorphisms
#
# Mathematical contracts:
# - A finitely presented R-module M = R^m / im(A) is specified by an m × n
#   relation matrix A over an EffectiveEuclideanDomain R.
# - Via SNF U * A * V = D = diag(d_1, ..., d_r, 0, ..., 0):
#     M ≅ R^(m - r) ⊕ ⨁_{d_i non-unit} R/(d_i)
#   Unit factors d_i (where R/(1) = 0) are explicitly distinguished from
#   nontrivial torsion factors and from zero factors (which yield free summands R).
# - Provides actual bidirectional module isomorphism:
#     to_standard_coords(decomp, v)   : M → R^s ⊕ ⨁ R/(d_j)
#     from_standard_coords(decomp, f, t) : R^s ⊕ ⨁ R/(d_j) → M
# - Works on infinite modules (e.g. ℤ ⊕ ℤ/2ℤ ⊕ ℤ/4ℤ, or K[t]^3 / im A) without
#   ever attempting to enumerate infinite sets.

"""
    FinitelyPresentedModule{E}

A finitely presented `R`-module `M = R^m / im(A)` over an `EffectiveEuclideanDomain{E}`.
"""
struct FinitelyPresentedModule{E}
    name::String
    ring::EffectiveEuclideanDomain{E}
    num_generators::Int
    relation_matrix::RingMatrix{E}
    snf::SmithNormalFormResult{E}
end

Base.show(io::IO, M::FinitelyPresentedModule) =
    print(io, "FinitelyPresentedModule($(M.name) = $(M.ring.contract.name)^$(M.num_generators)/im($(M.relation_matrix.nrows)×$(M.relation_matrix.ncols)))")

"""
    finitely_presented_module(A::RingMatrix{E}; name="M", snf=nothing) -> FinitelyPresentedModule{E}

Constructs the finitely presented `R`-module `M = R^m / im(A)`.
"""
function finitely_presented_module(
        A::RingMatrix{E};
        name::String = "M",
        snf::Union{Nothing, SmithNormalFormResult{E}} = nothing)::FinitelyPresentedModule{E} where {E}
    S = snf !== nothing ? snf : smith_normal_form(A)
    S.status == :VERIFIED || throw(ErrorException("Cannot decompose presented module: SNF status=$(S.status)."))
    return FinitelyPresentedModule{E}(name, A.ring, A.nrows, copy(A), S)
end

"""
    PIDModuleDecomposition{E}

Invariant-factor decomposition of `M = R^m / im(A) ≅ R^free_rank ⊕ ⨁_j R/(torsion_factors[j])`.
"""
struct PIDModuleDecomposition{E}
    module_obj::FinitelyPresentedModule{E}
    free_rank::Int
    free_indices::Vector{Int}
    torsion_factors::Vector{E}
    torsion_indices::Vector{Int}
    unit_indices::Vector{Int}
    is_free::Bool
    is_torsion::Bool
    is_zero::Bool
end

Base.show(io::IO, d::PIDModuleDecomposition) =
    print(io, "PIDModuleDecomposition($(d.module_obj.name): free_rank=$(d.free_rank), torsion_factors=$(length(d.torsion_factors)))")

"""
    decompose_presented_module(M::FinitelyPresentedModule{E}) -> PIDModuleDecomposition{E}

Computes the invariant-factor decomposition of `M = R^m / im(A)` from its SNF.
"""
function decompose_presented_module(M::FinitelyPresentedModule{E})::PIDModuleDecomposition{E} where {E}
    R = M.ring
    S = M.snf
    m = M.num_generators
    r = S.rank

    unit_indices = Int[]
    torsion_indices = Int[]
    torsion_factors = E[]
    for i in 1:r
        d_i = S.invariant_factors[i]
        if pid_is_unit(R, d_i)
            push!(unit_indices, i)
        else
            push!(torsion_indices, i)
            push!(torsion_factors, d_i)
        end
    end
    free_indices = collect((r + 1):m)
    free_rank = length(free_indices)
    return PIDModuleDecomposition{E}(
        M, free_rank, free_indices, torsion_factors, torsion_indices, unit_indices,
        isempty(torsion_factors), free_rank == 0, free_rank == 0 && isempty(torsion_factors)
    )
end

"""
    to_standard_coords(decomp::PIDModuleDecomposition{E}, v::AbstractVector) -> NamedTuple

Applies the forward isomorphism `φ : M → R^s ⊕ ⨁_j R/(d_j)` to a representative `v ∈ R^m`:
computes `w = U * v`, keeps `w[i]` for `i ∈ free_indices`, and reduces `w[i] mod d_i`
(Euclidean remainder) for `i ∈ torsion_indices`. Unit-factor coordinates map to `0` in `R/(1)`.
"""
function to_standard_coords(decomp::PIDModuleDecomposition{E}, v::AbstractVector) where {E}
    M = decomp.module_obj
    R = M.ring
    w = ring_mat_vec_mul(M.snf.left_transform, v)
    free_coords = E[w[i] for i in decomp.free_indices]
    torsion_coords = E[]
    for (idx, d_i) in zip(decomp.torsion_indices, decomp.torsion_factors)
        _, rem = pid_divrem(R, w[idx], d_i)
        push!(torsion_coords, rem)
    end
    return (free = free_coords, torsion = torsion_coords)
end

"""
    from_standard_coords(decomp::PIDModuleDecomposition{E}, free_coords, torsion_coords) -> Vector{E}

Applies the inverse isomorphism `ψ : R^s ⊕ ⨁_j R/(d_j) → M`, returning a representative
`v = U⁻¹ * w ∈ R^m`.
"""
function from_standard_coords(
        decomp::PIDModuleDecomposition{E},
        free_coords::AbstractVector,
        torsion_coords::AbstractVector)::Vector{E} where {E}
    M = decomp.module_obj
    R = M.ring
    length(free_coords) == decomp.free_rank ||
        throw(DimensionMismatch("Expected $(decomp.free_rank) free coordinates, got $(length(free_coords))."))
    length(torsion_coords) == length(decomp.torsion_factors) ||
        throw(DimensionMismatch("Expected $(length(decomp.torsion_factors)) torsion coordinates, got $(length(torsion_coords))."))
    w = fill(pid_zero(R), M.num_generators)
    for (k, idx) in enumerate(decomp.free_indices)
        w[idx] = pid_coerce(R, free_coords[k])
    end
    for (k, idx) in enumerate(decomp.torsion_indices)
        w[idx] = pid_coerce(R, torsion_coords[k])
    end
    return ring_mat_vec_mul(M.snf.left_inverse, w)
end

"""
    presented_mod_equal(decomp::PIDModuleDecomposition{E}, v1, v2) -> Bool

Decides `[v1] == [v2]` in `M = R^m / im(A)` via canonical standard coordinates.
"""
function presented_mod_equal(decomp::PIDModuleDecomposition{E}, v1::AbstractVector, v2::AbstractVector)::Bool where {E}
    R = decomp.module_obj.ring
    c1 = to_standard_coords(decomp, v1)
    c2 = to_standard_coords(decomp, v2)
    return all(i -> pid_equal(R, c1.free[i], c2.free[i]), 1:decomp.free_rank) &&
           all(i -> pid_equal(R, c1.torsion[i], c2.torsion[i]), 1:length(decomp.torsion_factors))
end

"""
    verify_module_decomposition(decomp::PIDModuleDecomposition{E}) -> NamedTuple

Independently verifies the isomorphism `M ≅ R^s ⊕ ⨁ R/(d_j)`:
1. Underlying SNF is verified.
2. Every relation column of `A` maps to `(0, 0)` under `to_standard_coords`.
3. Every standard basis vector `e_i ∈ R^m` round-trips: `ψ(φ(e_i)) ≡ e_i (mod im A)`.
4. Every torsion generator `g_j = U⁻¹[:, idx_j]` is annihilated by `d_j`: `d_j * g_j ∈ im(A)`.
"""
function verify_module_decomposition(decomp::PIDModuleDecomposition{E}) where {E}
    M = decomp.module_obj
    R = M.ring
    A = M.relation_matrix
    checks = Dict{Symbol, Bool}()
    checks[:snf_verified] = verify_smith_normal_form(M.snf; check_replay=false).verified

    # Every column of A maps to 0
    rels_zero = true
    for j in 1:A.ncols
        col = _extract_col(A, j)
        c = to_standard_coords(decomp, col)
        if any(x -> !pid_iszero(R, x), c.free) || any(x -> !pid_iszero(R, x), c.torsion)
            rels_zero = false
            break
        end
    end
    checks[:relations_map_to_zero] = rels_zero

    # Round-trip on standard generators e_1, ..., e_m
    rt_ok = true
    for i in 1:M.num_generators
        e_i = fill(pid_zero(R), M.num_generators)
        e_i[i] = pid_one(R)
        c = to_standard_coords(decomp, e_i)
        rec = from_standard_coords(decomp, c.free, c.torsion)
        diff = E[pid_sub(R, e_i[k], rec[k]) for k in 1:M.num_generators]
        sol = solve_pid_linear_system(A, diff; snf=M.snf)
        if sol.status != :SOLVED
            rt_ok = false
            break
        end
    end
    checks[:generator_roundtrip] = rt_ok

    # Torsion generators annihilated by d_j
    tor_ok = true
    for (k, idx) in enumerate(decomp.torsion_indices)
        d_k = decomp.torsion_factors[k]
        g_k = _extract_col(M.snf.left_inverse, idx)
        scaled = E[pid_mul(R, d_k, x) for x in g_k]
        sol = solve_pid_linear_system(A, scaled; snf=M.snf)
        if sol.status != :SOLVED
            tor_ok = false
            break
        end
    end
    checks[:torsion_annihilation] = tor_ok

    ok = all(values(checks))
    return (verified = ok, checks = checks)
end

# ---------------------------------------------------------------------------
# Torsion Elements, Torsion Submodule & Annihilator Ideals
# ---------------------------------------------------------------------------

"""
    element_annihilator(decomp::PIDModuleDecomposition{E}, v::AbstractVector) -> E

Returns the normalized generator `a ∈ R` of `Ann_R([v]) = {r ∈ R : r·[v] = 0}`:
- `0` if `[v]` has any nonzero free coordinate (not a torsion element).
- `1` if `[v] == 0`.
- `lcm_j (d_j / gcd(d_j, c_j))` otherwise.
"""
function element_annihilator(decomp::PIDModuleDecomposition{E}, v::AbstractVector)::E where {E}
    R = decomp.module_obj.ring
    c = to_standard_coords(decomp, v)
    if any(x -> !pid_iszero(R, x), c.free)
        return pid_zero(R)
    end
    ann = pid_one(R)
    for (c_j, d_j) in zip(c.torsion, decomp.torsion_factors)
        pid_iszero(R, c_j) && continue
        ev = pid_extended_gcd(R, d_j, c_j)
        # d_j / gcd(d_j, c_j) == ev.a_cofactor
        ann = pid_lcm(R, ann, ev.a_cofactor)
    end
    _, ann_norm = pid_normalize(R, ann)
    return ann_norm
end

"""
    is_torsion_element(decomp::PIDModuleDecomposition{E}, v::AbstractVector) -> NamedTuple

Decides whether `[v] ∈ Tor_R(M)` and returns the exact annihilator generator witness.
"""
function is_torsion_element(decomp::PIDModuleDecomposition{E}, v::AbstractVector) where {E}
    R = decomp.module_obj.ring
    ann = element_annihilator(decomp, v)
    return (is_torsion = !pid_iszero(R, ann), annihilator_generator = ann)
end

"""
    torsion_submodule_generators(decomp::PIDModuleDecomposition{E}) -> Vector{Vector{E}}

Returns representatives in `R^m` of the cyclic generators of `Tor_R(M)`.
"""
function torsion_submodule_generators(decomp::PIDModuleDecomposition{E})::Vector{Vector{E}} where {E}
    Uinv = decomp.module_obj.snf.left_inverse
    return Vector{E}[_extract_col(Uinv, idx) for idx in decomp.torsion_indices]
end

"""
    module_annihilator(decomp::PIDModuleDecomposition{E}) -> E

Returns the normalized generator of `Ann_R(M)`:
- `0` if `free_rank > 0`,
- `1` if `M == 0`,
- `torsion_factors[end]` (largest invariant factor) if `M` is a nonzero torsion module.
"""
function module_annihilator(decomp::PIDModuleDecomposition{E})::E where {E}
    R = decomp.module_obj.ring
    decomp.free_rank > 0 && return pid_zero(R)
    isempty(decomp.torsion_factors) && return pid_one(R)
    return decomp.torsion_factors[end]
end

# ---------------------------------------------------------------------------
# P1: Induced Homomorphism Between Finitely Presented Modules
# ---------------------------------------------------------------------------

"""
    check_induced_module_hom(M::FinitelyPresentedModule{E}, N::FinitelyPresentedModule{E}, C::RingMatrix{E}) -> NamedTuple

Checks whether `C : R^m → R^p` induces a well-defined `R`-module homomorphism
`C̄ : M = R^m/im(A) → N = R^p/im(B)`, i.e. whether `C(im A) ⊆ im B` (`∃ X, C*A = B*X`).
"""
function check_induced_module_hom(
        M::FinitelyPresentedModule{E},
        N::FinitelyPresentedModule{E},
        C::RingMatrix{E}) where {E}
    _assert_same_pid(M.ring, N.ring, "check_induced_module_hom")
    _assert_same_pid(M.ring, C.ring, "check_induced_module_hom")
    (C.nrows == N.num_generators && C.ncols == M.num_generators) ||
        throw(DimensionMismatch("C must be $(N.num_generators)×$(M.num_generators), got $(size(C))."))
    CA = ring_mat_mul_pid(C, M.relation_matrix)
    B = N.relation_matrix
    X_cols = Vector{E}[]
    for j in 1:CA.ncols
        col = _extract_col(CA, j)
        sol = solve_pid_linear_system(B, col; snf=N.snf)
        if sol.status != :SOLVED
            return (
                well_defined = false,
                witness_matrix = nothing,
                failing_relation_col = j,
                reason = "C(A[:, $(j)]) is not in im(B): $(sol.reason)"
            )
        end
        push!(X_cols, sol.particular)
    end
    X = _matrix_from_cols(M.ring, B.ncols, X_cols)
    return (
        well_defined = true,
        witness_matrix = X,
        failing_relation_col = nothing,
        reason = "Verified C * A == B * X over $(M.ring.contract.name); C induces a well-defined module homomorphism."
    )
end

# ---------------------------------------------------------------------------
# P1: CRT Isomorphism for Coprime Factors R/(a*b) ≅ R/(a) ⊕ R/(b)
# ---------------------------------------------------------------------------

"""
    crt_cyclic_isomorphism(R::EffectiveEuclideanDomain{E}, a::E, b::E) -> NamedTuple

Given coprime `a, b ∈ R` (`gcd(a, b) = 1`), constructs the explicit bidirectional
CRT isomorphism `R/(a*b) ≅ R/(a) ⊕ R/(b)` using Bézout identity `u*a + v*b = 1`.
"""
function crt_cyclic_isomorphism(R::EffectiveEuclideanDomain{E}, a::E, b::E) where {E}
    ev = pid_extended_gcd(R, a, b)
    ev.status == :VERIFIED || throw(ErrorException("Extended GCD failed: $(ev.reason)"))
    pid_is_unit(R, ev.gcd_val) ||
        throw(ArgumentError("Elements $(R.format_fn(a)) and $(R.format_fn(b)) are not coprime (gcd = $(R.format_fn(ev.gcd_val)))."))
    u_inv = pid_unit_inv(R, ev.gcd_val)
    u = pid_mul(R, u_inv, ev.bezout_u)
    v = pid_mul(R, u_inv, ev.bezout_v)
    ab = pid_mul(R, a, b)
    forward = x -> begin
        xc = pid_coerce(R, x)
        _, r1 = pid_divrem(R, xc, a)
        _, r2 = pid_divrem(R, xc, b)
        (r1, r2)
    end
    inverse = (r1, r2) -> begin
        # x = r1 * v * b + r2 * u * a (mod a*b)
        t1 = pid_mul(R, pid_coerce(R, r1), pid_mul(R, v, b))
        t2 = pid_mul(R, pid_coerce(R, r2), pid_mul(R, u, a))
        _, rem = pid_divrem(R, pid_add(R, t1, t2), ab)
        rem
    end
    return (
        ring = R,
        modulus = ab,
        factors = (a, b),
        bezout = (u, v),
        forward = forward,
        inverse = inverse
    )
end
