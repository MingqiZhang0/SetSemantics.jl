# Algebra Phase 4D — Quadratic Forms, Polarization, Characteristic-2 Guard,
# Isotropy & Symmetric Congruence Diagonalization
#
# Mathematical contracts:
# - A quadratic form q(v) = v^T G v on V over a field K has polarization
#     b_q(u, v) = q(u + v) - q(u) - q(v) = u^T (G + G^T) v.
# - Recovering a symmetric bilinear form B(u, v) = b_q(u, v) / 2 requires 2 != 0
#   in K. In characteristic 2, division by 2 is strictly FORBIDDEN and returns
#   status = :UNSUPPORTED_CHAR_2.
# - Explicitly distinguishes existence of nonzero isotropic vectors (q(v) = 0, v != 0)
#   from degeneracy (Rad(B) != 0): e.g. over F_5, q(x, y) = x^2 + y^2 is
#   nondegenerate yet (1, 2) is a nonzero isotropic vector.
# - Congruence diagonalization of symmetric forms is supported over fields of
#   characteristic != 2, with independent verification P^T G P = D.

# ---------------------------------------------------------------------------
# 1. QuadraticForm
# ---------------------------------------------------------------------------

"""
    QuadraticForm

A quadratic form `q(v) = [v]_B^T G [v]_B` on a finite-dimensional `EffectiveVectorSpace` `V`.
"""
struct QuadraticForm
    qform_id::UInt64
    name::String
    space::EffectiveVectorSpace
    basis::VectorSpaceBasis
    field::CoefficientDomain
    matrix::Matrix{Any}               # representing matrix G (need not be symmetric in char 2)
end

Base.show(io::IO, q::QuadraticForm) =
    print(io, "QuadraticForm($(q.name) on $(q.space.name) over $(coeff_domain_name(q.field)))")

"""
    quadratic_form(V::EffectiveVectorSpace, G::AbstractMatrix; basis=nothing, name="q") -> QuadraticForm
"""
function quadratic_form(
        V::EffectiveVectorSpace,
        G::AbstractMatrix;
        basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::String = "q")::QuadraticForm
    B = basis === nothing ? _p4d_default_basis(V) : basis
    B.space.space_id == V.space_id || throw(ArgumentError("basis does not belong to V."))
    n = length(B)
    size(G) == (n, n) || throw(DimensionMismatch("Quadratic form matrix must be $(n)×$(n), got $(size(G))."))
    d = V.scalar_field.coeff_domain
    G_ex = Matrix{Any}([coeff_coerce(d, G[i, j]) for i in 1:n, j in 1:n])
    qid = hash((:QuadraticForm, V.space_id, B.basis_id, G_ex))
    return QuadraticForm(qid, name, V, B, d, G_ex)
end

"""
    quadratic_form_from_bilinear(B::BilinearPairing; name=nothing) -> QuadraticForm
"""
function quadratic_form_from_bilinear(B::BilinearPairing; name::Union{Nothing, String} = nothing)::QuadraticForm
    B.is_same_space || throw(ArgumentError("Quadratic form requires a bilinear form on a single space V × V."))
    nm = name === nothing ? "q_$(B.name)" : name
    return quadratic_form(B.left_space, B.gram; basis=B.left_basis, name=nm)
end

"""
    evaluate_quadratic(q::QuadraticForm, v)
"""
function evaluate_quadratic(q::QuadraticForm, v)
    _assert_vector_in_space(q.space, v, "evaluate_quadratic")
    d = q.field
    vc = _p4d_coords_in_basis(q.basis, v)
    Gv = _p4d_mat_vec_mul(d, q.matrix, vc)
    acc = coeff_zero(d)
    for i in eachindex(vc)
        acc = coeff_add(d, acc, coeff_mul(d, vc[i], Gv[i]))
    end
    return acc
end

(q::QuadraticForm)(v) = evaluate_quadratic(q, v)

function _is_char_two(d::CoefficientDomain)::Bool
    two = coeff_add(d, coeff_one(d), coeff_one(d))
    return coeff_iszero(d, two)
end

# ---------------------------------------------------------------------------
# 2. Polarization & Symmetric Bilinear Recovery (Char 2 Guarded)
# ---------------------------------------------------------------------------

"""
    polarize_quadratic_form(q::QuadraticForm; name=nothing) -> BilinearPairing

Computes the polarization `b_q(u, v) = q(u + v) - q(u) - q(v)`, whose matrix is `G + G^T`.
Valid in ALL characteristics (including characteristic 2, where `b_q` is alternating).
"""
function polarize_quadratic_form(q::QuadraticForm; name::Union{Nothing, String} = nothing)::BilinearPairing
    d = q.field
    n = length(q.basis)
    S = Matrix{Any}(undef, n, n)
    for i in 1:n, j in 1:n
        S[i, j] = coeff_add(d, q.matrix[i, j], q.matrix[j, i])
    end
    nm = name === nothing ? "b_$(q.name)" : name
    return bilinear_form(q.space, S; basis=q.basis, name=nm)
end

"""
    recover_symmetric_bilinear(q::QuadraticForm; name=nothing) -> NamedTuple

For `char(K) ≠ 2`, recovers the unique symmetric bilinear form `B(u, v) = b_q(u, v) / 2`
satisfying `B(v, v) = q(v)`.
For `char(K) == 2`, strictly refuses division by 2 and returns `status = :UNSUPPORTED_CHAR_2`.
"""
function recover_symmetric_bilinear(q::QuadraticForm; name::Union{Nothing, String} = nothing)
    d = q.field
    if _is_char_two(d)
        return (status=:UNSUPPORTED_CHAR_2, form=nothing, verified=false,
            reason="Characteristic 2 detected (1 + 1 = 0): cannot divide polarization by 2.")
    end
    two_inv = coeff_inv(d, coeff_add(d, coeff_one(d), coeff_one(d)))
    n = length(q.basis)
    S = Matrix{Any}(undef, n, n)
    for i in 1:n, j in 1:n
        S[i, j] = coeff_mul(d, two_inv, coeff_add(d, q.matrix[i, j], q.matrix[j, i]))
    end
    nm = name === nothing ? "B_$(q.name)" : name
    B = bilinear_form(q.space, S; basis=q.basis, name=nm)
    # Verify B(e_i, e_i) = q(e_i)
    ok = true
    for ei in q.basis.vectors
        if !coeff_equal(d, evaluate_bilinear(B, ei, ei), evaluate_quadratic(q, ei))
            ok = false; break
        end
    end
    return (status=:VERIFIED, form=B, verified=ok,
        reason=ok ? "Recovered unique symmetric bilinear form B = b_q / 2." : "Recovery verification failed.")
end

# ---------------------------------------------------------------------------
# 3. Isotropy & Finite-Field Exhaustive Witness Search
# ---------------------------------------------------------------------------

"""
    is_isotropic_vector(q::QuadraticForm, v) -> NamedTuple

Checks whether `v` is a nonzero isotropic vector (`v ≠ 0` and `q(v) = 0`).
"""
function is_isotropic_vector(q::QuadraticForm, v)
    _assert_vector_in_space(q.space, v, "is_isotropic_vector")
    is_zero_v = vector_iszero(q.space, v)
    val = evaluate_quadratic(q, v)
    qv_zero = coeff_iszero(q.field, val)
    return (is_nonzero = !is_zero_v, value = val, is_isotropic = (!is_zero_v) && qv_zero)
end

"""
    find_isotropic_vector_finite(q::QuadraticForm, field_elements::AbstractVector; max_checks=100000) -> NamedTuple

Exhaustively searches `V \\ {0}` over a finite field (given `field_elements`) for a
nonzero isotropic vector `v` with `q(v) = 0`.
Returns `status = :ISOTROPIC` with witness `v`, `:ANISOTROPIC` if exhaustive search
completes with none found, or `:BUDGET_EXCEEDED` if `|K|^n > max_checks`.
"""
function find_isotropic_vector_finite(
        q::QuadraticForm,
        field_elements::AbstractVector;
        max_checks::Int = 100000)
    d = q.field
    n = length(q.basis)
    n == 0 && return (status=:ANISOTROPIC, witness=nothing, checked=0,
        reason="Zero-dimensional space has no nonzero vectors.")
    elts = Any[coeff_coerce(d, e) for e in field_elements]
    q_size = length(elts)
    total = BigInt(q_size)^n - 1
    if total > max_checks
        return (status=:BUDGET_EXCEEDED, witness=nothing, checked=0,
            reason="Exhaustive search requires $(total) vectors, exceeding budget $(max_checks).")
    end
    checked = 0
    for idx in Iterators.product(ntuple(_ -> 1:q_size, n)...)
        coords = Any[elts[i] for i in idx]
        all(c -> coeff_iszero(d, c), coords) && continue
        checked += 1
        v = _p4d_reconstruct_in_basis(q.basis, coords)
        if coeff_iszero(d, evaluate_quadratic(q, v))
            return (status=:ISOTROPIC, witness=v, witness_coords=coords, checked=checked,
                reason="Found nonzero isotropic witness after $(checked) checks.")
        end
    end
    return (status=:ANISOTROPIC, witness=nothing, witness_coords=nothing, checked=checked,
        reason="Exhaustively verified anisotropic over all $(checked) nonzero vectors.")
end

# ---------------------------------------------------------------------------
# 4. Symmetric Congruence Diagonalization (char != 2)
# ---------------------------------------------------------------------------

"""
    diagonalize_symmetric_form(B::BilinearPairing) -> NamedTuple

Over a field of `char(K) ≠ 2`, computes an invertible congruence matrix `P` such that
`P^T G P = D` is diagonal, and independently verifies `P^T G P == D` and `P` invertible.
Refuses characteristic 2 (`:UNSUPPORTED_CHAR_2`) and non-symmetric forms (`:NOT_SYMMETRIC`).
"""
function diagonalize_symmetric_form(B::BilinearPairing)
    d = B.field
    props = inspect_bilinear_properties(B)
    props.is_symmetric || return (status=:NOT_SYMMETRIC, P=nothing, D=nothing, verified=false,
        reason="Congruence diagonalization requires a symmetric bilinear form.")
    if _is_char_two(d)
        return (status=:UNSUPPORTED_CHAR_2, P=nothing, D=nothing, verified=false,
            reason="Symmetric congruence diagonalization is not valid in characteristic 2 (e.g. alternating forms).")
    end
    n = length(B.left_basis)
    z = coeff_zero(d)
    o = coeff_one(d)
    D = Matrix{Any}([B.gram[i, j] for i in 1:n, j in 1:n])
    P = Matrix{Any}([i == j ? o : z for i in 1:n, j in 1:n])

    for k in 1:n
        # Find nonzero diagonal entry in k:n
        piv = 0
        for i in k:n
            if !coeff_iszero(d, D[i, i])
                piv = i; break
            end
        end
        if piv == 0
            # Look for nonzero off-diagonal D[i, j] with k <= i < j <= n and add col j to col i
            found_pair = nothing
            for i in k:n, j in (i+1):n
                if !coeff_iszero(d, D[i, j])
                    found_pair = (i, j); break
                end
            end
            found_pair === nothing && break
            i0, j0 = found_pair
            # Col i0 += Col j0, Row i0 += Row j0
            for r in 1:n
                D[r, i0] = coeff_add(d, D[r, i0], D[r, j0])
                P[r, i0] = coeff_add(d, P[r, i0], P[r, j0])
            end
            for c in 1:n
                D[i0, c] = coeff_add(d, D[i0, c], D[j0, c])
            end
            piv = i0
        end
        if piv != k
            for r in 1:n
                D[r, k], D[r, piv] = D[r, piv], D[r, k]
                P[r, k], P[r, piv] = P[r, piv], P[r, k]
            end
            for c in 1:n
                D[k, c], D[piv, c] = D[piv, c], D[k, c]
            end
        end
        inv_dkk = coeff_inv(d, D[k, k])
        for j in (k+1):n
            if !coeff_iszero(d, D[k, j])
                factor = coeff_mul(d, D[k, j], inv_dkk)
                # Col j -= factor * Col k, Row j -= factor * Row k
                for r in 1:n
                    D[r, j] = coeff_sub(d, D[r, j], coeff_mul(d, factor, D[r, k]))
                    P[r, j] = coeff_sub(d, P[r, j], coeff_mul(d, factor, P[r, k]))
                end
                for c in 1:n
                    D[j, c] = coeff_sub(d, D[j, c], coeff_mul(d, factor, D[k, c]))
                end
            end
        end
    end

    # Independent verification: P^T G P == D, D diagonal, P invertible
    PtGP = _p4d_mat_mul(d, _p4d_mat_mul(d, _p4d_mat_transpose(P), B.gram), P)
    is_diag = all(i == j || coeff_iszero(d, D[i, j]) for i in 1:n, j in 1:n)
    inv_chk = _p4d_mat_inv(d, P)
    ok = is_diag && inv_chk.invertible && _p4d_mat_equal(d, PtGP, D)
    diag_entries = Any[D[i, i] for i in 1:n]
    return (status=ok ? :VERIFIED : :FAILED, P=P, D=D, diagonal=diag_entries, verified=ok,
        reason=ok ? "Verified congruence diagonalization P^T G P = D." : "Congruence diagonalization verification failed.")
end
