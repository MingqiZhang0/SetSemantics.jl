# Algebra Phase 4C — K[x]-Modules for Linear Operators, Invariant Factors,
# Cyclic Subspaces, Rational Canonical Form & Complete Operator Similarity
#
# Reuses:
# - Phase 3C `UnivariatePolynomialRing`, `UnivariatePolynomial`, `poly_mul`, `poly_add`, `poly_const`, `generator`
# - Phase 4B `EffectiveVectorSpace`, `EffectiveLinearMap`, `VectorSpaceBasis`, `canonical_basis`,
#   `linear_map_matrix`, `basis_coordinates`, `reconstruct_vector`, `solve_linear_relations`
# - GEN4D `characteristic_polynomial`, `minimal_polynomial`, `exact_matrix_inverse`
# - Phase 4C generic `smith_normal_form` (NO special-case SNF for operators!)
#
# Mathematical boundary:
# - `xI - A` is strictly formed over the polynomial PID `K[x]`, NEVER over the
#   rational function field `K(x)` (where `xI - A` would be invertible and have trivial cokernel).

"""
    OperatorPolynomialModule{D, C}

Interprets a finite-dimensional linear operator `T : V → V` over a verified field `K`
as a `K[x]`-module `M_T` with `p(x) · v = p(T)(v)`, together with its presentation
matrix `xI - A ∈ M_n(K[x])` relative to an ordered basis `B` of `V`.
"""
struct OperatorPolynomialModule{D, C}
    space::EffectiveVectorSpace
    operator::EffectiveLinearMap
    basis::VectorSpaceBasis
    matrix_A::Matrix{C}
    poly_ring::UnivariatePolynomialRing{D, C}
    pid::EffectiveEuclideanDomain{UnivariatePolynomial{D, C}}
    char_matrix::RingMatrix{UnivariatePolynomial{D, C}}   # xI - A over K[x]
end

Base.show(io::IO, M::OperatorPolynomialModule) =
    print(io, "OperatorPolynomialModule($(M.operator.name) on $(M.space.name), dim=$(length(M.basis)), ring=$(M.poly_ring.name))")

"""
    operator_polynomial_module(T::EffectiveLinearMap; basis=canonical_basis(T.domain), var=:x) -> OperatorPolynomialModule

Constructs the `K[x]`-module `M_T` and polynomial relation matrix `xI - A ∈ M_n(K[x])`.
"""
function operator_polynomial_module(
        T::EffectiveLinearMap;
        basis::Union{Nothing, VectorSpaceBasis} = nothing,
        var::Symbol = :x)
    _assert_certified_linear_map(T, "operator_polynomial_module")
    _assert_same_vector_space(T.domain, T.codomain, "operator_polynomial_module (must be endomorphism)")
    V = T.domain
    B = basis !== nothing ? basis : canonical_basis(V)
    _assert_same_vector_space(V, B.space, "operator_polynomial_module basis")
    B.scope == :full_space || throw(ArgumentError("Basis must be a :full_space basis of '$(V.name)'."))

    D = V.coeff_domain
    C = coeff_type(D)
    A = linear_map_matrix(T; domain_basis=B, codomain_basis=B).matrix
    n = length(B)

    R_poly = univariate_polynomial_ring(D, var)
    pid = polynomial_effective_pid(R_poly)
    x = generator(R_poly)

    # Build xI - A over K[x]
    P_mat = ring_zero_matrix(pid, n, n)
    for j in 1:n, i in 1:n
        neg_aij = poly_const(R_poly, coeff_neg(D, A[i, j]))
        P_mat.entries[i, j] = (i == j) ? poly_add(x, neg_aij) : neg_aij
    end
    return OperatorPolynomialModule{typeof(D), C}(V, T, B, A, R_poly, pid, P_mat)
end

"""
    operator_poly_action(op_mod::OperatorPolynomialModule, p::UnivariatePolynomial, v)

Computes the `K[x]`-module action `p(x) · v = p(T)(v) ∈ V`.
"""
function operator_poly_action(op_mod::OperatorPolynomialModule, p::UnivariatePolynomial, v)
    V = op_mod.space
    T = op_mod.operator
    _assert_vector_in_space(V, v, "operator_poly_action")
    poly_iszero(p) && return vector_zero(V)
    d = poly_degree(p)
    # Horner's method: p(T)(v) = c_0 v + T(c_1 v + T(...))
    acc = vector_scale(V, poly_coeff(p, d), v)
    for k in (d - 1):-1:0
        acc = vector_add(V, T(acc), vector_scale(V, poly_coeff(p, k), v))
    end
    return acc
end

"""
    eval_poly_vector_map(op_mod::OperatorPolynomialModule, p_vec::AbstractVector)

Evaluates the canonical surjective `K[x]`-module homomorphism
`Φ : K[x]^n → V`, `Φ(p_1, ..., p_n) = Σ_i p_i(T)(b_i)`.
"""
function eval_poly_vector_map(op_mod::OperatorPolynomialModule, p_vec::AbstractVector)
    V = op_mod.space
    B = op_mod.basis
    length(p_vec) == length(B) ||
        throw(DimensionMismatch("Expected $(length(B)) polynomials, got $(length(p_vec))."))
    acc = vector_zero(V)
    for (p_i, b_i) in zip(p_vec, B.vectors)
        acc = vector_add(V, acc, operator_poly_action(op_mod, p_i, b_i))
    end
    return acc
end

# ---------------------------------------------------------------------------
# Companion Matrix (Column Convention)
# ---------------------------------------------------------------------------

"""
    companion_matrix(D::CoefficientDomain, f::UnivariatePolynomial) -> Matrix

Constructs the companion matrix `C(f)` of a monic polynomial
`f(x) = x^d + c_{d-1} x^{d-1} + ... + c_0` in column convention:
- subdiagonal entries `C[i+1, i] = 1` for `1 ≤ i < d`,
- last column `C[i, d] = -c_{i-1}` for `1 ≤ i ≤ d`.
"""
function companion_matrix(D::CoefficientDomain, f::UnivariatePolynomial)
    C = coeff_type(D)
    !poly_iszero(f) || throw(ArgumentError("Companion matrix undefined for zero polynomial."))
    d = poly_degree(f)
    d >= 1 || throw(ArgumentError("Companion matrix requires degree ≥ 1, got degree $(d)."))
    coeff_equal(D, poly_leading_coeff(f), coeff_one(D)) ||
        throw(ArgumentError("Companion matrix requires a monic polynomial."))
    M = fill(coeff_zero(D), d, d)
    o = coeff_one(D)
    for i in 1:(d - 1)
        M[i + 1, i] = o
    end
    for i in 1:d
        M[i, d] = coeff_neg(D, poly_coeff(f, i - 1))
    end
    return M
end

# ---------------------------------------------------------------------------
# Cyclic Subspace & Vector Minimal Annihilating Polynomial
# ---------------------------------------------------------------------------

"""
    cyclic_subspace(T::EffectiveLinearMap, v; var=:x) -> NamedTuple

Computes the `T`-cyclic subspace `C_T(v) = span_K{v, Tv, T²v, ...}` and the
monic minimal annihilating polynomial `μ_{T,v}(x)` of `v`.
"""
function cyclic_subspace(T::EffectiveLinearMap, v; var::Symbol = :x)
    _assert_certified_linear_map(T, "cyclic_subspace")
    _assert_same_vector_space(T.domain, T.codomain, "cyclic_subspace")
    V = T.domain
    _assert_vector_in_space(V, v, "cyclic_subspace")
    D = V.coeff_domain
    R_poly = univariate_polynomial_ring(D, var)

    if vector_iszero(V, v)
        return (
            generator = v,
            basis_vectors = Any[],
            dimension = 0,
            annihilating_poly = poly_one(R_poly),
            subspace = span_subspace(V, Any[])
        )
    end

    powers = Any[v]
    cur = v
    while true
        nxt = T(cur)
        rel = solve_linear_relations(V, vcat(powers, Any[nxt]))
        if !isempty(rel.relation_basis)
            # Last vector nxt is a linear combination of powers:
            # Σ_{k=0}^{d-1} r_k T^k v + r_d T^d v = 0, with r_d ≠ 0
            r = rel.relation_basis[1]
            d = length(powers)
            rd_inv = coeff_inv(D, r[d + 1])
            coeffs = [coeff_mul(D, r[k], rd_inv) for k in 1:(d + 1)]
            ann = univariate_poly(R_poly, coeffs)
            return (
                generator = v,
                basis_vectors = powers,
                dimension = d,
                annihilating_poly = ann,
                subspace = span_subspace(V, powers)
            )
        end
        push!(powers, nxt)
        cur = nxt
    end
end

# ---------------------------------------------------------------------------
# Operator Invariant Factors & Rational Canonical Form
# ---------------------------------------------------------------------------

"""
    RationalCanonicalFormResult{D, C}

Complete Rational Canonical Form of a linear operator `T : V → V`:
- `op_module`: underlying `OperatorPolynomialModule` (`xI - A` over `K[x]`)
- `snf`: generic `SmithNormalFormResult` of `xI - A`
- `invariant_factors`: non-unit monic invariant factors `f_1 | f_2 | ... | f_s`
- `characteristic_poly`: `∏_i f_i` (monic)
- `minimal_poly`: `f_s` (or `1` if `dim(V) == 0`)
- `cyclic_generators`: actual vectors `w_1, ..., w_s ∈ V` reconstructed via `Φ(U⁻¹ e_k)`
- `cyclic_basis_vectors`: ordered cyclic basis `(w_1, Tw_1, ..., T^{d_s-1} w_s)` in `V`
- `companion_blocks`: `[C(f_1), ..., C(f_s)]`
- `rcf_matrix`: block diagonal `C = diag(C(f_1), ..., C(f_s))`
- `similarity_matrix`: `P` (columns = coordinates of `cyclic_basis_vectors` in `basis`)
- `similarity_inverse`: `P⁻¹`
"""
struct RationalCanonicalFormResult{D, C}
    op_module::OperatorPolynomialModule{D, C}
    snf::SmithNormalFormResult{UnivariatePolynomial{D, C}}
    invariant_factors::Vector{UnivariatePolynomial{D, C}}
    characteristic_poly::UnivariatePolynomial{D, C}
    minimal_poly::UnivariatePolynomial{D, C}
    cyclic_generators::Vector{Any}
    cyclic_basis_vectors::Vector{Any}
    companion_blocks::Vector{Matrix{C}}
    rcf_matrix::Matrix{C}
    similarity_matrix::Matrix{C}
    similarity_inverse::Matrix{C}
end

Base.show(io::IO, res::RationalCanonicalFormResult) =
    print(io, "RationalCanonicalFormResult($(res.op_module.operator.name), blocks=$(length(res.invariant_factors)), dim=$(size(res.rcf_matrix, 1)))")

"""
    rational_canonical_form(T::EffectiveLinearMap; basis=canonical_basis(T.domain), var=:x) -> RationalCanonicalFormResult

Computes the Rational Canonical Form of `T : V → V` via the generic Smith Normal Form
of `xI - A` over `K[x]`, constructing actual cyclic generators in `V` and the exact
similarity transformation `P` satisfying `P⁻¹ A P = C`.
"""
function rational_canonical_form(
        T::EffectiveLinearMap;
        basis::Union{Nothing, VectorSpaceBasis} = nothing,
        var::Symbol = :x)
    op_mod = operator_polynomial_module(T; basis=basis, var=var)
    V = op_mod.space
    B = op_mod.basis
    D = V.coeff_domain
    C = coeff_type(D)
    R_poly = op_mod.poly_ring
    n = length(B)

    snf = smith_normal_form(op_mod.char_matrix)
    snf.status == :VERIFIED || throw(ErrorException("SNF of xI - A failed: $(snf.reason)"))

    # Handle 0-dimensional space cleanly
    if n == 0
        empty_M = Matrix{C}(undef, 0, 0)
        return RationalCanonicalFormResult{typeof(D), C}(
            op_mod, snf, UnivariatePolynomial{typeof(D), C}[],
            poly_one(R_poly), poly_one(R_poly),
            Any[], Any[], Matrix{C}[], empty_M, empty_M, empty_M
        )
    end

    # Extract non-unit invariant factors and corresponding columns of U⁻¹(x)
    inv_factors = UnivariatePolynomial{typeof(D), C}[]
    cyclic_gens = Any[]
    cyclic_basis = Any[]
    blocks = Matrix{C}[]
    Uinv = snf.left_inverse

    for k in 1:snf.rank
        f_k = snf.invariant_factors[k]
        pid_is_unit(op_mod.pid, f_k) && continue
        push!(inv_factors, f_k)
        # Column k of U⁻¹(x) mapped to V via Φ gives the exact cyclic generator w_k!
        p_col = _extract_col(Uinv, k)
        w_k = eval_poly_vector_map(op_mod, p_col)
        push!(cyclic_gens, w_k)
        d_k = poly_degree(f_k)
        cur = w_k
        for step in 1:d_k
            push!(cyclic_basis, cur)
            if step < d_k
                cur = T(cur)
            end
        end
        push!(blocks, companion_matrix(D, f_k))
    end

    # Characteristic polynomial = ∏ f_i, minimal polynomial = f_s
    char_poly = poly_one(R_poly)
    for f in inv_factors
        char_poly = poly_mul(char_poly, f)
    end
    min_poly = isempty(inv_factors) ? poly_one(R_poly) : inv_factors[end]

    # Assemble block-diagonal RCF matrix C
    C_mat = fill(coeff_zero(D), n, n)
    offset = 0
    for blk in blocks
        sz = size(blk, 1)
        for j in 1:sz, i in 1:sz
            C_mat[offset + i, offset + j] = blk[i, j]
        end
        offset += sz
    end

    # Assemble similarity matrix P (columns = coordinates of cyclic_basis in B)
    P_mat = Matrix{C}(undef, n, n)
    for j in 1:n
        cr = basis_coordinates(B, cyclic_basis[j])
        cr.status == :UNIQUE_COORDINATES ||
            throw(ErrorException("Failed to express cyclic basis vector $(j) in basis B."))
        for i in 1:n
            P_mat[i, j] = cr.coordinates[i]
        end
    end

    inv_res = exact_matrix_inverse(D, P_mat)
    inv_res.invertible || throw(ErrorException("Constructed cyclic basis matrix P is not invertible."))
    Pinv = inv_res.inverse

    return RationalCanonicalFormResult{typeof(D), C}(
        op_mod, snf, inv_factors, char_poly, min_poly,
        cyclic_gens, cyclic_basis, blocks, C_mat, P_mat, Pinv
    )
end

function _field_mat_mul(D::CoefficientDomain, A::Matrix{C}, B::Matrix{C})::Matrix{C} where {C}
    m, k = size(A)
    k2, n = size(B)
    k == k2 || throw(DimensionMismatch("Cannot multiply $(size(A)) by $(size(B))."))
    M = fill(coeff_zero(D), m, n)
    for j in 1:n, i in 1:m
        s = coeff_zero(D)
        for t in 1:k
            s = coeff_add(D, s, coeff_mul(D, A[i, t], B[t, j]))
        end
        M[i, j] = s
    end
    return M
end

function _field_mat_eq(D::CoefficientDomain, A::Matrix{C}, B::Matrix{C})::Bool where {C}
    size(A) == size(B) || return false
    for j in 1:size(A, 2), i in 1:size(A, 1)
        coeff_equal(D, A[i, j], B[i, j]) || return false
    end
    return true
end

"""
    verify_rational_canonical_form(res::RationalCanonicalFormResult) -> NamedTuple

Independently verifies:
1. `verify_smith_normal_form(res.snf)`
2. `A * P == P * C`
3. `P * P⁻¹ == I` and `P⁻¹ * P == I`
4. `f_i(T)(w_i) == 0` for every cyclic generator `w_i`
5. `∏ f_i == GEN4D characteristic_polynomial(D, A)` and `f_s == GEN4D minimal_polynomial(D, A)`.
"""
function verify_rational_canonical_form(res::RationalCanonicalFormResult)
    op_mod = res.op_module
    V = op_mod.space
    D = V.coeff_domain
    A = op_mod.matrix_A
    P = res.similarity_matrix
    Pinv = res.similarity_inverse
    C_mat = res.rcf_matrix
    n = size(A, 1)

    checks = Dict{Symbol, Bool}()
    checks[:snf_verified] = verify_smith_normal_form(res.snf; check_replay=false).verified
    checks[:ap_equals_pc] = _field_mat_eq(D, _field_mat_mul(D, A, P), _field_mat_mul(D, P, C_mat))

    I_n = fill(coeff_zero(D), n, n)
    for i in 1:n
        I_n[i, i] = coeff_one(D)
    end
    checks[:p_invertible] = _field_mat_eq(D, _field_mat_mul(D, P, Pinv), I_n) &&
                            _field_mat_eq(D, _field_mat_mul(D, Pinv, P), I_n)

    # Verify f_i(T)(w_i) == 0
    ann_ok = true
    for (f_i, w_i) in zip(res.invariant_factors, res.cyclic_generators)
        if !vector_iszero(V, operator_poly_action(op_mod, f_i, w_i))
            ann_ok = false
            break
        end
    end
    checks[:cyclic_annihilation] = ann_ok

    # Cross-check against GEN4D characteristic_polynomial and minimal_polynomial
    if n > 0
        v_str = op_mod.poly_ring.var.display_name
        cp_gen4d = characteristic_polynomial(A, D; var=v_str)
        mp_gen4d = minimal_polynomial(A, D; var=v_str)
        cp_our = to_exact_univariate_poly(res.characteristic_poly)
        mp_our = to_exact_univariate_poly(res.minimal_poly)
        checks[:matches_gen4d_charpoly] = (cp_gen4d.polynomial == cp_our)
        checks[:matches_gen4d_minpoly] = (mp_gen4d.polynomial == mp_our)
    else
        checks[:matches_gen4d_charpoly] = true
        checks[:matches_gen4d_minpoly] = true
    end

    ok = all(values(checks))
    return (verified = ok, checks = checks)
end

"""
    check_operators_similar(T1::EffectiveLinearMap, T2::EffectiveLinearMap; var=:x) -> NamedTuple

Complete similarity decision for two finite-dimensional linear operators over the
same verified field `K` using the canonical invariant factors of `xI - A_1` and `xI - A_2`.
If similar, constructs an explicit invertible matrix `S` satisfying `S * A_1 == A_2 * S`
(equivalently `S⁻¹ * A_2 * S == A_1`).
"""
function check_operators_similar(T1::EffectiveLinearMap, T2::EffectiveLinearMap; var::Symbol = :x)
    _assert_same_scalar_field(T1.domain, T2.domain, "check_operators_similar")
    rcf1 = rational_canonical_form(T1; var=var)
    rcf2 = rational_canonical_form(T2; var=var)
    D = T1.domain.coeff_domain

    f1 = rcf1.invariant_factors
    f2 = rcf2.invariant_factors
    same = (size(rcf1.rcf_matrix) == size(rcf2.rcf_matrix)) &&
           (length(f1) == length(f2)) &&
           all(i -> to_exact_univariate_poly(f1[i]) == to_exact_univariate_poly(f2[i]), 1:length(f1))

    if !same
        return (
            similar = false,
            similarity_matrix = nothing,
            invariant_factors_1 = f1,
            invariant_factors_2 = f2,
            rcf_1 = rcf1,
            rcf_2 = rcf2,
            reason = "Operators are NOT similar: invariant factors differ."
        )
    end

    # P1⁻¹ A1 P1 = C = P2⁻¹ A2 P2 => (P2 P1⁻¹) A1 = A2 (P2 P1⁻¹)
    S = _field_mat_mul(D, rcf2.similarity_matrix, rcf1.similarity_inverse)
    return (
        similar = true,
        similarity_matrix = S,
        invariant_factors_1 = f1,
        invariant_factors_2 = f2,
        rcf_1 = rcf1,
        rcf_2 = rcf2,
        reason = "Operators are similar: identical canonical invariant factors with explicit similarity matrix S."
    )
end
