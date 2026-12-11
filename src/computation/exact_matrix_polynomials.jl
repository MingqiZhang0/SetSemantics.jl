# JMC-GEN4D: Exact Univariate Polynomials, Characteristic Polynomial (Berkowitz),
# Minimal Polynomial (GEN4C Linear Dependence), Quadratic Field ℚ(√d) & Exact Eigenspaces.
#
# Mathematical contracts:
# - Characteristic polynomial χ_A(λ) = det(λI - A) is computed via the division-free
#   Berkowitz algorithm, valid over ANY field (including RationalDomain and
#   FiniteFieldPrimeDomain of any prime characteristic p, with no division by k!).
# - Independent verification checks: monic, degree n, trace coeff == -tr(A),
#   constant term == (-1)^n det(A), and Cayley-Hamilton χ_A(A) == 0.
# - Minimal polynomial m_A(λ) is computed via GEN4C exact linear dependence on
#   I, A, A², ..., A^d, independently verifying BOTH m_A(A) == 0 AND strict linear
#   independence of {I, A, ..., A^{d-1}}, plus exact divisibility m_A | χ_A.
# - Annihilating polynomials record σ(A) ⊆ {λ : p(λ) = 0} and NEVER falsely claim
#   that every root of p(λ) is an eigenvalue of A.

# ---------------------------------------------------------------------------
# 1. Exact Univariate Polynomial over CoefficientDomain
# ---------------------------------------------------------------------------

"""
    ExactUnivariatePoly{D<:CoefficientDomain, C}

Exact univariate polynomial `Σ_{k=0}^{d} coeffs[k+1] * var^k` over `domain`.
`coeffs` is trimmed so `coeffs[end] != 0` (empty vector represents the zero polynomial).
"""
struct ExactUnivariatePoly{D<:CoefficientDomain, C}
    domain::D
    var::String
    coeffs::Vector{C}   # ascending degree: coeffs[1] = constant term, coeffs[d+1] = leading coeff
end

function exact_univariate_poly(d::D, coeffs::AbstractVector; var::String = "λ") where {D<:CoefficientDomain}
    C = coeff_type(d)
    cs = C[coeff_coerce(d, c) for c in coeffs]
    while !isempty(cs) && coeff_iszero(d, cs[end])
        pop!(cs)
    end
    return ExactUnivariatePoly{D, C}(d, var, cs)
end

poly_iszero(p::ExactUnivariatePoly) = isempty(p.coeffs)
poly_degree(p::ExactUnivariatePoly) = isempty(p.coeffs) ? -1 : length(p.coeffs) - 1
poly_leading_coeff(p::ExactUnivariatePoly) = isempty(p.coeffs) ? coeff_zero(p.domain) : p.coeffs[end]
poly_is_monic(p::ExactUnivariatePoly) = !isempty(p.coeffs) && (p.coeffs[end] == coeff_one(p.domain))

Base.:(==)(p::ExactUnivariatePoly{D, C}, q::ExactUnivariatePoly{D, C}) where {D, C} =
    p.domain == q.domain && p.coeffs == q.coeffs

function poly_add(p::ExactUnivariatePoly{D, C}, q::ExactUnivariatePoly{D, C})::ExactUnivariatePoly{D, C} where {D, C}
    d = p.domain
    n = max(length(p.coeffs), length(q.coeffs))
    out = Vector{C}(undef, n)
    for i in 1:n
        a = i <= length(p.coeffs) ? p.coeffs[i] : coeff_zero(d)
        b = i <= length(q.coeffs) ? q.coeffs[i] : coeff_zero(d)
        out[i] = coeff_add(d, a, b)
    end
    return exact_univariate_poly(d, out; var=p.var)
end

function poly_sub(p::ExactUnivariatePoly{D, C}, q::ExactUnivariatePoly{D, C})::ExactUnivariatePoly{D, C} where {D, C}
    d = p.domain
    n = max(length(p.coeffs), length(q.coeffs))
    out = Vector{C}(undef, n)
    for i in 1:n
        a = i <= length(p.coeffs) ? p.coeffs[i] : coeff_zero(d)
        b = i <= length(q.coeffs) ? q.coeffs[i] : coeff_zero(d)
        out[i] = coeff_sub(d, a, b)
    end
    return exact_univariate_poly(d, out; var=p.var)
end

function poly_mul(p::ExactUnivariatePoly{D, C}, q::ExactUnivariatePoly{D, C})::ExactUnivariatePoly{D, C} where {D, C}
    d = p.domain
    (poly_iszero(p) || poly_iszero(q)) && return exact_univariate_poly(d, C[]; var=p.var)
    out = [coeff_zero(d) for _ in 1:(length(p.coeffs) + length(q.coeffs) - 1)]
    for i in eachindex(p.coeffs), j in eachindex(q.coeffs)
        out[i + j - 1] = coeff_add(d, out[i + j - 1], coeff_mul(d, p.coeffs[i], q.coeffs[j]))
    end
    return exact_univariate_poly(d, out; var=p.var)
end

"""
    poly_divrem(p, q) -> Tuple{ExactUnivariatePoly, ExactUnivariatePoly}

Exact Euclidean polynomial division over a field `d`: returns `(quot, rem)` with `p == q * quot + rem`.
"""
function poly_divrem(p::ExactUnivariatePoly{D, C}, q::ExactUnivariatePoly{D, C}) where {D, C}
    d = p.domain
    coeff_is_field(d) || throw(ArgumentError("poly_divrem requires a field"))
    poly_iszero(q) && throw(DivideError())
    rem = copy(p.coeffs)
    dq = poly_degree(q)
    lc_inv = coeff_inv(d, q.coeffs[end])
    if length(rem) - 1 < dq
        return (exact_univariate_poly(d, C[]; var=p.var), p)
    end
    quot = [coeff_zero(d) for _ in 1:(length(rem) - dq)]
    while length(rem) - 1 >= dq && !isempty(rem)
        shift = length(rem) - 1 - dq
        factor = coeff_mul(d, rem[end], lc_inv)
        quot[shift + 1] = factor
        for j in 0:dq
            rem[shift + j + 1] = coeff_sub(d, rem[shift + j + 1], coeff_mul(d, factor, q.coeffs[j + 1]))
        end
        while !isempty(rem) && coeff_iszero(d, rem[end])
            pop!(rem)
        end
    end
    return (exact_univariate_poly(d, quot; var=p.var), exact_univariate_poly(d, rem; var=p.var))
end

poly_divides(q::ExactUnivariatePoly{D, C}, p::ExactUnivariatePoly{D, C}) where {D, C} =
    !poly_iszero(q) && poly_iszero(poly_divrem(p, q)[2])

function poly_eval(p::ExactUnivariatePoly{D, C}, x::C)::C where {D, C}
    d = p.domain
    acc = coeff_zero(d)
    for k in length(p.coeffs):-1:1
        acc = coeff_add(d, coeff_mul(d, acc, x), p.coeffs[k])
    end
    return acc
end

"""
    eval_matrix_poly(p::ExactUnivariatePoly{D, C}, A::Matrix{C}) -> Matrix{C}

Evaluates `p(A) = Σ_k coeffs[k+1] * A^k` exactly using Horner's method.
"""
function eval_matrix_poly(p::ExactUnivariatePoly{D, C}, A::Matrix{C})::Matrix{C} where {D, C}
    d = p.domain
    n, m = size(A)
    n == m || throw(DimensionMismatch("eval_matrix_poly requires a square matrix"))
    poly_iszero(p) && return _exact_zero_matrix(d, n, n)
    I_n = _exact_identity_matrix(d, n)
    acc = _exact_matsmul(d, p.coeffs[end], I_n)
    for k in (length(p.coeffs) - 1):-1:1
        acc = _exact_matadd(d, _exact_matmul(d, acc, A), _exact_matsmul(d, p.coeffs[k], I_n))
    end
    return acc
end

# ---------------------------------------------------------------------------
# 2. Exact Characteristic Polynomial (Division-Free Berkowitz Algorithm)
# ---------------------------------------------------------------------------

struct CharacteristicPolyResult{D<:CoefficientDomain, C}
    status::Symbol                  # :SUCCESS, :RESOURCE_LIMIT, :INVALID_INPUT
    polynomial::Union{Nothing, ExactUnivariatePoly{D, C}}
    algorithm::String
    verified::Bool
    verification_checks::Dict{Symbol, Bool}
    reason::String
end

"""
    characteristic_polynomial(A::AbstractMatrix, domain::D; var="λ", max_dim=32) -> CharacteristicPolyResult{D, C}

Computes the exact characteristic polynomial `χ_A(λ) = det(λI - A)` via the
division-free Berkowitz algorithm (valid over `RationalDomain` and `FiniteFieldPrimeDomain`
of ANY prime characteristic `p`).

Independently verifies:
- monic of degree `n`
- `λ^{n-1}` coefficient equals `-tr(A)`
- constant term equals `(-1)^n det(A)` (via independent Gaussian elimination)
- Cayley-Hamilton identity `χ_A(A) == 0`
"""
function characteristic_polynomial(
        A::AbstractMatrix,
        domain::D;
        var::String = "λ",
        max_dim::Int = 32) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    n, m = size(A)
    if n != m
        return CharacteristicPolyResult{D, C}(:INVALID_INPUT, nothing, "Berkowitz", false,
            Dict{Symbol, Bool}(), "Matrix must be square, got ($(n)×$(m)).")
    end
    if n > max_dim
        return CharacteristicPolyResult{D, C}(:RESOURCE_LIMIT, nothing, "Berkowitz", false,
            Dict{Symbol, Bool}(), "Matrix dimension $(n) exceeds max_dim=$(max_dim).")
    end
    if n == 0
        p0 = exact_univariate_poly(domain, C[coeff_one(domain)]; var=var)
        return CharacteristicPolyResult{D, C}(:SUCCESS, p0, "Berkowitz(n=0)", true,
            Dict{Symbol, Bool}(:monic => true, :degree => true),
            "Characteristic polynomial of 0×0 matrix is 1.")
    end

    Ae = Matrix{C}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])

    # Berkowitz algorithm (descending degree vector v of length k+1)
    # Start from k = n: v = [1, -Ae[n, n]]
    v = C[coeff_one(domain), coeff_neg(domain, Ae[n, n])]

    for k in (n-1):-1:1
        a = Ae[k, k]
        len_sub = n - k
        # R is 1 × len_sub, Cvec is len_sub × 1, M is len_sub × len_sub
        R = C[Ae[k, k + j] for j in 1:len_sub]
        Cvec = C[Ae[k + i, k] for i in 1:len_sub]
        M = Ae[(k+1):n, (k+1):n]

        # Build first column of Toeplitz matrix T_k (length len_sub + 2):
        # t[1] = 1, t[2] = -a, t[r+2] = -(R * M^{r-1} * Cvec) for r = 1..len_sub
        tcol = Vector{C}(undef, len_sub + 2)
        tcol[1] = coeff_one(domain)
        tcol[2] = coeff_neg(domain, a)
        cur = copy(Cvec)
        for r in 1:len_sub
            # dot(R, cur)
            s = coeff_zero(domain)
            for idx in 1:len_sub
                s = coeff_add(domain, s, coeff_mul(domain, R[idx], cur[idx]))
            end
            tcol[r + 2] = coeff_neg(domain, s)
            if r < len_sub
                nxt = Vector{C}(undef, len_sub)
                for i in 1:len_sub
                    acc = coeff_zero(domain)
                    for j in 1:len_sub
                        acc = coeff_add(domain, acc, coeff_mul(domain, M[i, j], cur[j]))
                    end
                    nxt[i] = acc
                end
                cur = nxt
            end
        end

        # Multiply Toeplitz T_k ((len_sub+2) × (len_sub+1)) by v (len_sub+1)
        v_new = [coeff_zero(domain) for _ in 1:(len_sub + 2)]
        for i in 1:(len_sub + 2)
            acc = coeff_zero(domain)
            for j in 1:min(i, len_sub + 1)
                acc = coeff_add(domain, acc, coeff_mul(domain, tcol[i - j + 1], v[j]))
            end
            v_new[i] = acc
        end
        v = v_new
    end

    # v is in descending degree order [c_n, c_{n-1}, ..., c_0]; reverse to ascending
    poly = exact_univariate_poly(domain, reverse(v); var=var)

    # Independent verification
    checks = Dict{Symbol, Bool}()
    checks[:monic] = poly_is_monic(poly)
    checks[:degree] = (poly_degree(poly) == n)
    tr_val = exact_trace(domain, Ae)
    checks[:trace_coeff] = (poly.coeffs[n] == coeff_neg(domain, tr_val))
    if coeff_is_field(domain)
        det_val = exact_determinant(domain, Ae)
        expected_const = isodd(n) ? coeff_neg(domain, det_val) : det_val
        checks[:const_term_det] = (poly.coeffs[1] == expected_const)
    end
    ch_mat = eval_matrix_poly(poly, Ae)
    checks[:cayley_hamilton] = (ch_mat == _exact_zero_matrix(domain, n, n))

    all_ok = all(values(checks))
    return CharacteristicPolyResult{D, C}(:SUCCESS, poly, "Berkowitz(division-free)", all_ok, checks,
        all_ok ? "Exact characteristic polynomial computed via Berkowitz and independently verified." :
                 "Characteristic polynomial verification failed.")
end

# ---------------------------------------------------------------------------
# 3. Exact Minimal Polynomial (Reusing GEN4C Exact Linear Solver)
# ---------------------------------------------------------------------------

struct MinimalPolyResult{D<:CoefficientDomain, C}
    status::Symbol                  # :SUCCESS, :RESOURCE_LIMIT, :INVALID_INPUT, :UNSUPPORTED
    polynomial::Union{Nothing, ExactUnivariatePoly{D, C}}
    verified::Bool
    verification_checks::Dict{Symbol, Bool}
    reason::String
end

"""
    minimal_polynomial(A::AbstractMatrix, domain::D; var="λ", max_dim=24, charpoly=nothing) -> MinimalPolyResult{D, C}

Computes the exact minimal polynomial `m_A(λ)` of `A` over field `domain` by finding
the smallest `d >= 1` such that `A^d` is a linear combination of `I, A, ..., A^{d-1}`,
using GEN4C `solve_exact_linear_system`.

Independently verifies:
- `m_A` is monic
- `m_A(A) == 0` (annihilation)
- `{I, A, ..., A^{d-1}}` are strictly linearly independent (minimality!)
- `m_A | χ_A` (divides characteristic polynomial when `charpoly` provided or computed)
"""
function minimal_polynomial(
        A::AbstractMatrix,
        domain::D;
        var::String = "λ",
        max_dim::Int = 24,
        charpoly::Union{Nothing, ExactUnivariatePoly} = nothing) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    n, m = size(A)
    if n != m
        return MinimalPolyResult{D, C}(:INVALID_INPUT, nothing, false, Dict{Symbol, Bool}(),
            "Minimal polynomial requires a square matrix, got ($(n)×$(m)).")
    end
    if !coeff_is_field(domain)
        return MinimalPolyResult{D, C}(:UNSUPPORTED, nothing, false, Dict{Symbol, Bool}(),
            "Minimal polynomial requires a field, got $(coeff_domain_name(domain)).")
    end
    if n > max_dim
        return MinimalPolyResult{D, C}(:RESOURCE_LIMIT, nothing, false, Dict{Symbol, Bool}(),
            "Matrix dimension $(n) exceeds max_dim=$(max_dim).")
    end
    if n == 0
        p0 = exact_univariate_poly(domain, C[coeff_one(domain)]; var=var)
        return MinimalPolyResult{D, C}(:SUCCESS, p0, true,
            Dict{Symbol, Bool}(:monic => true, :zero_dim_convention => true),
            "Minimal polynomial of 0×0 matrix is 1 by convention.")
    end

    Ae = Matrix{C}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])
    powers = Matrix{C}[_exact_identity_matrix(domain, n)]
    flat_cols = Vector{Vector{C}}([vec(powers[1])])

    for deg in 1:n
        next_pow = _exact_matmul(domain, powers[end], Ae)
        bvec = vec(next_pow)
        # Solve Σ_{k=0}^{deg-1} x_k A^k = A^deg
        M_lin = Matrix{C}(undef, n * n, deg)
        for j in 1:deg, i in 1:(n * n)
            M_lin[i, j] = flat_cols[j][i]
        end
        unks = [ScalarUnknown("c_$(k)", domain; scope_id="minpoly") for k in 0:(deg-1)]
        sys = ExactLinearSystem{D, C}(domain, M_lin, bvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres = solve_exact_linear_system(sys)
        if lres.status == :UNIQUE_SOLUTION
            # A^deg - Σ x_k A^k = 0  =>  m(λ) = λ^deg + Σ (-x_k) λ^k
            cs = C[coeff_neg(domain, lres.solution_space.particular[k]) for k in 1:deg]
            push!(cs, coeff_one(domain))
            mp = exact_univariate_poly(domain, cs; var=var)

            # Independent verification
            checks = Dict{Symbol, Bool}()
            checks[:monic] = poly_is_monic(mp)
            checks[:annihilates] = (eval_matrix_poly(mp, Ae) == _exact_zero_matrix(domain, n, n))
            checks[:strict_minimality_basis_independent] = (lres.solution_space.rank == deg)
            if charpoly !== nothing
                checks[:divides_charpoly] = poly_divides(mp, charpoly)
            elseif n <= 16
                cp_res = characteristic_polynomial(Ae, domain; var=var)
                if cp_res.status == :SUCCESS
                    checks[:divides_charpoly] = poly_divides(mp, cp_res.polynomial)
                end
            end
            all_ok = all(values(checks))
            return MinimalPolyResult{D, C}(:SUCCESS, mp, all_ok, checks,
                all_ok ? "Exact minimal polynomial of degree $(deg) computed and verified (annihilation + minimality + divisibility)." :
                         "Minimal polynomial verification failed.")
        end
        push!(powers, next_pow)
        push!(flat_cols, bvec)
    end

    return MinimalPolyResult{D, C}(:INVALID_INPUT, nothing, false, Dict{Symbol, Bool}(),
        "Unexpected: no linear dependence found up to degree $(n).")
end

# ---------------------------------------------------------------------------
# 4. Rational Roots, Quadratic Field ℚ(√d) & Annihilator Constraints
# ---------------------------------------------------------------------------

function _int_divisors(n::BigInt)::Vector{BigInt}
    n == 0 && return BigInt[1]
    an = abs(n)
    divs = BigInt[]
    limit = isqrt(an)
    for d in BigInt(1):limit
        if mod(an, d) == 0
            push!(divs, d)
            q = div(an, d)
            if q != d
                push!(divs, q)
            end
        end
    end
    return sort!(divs)
end

"""
    rational_roots(p::ExactUnivariatePoly{RationalDomain, Rational{BigInt}}) -> Vector{Tuple{Rational{BigInt}, Int}}

Finds all exact rational roots of `p` with their algebraic multiplicities via the
Rational Root Theorem and exact polynomial division.
"""
function rational_roots(p::ExactUnivariatePoly{RationalDomain, Rational{BigInt}})::Vector{Tuple{Rational{BigInt}, Int}}
    poly_iszero(p) && return Tuple{Rational{BigInt}, Int}[]
    d = p.domain
    cur = p
    roots = Tuple{Rational{BigInt}, Int}[]

    # Factor out λ = 0 first
    mult0 = 0
    while !poly_iszero(cur) && cur.coeffs[1] == 0
        mult0 += 1
        cur = exact_univariate_poly(d, cur.coeffs[2:end]; var=p.var)
    end
    if mult0 > 0
        push!(roots, (Rational{BigInt}(0), mult0))
    end
    poly_degree(cur) <= 0 && return roots

    # Clear denominators to integer polynomial
    lcm_den = reduce(lcm, [denominator(c) for c in cur.coeffs]; init=BigInt(1))
    int_cs = BigInt[numerator(c * lcm_den) for c in cur.coeffs]
    p_divs = _int_divisors(int_cs[1])
    q_divs = _int_divisors(int_cs[end])

    tested = Set{Rational{BigInt}}()
    for pv in p_divs, qv in q_divs
        for sgn in (1, -1)
            cand = Rational{BigInt}(sgn * pv, qv)
            cand in tested && continue
            push!(tested, cand)
            mult = 0
            lin = exact_univariate_poly(d, Rational{BigInt}[-cand, Rational{BigInt}(1)]; var=p.var)
            while poly_degree(cur) >= 1 && poly_eval(cur, cand) == 0
                cur, rem = poly_divrem(cur, lin)
                @assert poly_iszero(rem)
                mult += 1
            end
            if mult > 0
                push!(roots, (cand, mult))
            end
        end
    end
    return sort!(roots; by = first)
end

"""
    QuadraticFieldElement

Exact element `a + b√d` in the quadratic number field `ℚ(√d)` where `d::BigInt`
is non-square (verified at construction). Supports exact `+`, `-`, `*`, `/`, `==`.
"""
struct QuadraticFieldElement
    a::Rational{BigInt}
    b::Rational{BigInt}
    d::BigInt

    function QuadraticFieldElement(a::Rational{BigInt}, b::Rational{BigInt}, d::BigInt)
        d != 0 || throw(ArgumentError("Radicand d cannot be 0"))
        if d > 0
            s = isqrt(d)
            s * s != d || throw(ArgumentError("d = $(d) is a perfect square; ℚ(√$(d)) = ℚ, not a quadratic extension"))
        end
        return new(a, b, d)
    end
end

QuadraticFieldElement(a::Integer, b::Integer, d::Integer) =
    QuadraticFieldElement(Rational{BigInt}(a), Rational{BigInt}(b), BigInt(d))

Base.:(==)(x::QuadraticFieldElement, y::QuadraticFieldElement) = x.d == y.d && x.a == y.a && x.b == y.b
Base.:+(x::QuadraticFieldElement, y::QuadraticFieldElement) = (x.d == y.d || throw(ArgumentError("Mismatched quadratic fields")); QuadraticFieldElement(x.a + y.a, x.b + y.b, x.d))
Base.:-(x::QuadraticFieldElement, y::QuadraticFieldElement) = (x.d == y.d || throw(ArgumentError("Mismatched quadratic fields")); QuadraticFieldElement(x.a - y.a, x.b - y.b, x.d))
Base.:-(x::QuadraticFieldElement) = QuadraticFieldElement(-x.a, -x.b, x.d)
Base.:*(x::QuadraticFieldElement, y::QuadraticFieldElement) = (x.d == y.d || throw(ArgumentError("Mismatched quadratic fields")); QuadraticFieldElement(x.a * y.a + x.b * y.b * x.d, x.a * y.b + x.b * y.a, x.d))
Base.iszero(x::QuadraticFieldElement) = iszero(x.a) && iszero(x.b)
function Base.inv(x::QuadraticFieldElement)
    denom = x.a * x.a - x.b * x.b * x.d
    iszero(denom) && throw(DivideError())
    return QuadraticFieldElement(x.a / denom, -x.b / denom, x.d)
end
Base.:/(x::QuadraticFieldElement, y::QuadraticFieldElement) = x * inv(y)
Base.Float64(x::QuadraticFieldElement) = x.d > 0 ? Float64(x.a) + Float64(x.b) * sqrt(Float64(x.d)) : throw(DomainError(x.d, "Complex quadratic element"))

"""
    AnnihilatorSpectralConstraint{D, C}

Represents the mathematical inclusion `σ(A) ⊆ {λ : p(λ) = 0}` derived from an
annihilating polynomial `p(A) = 0`. Explicitly notes that NOT all roots of `p`
need appear in `σ(A)`.
"""
struct AnnihilatorSpectralConstraint{D<:CoefficientDomain, C}
    polynomial::ExactUnivariatePoly{D, C}
    source::String
    candidate_rational_roots::Vector{Rational{BigInt}}
    all_roots_guaranteed_present::Bool   # always false for an arbitrary annihilator!
    note::String
end

function annihilator_spectral_constraints(
        p::ExactUnivariatePoly{D, C};
        source::String = "algebraic_annihilator")::AnnihilatorSpectralConstraint{D, C} where {D, C}
    cand = p.domain isa RationalDomain ? [r for (r, _) in rational_roots(p)] : Rational{BigInt}[]
    return AnnihilatorSpectralConstraint{D, C}(
        p, source, cand, false,
        "Spectrum inclusion σ(A) ⊆ {λ : p(λ) = 0} only; an annihilating polynomial's roots may include values NOT in σ(A).")
end

# ---------------------------------------------------------------------------
# 5. Exact Eigenspaces (Reusing GEN4C Exact Linear Solver) & Spectral Projectors
# ---------------------------------------------------------------------------

struct ExactEigenspaceResult{D<:CoefficientDomain, C}
    eigenvalue::C
    is_eigenvalue::Bool
    geometric_multiplicity::Int
    basis_vectors::Vector{Vector{C}}
    verified::Bool
    reason::String
end

"""
    exact_eigenspace(A::AbstractMatrix, λ, domain::D) -> ExactEigenspaceResult{D, C}

Computes the exact eigenspace `ker(A - λI)` over field `domain` via GEN4C
`solve_exact_linear_system`. Independently verifies that every basis vector `v`
is nonzero and satisfies `A * v == λ * v`.
"""
function exact_eigenspace(A::AbstractMatrix, λ, domain::D) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    n, m = size(A)
    n == m || throw(DimensionMismatch("exact_eigenspace requires a square matrix"))
    coeff_is_field(domain) || throw(ArgumentError("exact_eigenspace requires a field"))
    lam = coeff_coerce(domain, λ)
    Ae = Matrix{C}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])
    shifted = copy(Ae)
    for i in 1:n
        shifted[i, i] = coeff_sub(domain, shifted[i, i], lam)
    end
    bvec = [coeff_zero(domain) for _ in 1:n]
    unks = [ScalarUnknown("v_$(i)", domain; scope_id="eig") for i in 1:n]
    sys = ExactLinearSystem{D, C}(domain, shifted, bvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
    lres = solve_exact_linear_system(sys)
    sol = lres.solution_space
    sv = verify_linear_solution_space(sys, sol)

    bvecs = sol.nullspace_basis
    # Independently verify v != 0 and A*v == lam*v
    eig_ok = sv.valid
    for v in bvecs
        if all(coeff_iszero(domain, x) for x in v)
            eig_ok = false
        end
        for i in 1:n
            lhs = coeff_zero(domain)
            for j in 1:n
                lhs = coeff_add(domain, lhs, coeff_mul(domain, Ae[i, j], v[j]))
            end
            rhs = coeff_mul(domain, lam, v[i])
            if lhs != rhs
                eig_ok = false
            end
        end
    end

    gmult = length(bvecs)
    return ExactEigenspaceResult{D, C}(
        lam, gmult > 0, gmult, bvecs, eig_ok,
        gmult > 0 ? "Exact eigenspace of dimension $(gmult) verified for λ=$(lam)." :
                    "λ=$(lam) is NOT an eigenvalue of A (ker(A - λI) = {0}).")
end

"""
    spectral_projectors_two_eigenvalues(A, λ1, λ2, domain) -> NamedTuple

For a matrix `A` satisfying `(A - λ1 I)(A - λ2 I) = 0` with `λ1 != λ2` in field `domain`,
constructs `P1 = (A - λ2 I) / (λ1 - λ2)` and `P2 = (A - λ1 I) / (λ2 - λ1)` and verifies:
`P1^2 == P1`, `P2^2 == P2`, `P1*P2 == 0`, `P1 + P2 == I`, `A*P1 == λ1*P1`, `A*P2 == λ2*P2`.
Also checks whether `P1 != 0` and `P2 != 0` (so a zero projector is never claimed as a present eigenvalue!).
"""
function spectral_projectors_two_eigenvalues(A::AbstractMatrix, λ1, λ2, domain::D) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    n, m = size(A)
    n == m || throw(DimensionMismatch("Requires square matrix"))
    l1 = coeff_coerce(domain, λ1)
    l2 = coeff_coerce(domain, λ2)
    diff = coeff_sub(domain, l1, l2)
    coeff_iszero(domain, diff) && throw(ArgumentError("λ1 and λ2 must be distinct"))

    Ae = Matrix{C}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])
    I_n = _exact_identity_matrix(domain, n)
    Z_n = _exact_zero_matrix(domain, n, n)

    inv_d = coeff_inv(domain, diff)
    P1 = _exact_matsmul(domain, inv_d, _exact_matsub(domain, Ae, _exact_matsmul(domain, l2, I_n)))
    P2 = _exact_matsmul(domain, coeff_neg(domain, inv_d), _exact_matsub(domain, Ae, _exact_matsmul(domain, l1, I_n)))

    ok = (_exact_matmul(domain, P1, P1) == P1) &&
         (_exact_matmul(domain, P2, P2) == P2) &&
         (_exact_matmul(domain, P1, P2) == Z_n) &&
         (_exact_matadd(domain, P1, P2) == I_n) &&
         (_exact_matmul(domain, Ae, P1) == _exact_matsmul(domain, l1, P1)) &&
         (_exact_matmul(domain, Ae, P2) == _exact_matsmul(domain, l2, P2))

    return (P1=P1, P2=P2, verified=ok, λ1_present=(P1 != Z_n), λ2_present=(P2 != Z_n))
end
