# Algebra Phase 3C — General Commutative Univariate Polynomial Rings R[x]
#
# Mathematical contracts:
# - R must be a commutative unital ring (`coeff_is_commutative(R) && coeff_is_unital(R)`).
# - Indeterminates carry genuine mathematical identity (`PolynomialVariable`),
#   bound to their parent polynomial ring fingerprint — two rings with variable
#   named `:x` are strictly distinct and cannot be silently mixed.
# - Formal polynomials are strictly distinguished from polynomial functions
#   (e.g. `x^2 - x != 0` in `𝔽₂[x]` even though it evaluates to 0 on every `a ∈ 𝔽₂`).
# - Zero polynomial has `poly_degree_or_neg_inf(0) == -Inf` (never participating
#   in invalid ordinary integer degree arithmetic).
# - `deg(p*q) == deg(p) + deg(q)` holds ONLY when `R` is an integral domain;
#   in rings with zero divisors (e.g. `ℤ/4ℤ`), `deg(p*q) <= deg(p) + deg(q)` and
#   `(2x)^2 = 0` is handled accurately.
# - Lossless bidirectional bridge to/from GEN4D `ExactUnivariatePoly{D, C}`.
# - Honest foundation boundary: infinite carrier `R[x]` is represented effectively
#   (see ADR-001), never claiming a SetSemantics formal infinite carrier exists.

# ---------------------------------------------------------------------------
# 1. Mathematical Variable Identity
# ---------------------------------------------------------------------------

"""
    PolynomialVariable

Genuine mathematical identity for a formal polynomial indeterminate.
Equality depends on `(id, ring_fingerprint, role)` — NEVER on `display_name` alone.
"""
struct PolynomialVariable
    id::Symbol
    display_name::String
    ring_fingerprint::UInt64
    role::Symbol   # :indeterminate (distinct from :free_generator, :parameter, :unknown, :bound_var)
end

Base.:(==)(a::PolynomialVariable, b::PolynomialVariable)::Bool =
    a.id == b.id && a.ring_fingerprint == b.ring_fingerprint && a.role == b.role
Base.hash(v::PolynomialVariable, h::UInt) =
    hash((:PolynomialVariable, v.id, v.ring_fingerprint, v.role), h)
Base.show(io::IO, v::PolynomialVariable) = print(io, v.display_name)

# ---------------------------------------------------------------------------
# 2. Univariate Polynomial Ring R[x]
# ---------------------------------------------------------------------------

const _POLY_RING_COUNTER = Ref{UInt64}(0)

function _next_poly_ring_fingerprint(domain::CoefficientDomain, var_sym::Symbol, salt::UInt64)::UInt64
    _POLY_RING_COUNTER[] += UInt64(1)
    return hash((:UnivariatePolynomialRing, domain, var_sym, salt, _POLY_RING_COUNTER[]))
end

"""
    UnivariatePolynomialRing{D<:CoefficientDomain, C}

Effective commutative unital univariate polynomial ring `R[x]` over a verified
commutative unital `CoefficientDomain` `R`.

Explicitly records structural qualifications:
- `is_commutative_unital`: `true`
- `is_integral_domain`: `coeff_is_integral_domain(R)`
- `is_euclidean_domain`: `coeff_is_field(R)` (for `K[x]` over a field `K`)
- `is_pid`: `coeff_is_field(R)`
- `is_ufd`: `coeff_is_field(R) || R isa IntegerDomain`
- `is_field`: `false` (for nontrivial `R`, `x` has no polynomial inverse in `R[x]`)
- `formal_carrier_status`: `:effective_infinite_representation` (honoring ADR-001)
"""
struct UnivariatePolynomialRing{D<:CoefficientDomain, C}
    domain::D
    var::PolynomialVariable
    fingerprint::UInt64
    name::String
    is_integral_domain::Bool
    is_euclidean_domain::Bool
    is_pid::Bool
    is_ufd::Bool
    is_field::Bool
    formal_carrier_status::Symbol
end

Base.:(==)(a::UnivariatePolynomialRing, b::UnivariatePolynomialRing)::Bool =
    a.fingerprint == b.fingerprint
Base.hash(r::UnivariatePolynomialRing, h::UInt) =
    hash((:UnivariatePolynomialRing, r.fingerprint), h)
Base.show(io::IO, r::UnivariatePolynomialRing) = print(io, r.name)

"""
    univariate_polynomial_ring(domain::D, var::Symbol=:x; name=nothing, var_display=string(var)) -> UnivariatePolynomialRing{D, C}

Construct the univariate polynomial ring `R[x]` over a commutative unital `CoefficientDomain`.
Rejects non-commutative or non-unital coefficient domains.
"""
function univariate_polynomial_ring(
        domain::D,
        var::Symbol = :x;
        name::Union{Nothing, String} = nothing,
        var_display::String = string(var)) where {D<:CoefficientDomain}
    coeff_is_commutative(domain) ||
        throw(ArgumentError("Commutative polynomial ring R[x] requires a commutative coefficient ring; '$(coeff_domain_name(domain))' is not verified commutative."))
    coeff_is_unital(domain) ||
        throw(ArgumentError("Polynomial ring R[x] requires a unital coefficient ring; '$(coeff_domain_name(domain))' is not verified unital."))
    C = coeff_type(domain)
    fp = _next_poly_ring_fingerprint(domain, var, UInt64(0))
    pv = PolynomialVariable(var, var_display, fp, :indeterminate)
    rname = name === nothing ? "$(coeff_domain_name(domain))[$(var_display)]" : name
    is_dom = coeff_is_integral_domain(domain)
    is_fld = coeff_is_field(domain)
    is_euc = is_fld
    is_pid = is_fld
    is_ufd = is_fld || (domain isa IntegerDomain)
    return UnivariatePolynomialRing{D, C}(
        domain, pv, fp, rname, is_dom, is_euc, is_pid, is_ufd, false,
        :effective_infinite_representation
    )
end

"""
    polynomial_ring(domain::D; generators=[:x], name=nothing)

Convenience constructor: returns `UnivariatePolynomialRing` for 1 generator,
or `MultivariatePolynomialRing` for multiple generators.
"""
function polynomial_ring(
        domain::D;
        generators::AbstractVector{Symbol} = [:x],
        name::Union{Nothing, String} = nothing) where {D<:CoefficientDomain}
    isempty(generators) && throw(ArgumentError("polynomial_ring requires at least one generator"))
    if length(generators) == 1
        return univariate_polynomial_ring(domain, generators[1]; name=name)
    else
        return multivariate_polynomial_ring(domain, collect(generators); name=name)
    end
end

# ---------------------------------------------------------------------------
# 3. Univariate Polynomial Element
# ---------------------------------------------------------------------------

"""
    UnivariatePolynomial{D<:CoefficientDomain, C}

Formal univariate polynomial `p(x) = Σ_{i=0}^{d} a_i x^i` in `ring::UnivariatePolynomialRing{D, C}`.
`coeffs` is stored in ascending degree order (`coeffs[1]` = constant term `a_0`),
with trailing zero coefficients trimmed when `coeff_zero_decidable(ring.domain)`.
An empty `coeffs` vector represents the zero polynomial `0`.
"""
struct UnivariatePolynomial{D<:CoefficientDomain, C}
    ring::UnivariatePolynomialRing{D, C}
    coeffs::Vector{C}
end

function _normalize_uni_coeffs(d::D, cs::Vector{C}) where {D<:CoefficientDomain, C}
    out = copy(cs)
    if coeff_zero_decidable(d)
        while !isempty(out) && coeff_iszero(d, out[end])
            pop!(out)
        end
    end
    return out
end

function _coerce_poly_coeff(d::CoefficientDomain, c)
    # Strictly forbid silent Float64 / AbstractFloat conversion into exact rings!
    if c isa AbstractFloat
        throw(ArgumentError("Silent floating-point coercion ($(repr(c))) into exact coefficient domain '$(coeff_domain_name(d))' is prohibited."))
    end
    return coeff_coerce(d, c)
end

"""
    univariate_poly(R::UnivariatePolynomialRing{D, C}, coeffs::AbstractVector) -> UnivariatePolynomial{D, C}

Construct a formal polynomial in `R` from ascending-degree coefficients `[a_0, a_1, ..., a_d]`.
"""
function univariate_poly(R::UnivariatePolynomialRing{D, C}, coeffs::AbstractVector)::UnivariatePolynomial{D, C} where {D, C}
    cs = C[_coerce_poly_coeff(R.domain, c) for c in coeffs]
    return UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(R.domain, cs))
end

"""
    univariate_poly_from_terms(R::UnivariatePolynomialRing{D, C}, terms::AbstractVector{<:Pair{<:Integer, Any}})

Construct a formal polynomial from `(degree => coeff)` pairs, rejecting negative exponents.
"""
function univariate_poly_from_terms(R::UnivariatePolynomialRing{D, C}, terms)::UnivariatePolynomial{D, C} where {D, C}
    isempty(terms) && return poly_zero(R)
    max_d = -1
    for (deg, _) in terms
        deg isa Integer || throw(ArgumentError("Exponent must be a non-negative integer, got $(repr(deg))"))
        deg >= 0 || throw(ArgumentError("Negative polynomial exponent $(deg) is prohibited in $(R.name)"))
        if deg > max_d
            max_d = Int(deg)
        end
    end
    cs = C[coeff_zero(R.domain) for _ in 1:(max_d + 1)]
    for (deg, c) in terms
        cv = _coerce_poly_coeff(R.domain, c)
        cs[Int(deg) + 1] = coeff_add(R.domain, cs[Int(deg) + 1], cv)
    end
    return UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(R.domain, cs))
end

poly_zero(R::UnivariatePolynomialRing{D, C}) where {D, C} = UnivariatePolynomial{D, C}(R, C[])
poly_one(R::UnivariatePolynomialRing{D, C}) where {D, C} =
    coeff_iszero(R.domain, coeff_one(R.domain)) ? poly_zero(R) : UnivariatePolynomial{D, C}(R, C[coeff_one(R.domain)])
poly_const(R::UnivariatePolynomialRing{D, C}, c) where {D, C} = univariate_poly(R, [c])

function generator(R::UnivariatePolynomialRing{D, C}, sym::Symbol = R.var.id)::UnivariatePolynomial{D, C} where {D, C}
    sym == R.var.id || throw(ArgumentError("Ring '$(R.name)' has generator :$(R.var.id), not :$(sym)"))
    return univariate_poly(R, [coeff_zero(R.domain), coeff_one(R.domain)])
end

function _check_same_poly_ring(p::UnivariatePolynomial, q::UnivariatePolynomial)
    p.ring.fingerprint == q.ring.fingerprint ||
        throw(ArgumentError("Cannot mix polynomials from distinct rings '$(p.ring.name)' (fp=$(p.ring.fingerprint)) and '$(q.ring.name)' (fp=$(q.ring.fingerprint))"))
end

# ---------------------------------------------------------------------------
# 4. Predicates, Degree, Leading Coefficient, Leading Term, Equality
# ---------------------------------------------------------------------------

Base.iszero(p::UnivariatePolynomial)::Bool = isempty(p.coeffs)
poly_iszero(p::UnivariatePolynomial)::Bool = isempty(p.coeffs)

"""
    poly_degree_or_neg_inf(p::UnivariatePolynomial) -> Union{Int, Float64}

Returns `-Inf` for the zero polynomial and `deg(p)::Int >= 0` for non-zero polynomials.
"""
poly_degree_or_neg_inf(p::UnivariatePolynomial) = isempty(p.coeffs) ? -Inf : (length(p.coeffs) - 1)

"""
    poly_degree(p::UnivariatePolynomial) -> Int

Returns `deg(p) >= 0` for non-zero polynomials, or `-1` as a sentinel for zero polynomial
(matching GEN4D `ExactUnivariatePoly` convention; use `poly_degree_or_neg_inf` for `-Inf` semantics).
"""
poly_degree(p::UnivariatePolynomial)::Int = isempty(p.coeffs) ? -1 : (length(p.coeffs) - 1)

poly_is_constant(p::UnivariatePolynomial)::Bool = length(p.coeffs) <= 1

"""
    poly_coeff(p::UnivariatePolynomial{D, C}, k::Integer) -> C

Returns the coefficient of `x^k` (0 if `k > deg(p)`). Rejects `k < 0`.
"""
function poly_coeff(p::UnivariatePolynomial{D, C}, k::Integer)::C where {D, C}
    k >= 0 || throw(ArgumentError("Polynomial exponent must be non-negative, got $(k)"))
    idx = Int(k) + 1
    return idx <= length(p.coeffs) ? p.coeffs[idx] : coeff_zero(p.ring.domain)
end

poly_leading_coeff(p::UnivariatePolynomial) =
    isempty(p.coeffs) ? coeff_zero(p.ring.domain) : p.coeffs[end]

leading_coefficient(p::UnivariatePolynomial) = poly_leading_coeff(p)

function leading_term(p::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    poly_iszero(p) && return poly_zero(p.ring)
    d = poly_degree(p)
    cs = C[coeff_zero(p.ring.domain) for _ in 1:(d + 1)]
    cs[end] = p.coeffs[end]
    return UnivariatePolynomial{D, C}(p.ring, cs)
end

poly_is_monic(p::UnivariatePolynomial)::Bool =
    !isempty(p.coeffs) && coeff_equal(p.ring.domain, p.coeffs[end], coeff_one(p.ring.domain))

"""
    poly_make_monic(p::UnivariatePolynomial) -> UnivariatePolynomial

Scale `p` by `lc(p)⁻¹` when `lc(p)` is a unit in `R`. Rejects zero polynomial or non-unit leading coeff.
"""
function poly_make_monic(p::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    poly_iszero(p) && throw(DomainError(p, "Zero polynomial cannot be normalized to monic"))
    d = p.ring.domain
    lc = p.coeffs[end]
    coeff_isunit(d, lc) ||
        throw(DomainError(lc, "Leading coefficient $(coeff_format(d, lc)) is not a unit in $(coeff_domain_name(d))"))
    lc_inv = coeff_inv(d, lc)
    return UnivariatePolynomial{D, C}(p.ring, C[coeff_mul(d, c, lc_inv) for c in p.coeffs])
end

function Base.:(==)(p::UnivariatePolynomial, q::UnivariatePolynomial)::Bool
    p.ring.fingerprint == q.ring.fingerprint || return false
    length(p.coeffs) == length(q.coeffs) || return false
    d = p.ring.domain
    for i in eachindex(p.coeffs)
        coeff_equal(d, p.coeffs[i], q.coeffs[i]) || return false
    end
    return true
end

function Base.hash(p::UnivariatePolynomial, h::UInt)
    return hash((:UnivariatePolynomial, p.ring.fingerprint, length(p.coeffs)), h)
end

# ---------------------------------------------------------------------------
# 5. Exact Ring Arithmetic: +, -, *, ^, scalar multiplication
# ---------------------------------------------------------------------------

function poly_add(p::UnivariatePolynomial{D, C}, q::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    _check_same_poly_ring(p, q)
    d = p.ring.domain
    n = max(length(p.coeffs), length(q.coeffs))
    out = Vector{C}(undef, n)
    for i in 1:n
        a = i <= length(p.coeffs) ? p.coeffs[i] : coeff_zero(d)
        b = i <= length(q.coeffs) ? q.coeffs[i] : coeff_zero(d)
        out[i] = coeff_add(d, a, b)
    end
    return UnivariatePolynomial{D, C}(p.ring, _normalize_uni_coeffs(d, out))
end

function poly_neg(p::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    d = p.ring.domain
    return UnivariatePolynomial{D, C}(p.ring, _normalize_uni_coeffs(d, C[coeff_neg(d, c) for c in p.coeffs]))
end

function poly_sub(p::UnivariatePolynomial{D, C}, q::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    _check_same_poly_ring(p, q)
    d = p.ring.domain
    n = max(length(p.coeffs), length(q.coeffs))
    out = Vector{C}(undef, n)
    for i in 1:n
        a = i <= length(p.coeffs) ? p.coeffs[i] : coeff_zero(d)
        b = i <= length(q.coeffs) ? q.coeffs[i] : coeff_zero(d)
        out[i] = coeff_sub(d, a, b)
    end
    return UnivariatePolynomial{D, C}(p.ring, _normalize_uni_coeffs(d, out))
end

function poly_mul(p::UnivariatePolynomial{D, C}, q::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    _check_same_poly_ring(p, q)
    d = p.ring.domain
    (poly_iszero(p) || poly_iszero(q)) && return poly_zero(p.ring)
    out = C[coeff_zero(d) for _ in 1:(length(p.coeffs) + length(q.coeffs) - 1)]
    for i in eachindex(p.coeffs), j in eachindex(q.coeffs)
        out[i + j - 1] = coeff_add(d, out[i + j - 1], coeff_mul(d, p.coeffs[i], q.coeffs[j]))
    end
    return UnivariatePolynomial{D, C}(p.ring, _normalize_uni_coeffs(d, out))
end

function poly_smul(c, p::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    d = p.ring.domain
    cv = _coerce_poly_coeff(d, c)
    coeff_iszero(d, cv) && return poly_zero(p.ring)
    return UnivariatePolynomial{D, C}(p.ring, _normalize_uni_coeffs(d, C[coeff_mul(d, cv, a) for a in p.coeffs]))
end

function poly_pow(p::UnivariatePolynomial{D, C}, n::Integer)::UnivariatePolynomial{D, C} where {D, C}
    n >= 0 || throw(ArgumentError("Polynomial exponent must be non-negative, got $(n)"))
    n == 0 && return poly_one(p.ring)
    n == 1 && return p
    result = poly_one(p.ring)
    base = p
    k = BigInt(n)
    while k > 0
        if isodd(k)
            result = poly_mul(result, base)
        end
        k >>= 1
        if k > 0
            base = poly_mul(base, base)
        end
    end
    return result
end

Base.:+(p::UnivariatePolynomial, q::UnivariatePolynomial) = poly_add(p, q)
Base.:-(p::UnivariatePolynomial) = poly_neg(p)
Base.:-(p::UnivariatePolynomial, q::UnivariatePolynomial) = poly_sub(p, q)
Base.:*(p::UnivariatePolynomial, q::UnivariatePolynomial) = poly_mul(p, q)
Base.:^(p::UnivariatePolynomial, n::Integer) = poly_pow(p, n)
Base.literal_pow(::typeof(^), p::UnivariatePolynomial, ::Val{n}) where {n} = poly_pow(p, n)

# Cross-domain safety fallbacks: throw ArgumentError instead of MethodError when mixing rings
poly_add(p::UnivariatePolynomial{D1, C1}, q::UnivariatePolynomial{D2, C2}) where {D1, C1, D2, C2} =
    throw(ArgumentError("Cannot mix polynomials from distinct rings '$(p.ring.name)' and '$(q.ring.name)'"))
poly_sub(p::UnivariatePolynomial{D1, C1}, q::UnivariatePolynomial{D2, C2}) where {D1, C1, D2, C2} =
    throw(ArgumentError("Cannot mix polynomials from distinct rings '$(p.ring.name)' and '$(q.ring.name)'"))
poly_mul(p::UnivariatePolynomial{D1, C1}, q::UnivariatePolynomial{D2, C2}) where {D1, C1, D2, C2} =
    throw(ArgumentError("Cannot mix polynomials from distinct rings '$(p.ring.name)' and '$(q.ring.name)'"))

# Exact scalar/integer convenience operators (strictly rejecting floats!)
Base.:+(p::UnivariatePolynomial, c::Union{Integer, Rational}) = poly_add(p, poly_const(p.ring, c))
Base.:+(c::Union{Integer, Rational}, p::UnivariatePolynomial) = poly_add(poly_const(p.ring, c), p)
Base.:-(p::UnivariatePolynomial, c::Union{Integer, Rational}) = poly_sub(p, poly_const(p.ring, c))
Base.:-(c::Union{Integer, Rational}, p::UnivariatePolynomial) = poly_sub(poly_const(p.ring, c), p)
Base.:*(c::Union{Integer, Rational}, p::UnivariatePolynomial) = poly_smul(c, p)
Base.:*(p::UnivariatePolynomial, c::Union{Integer, Rational}) = poly_smul(c, p)

function Base.show(io::IO, p::UnivariatePolynomial)
    if poly_iszero(p)
        print(io, "0")
        return
    end
    d = p.ring.domain
    v = p.ring.var.display_name
    parts = String[]
    for k in (length(p.coeffs) - 1):-1:0
        c = p.coeffs[k + 1]
        coeff_iszero(d, c) && continue
        cs = coeff_format(d, c)
        if k == 0
            push!(parts, cs)
        else
            var_part = k == 1 ? v : "$(v)^$(k)"
            if coeff_equal(d, c, coeff_one(d))
                push!(parts, var_part)
            elseif coeff_equal(d, c, coeff_neg(d, coeff_one(d)))
                push!(parts, "-$(var_part)")
            else
                push!(parts, "$(cs)*$(var_part)")
            end
        end
    end
    print(io, join(parts, " + "))
end

# ---------------------------------------------------------------------------
# 6. Polynomial Evaluation (Horner's Method), Matrix Evaluation & Function Distinction
# ---------------------------------------------------------------------------

"""
    poly_eval(p::UnivariatePolynomial{D, C}, x) -> C

Evaluate `p(x)` in the coefficient domain `D` via Horner's method.
"""
function poly_eval(p::UnivariatePolynomial{D, C}, x)::C where {D, C}
    d = p.ring.domain
    xv = _coerce_poly_coeff(d, x)
    acc = coeff_zero(d)
    for k in length(p.coeffs):-1:1
        acc = coeff_add(d, coeff_mul(d, acc, xv), p.coeffs[k])
    end
    return acc
end

"""
    poly_eval_algebra(p::UnivariatePolynomial, target_add, target_mul, target_zero, target_one, coeff_map, b)

Evaluate `p(b)` in an arbitrary unital `R`-algebra `B` via the evaluation homomorphism
`φ_b : R[x] → B` with `φ_b(x) = b`, using Horner's method:
`φ_b(Σ a_i x^i) = Σ coeff_map(a_i) * b^i`.
Requires `coeff_map : R → B` to map into the center of `B` (or `B` commutative).
"""
function poly_eval_algebra(
        p::UnivariatePolynomial,
        target_add::Function,
        target_mul::Function,
        target_zero,
        target_one,
        coeff_map::Function,
        b)
    poly_iszero(p) && return target_zero
    acc = coeff_map(p.coeffs[end])
    for k in (length(p.coeffs) - 1):-1:1
        acc = target_add(target_mul(acc, b), coeff_map(p.coeffs[k]))
    end
    return acc
end

"""
    eval_matrix_poly(p::UnivariatePolynomial{D, C}, A::AbstractMatrix) -> Matrix{C}

Evaluate `p(A) = Σ a_k A^k` exactly over `D` by delegating to GEN4D `eval_matrix_poly`
via the lossless `ExactUnivariatePoly` bridge (constant term maps to `a_0 * I`).
"""
function eval_matrix_poly(p::UnivariatePolynomial{D, C}, A::AbstractMatrix)::Matrix{C} where {D, C}
    d = p.ring.domain
    n, m = size(A)
    n == m || throw(DimensionMismatch("eval_matrix_poly requires a square matrix, got ($(n)×$(m))"))
    Ae = Matrix{C}([_coerce_poly_coeff(d, A[i, j]) for i in 1:n, j in 1:n])
    return eval_matrix_poly(to_exact_univariate_poly(p), Ae)
end

"""
    poly_function_equal_on_finite_domain(p::UnivariatePolynomial, q::UnivariatePolynomial) -> Bool

Checks whether `p` and `q` induce the same polynomial *function* `a ↦ p(a)` on a finite
coefficient domain `R`. Strictly distinct from formal polynomial equality `p == q`!
(E.g. in `𝔽₂[x]`, `x^2 - x` and `0` are functionally equal on `𝔽₂` but formally unequal.)
"""
function poly_function_equal_on_finite_domain(p::UnivariatePolynomial, q::UnivariatePolynomial)::Bool
    _check_same_poly_ring(p, q)
    d = p.ring.domain
    coeff_is_finite(d) || throw(ArgumentError("Finite function comparison requires a finite coefficient domain; '$(coeff_domain_name(d))' is infinite."))
    elems = coeff_elements(d)
    for a in elems
        coeff_equal(d, poly_eval(p, a), poly_eval(q, a)) || return false
    end
    return true
end

"""
    poly_derivative(p::UnivariatePolynomial{D, C}) -> UnivariatePolynomial{D, C}

Formal derivative `p'(x) = Σ_{k=1}^{d} (k · a_k) x^{k-1}`.
Note: in positive characteristic `p > 0`, `p'(x) == 0` does NOT imply `p` is constant
(e.g. `(x^p)' = p x^{p-1} = 0` in `𝔽_p[x]`).
"""
function poly_derivative(p::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    d = p.ring.domain
    length(p.coeffs) <= 1 && return poly_zero(p.ring)
    out = Vector{C}(undef, length(p.coeffs) - 1)
    for k in 1:(length(p.coeffs) - 1)
        out[k] = coeff_mul(d, coeff_from_int(d, k), p.coeffs[k + 1])
    end
    return UnivariatePolynomial{D, C}(p.ring, _normalize_uni_coeffs(d, out))
end

# ---------------------------------------------------------------------------
# 7. Lossless Bidirectional Bridge with GEN4D ExactUnivariatePoly
# ---------------------------------------------------------------------------

"""
    to_exact_univariate_poly(p::UnivariatePolynomial{D, C}) -> ExactUnivariatePoly{D, C}

Lossless conversion from Phase 3C `UnivariatePolynomial` to GEN4D `ExactUnivariatePoly`.
"""
function to_exact_univariate_poly(p::UnivariatePolynomial{D, C})::ExactUnivariatePoly{D, C} where {D, C}
    return ExactUnivariatePoly{D, C}(p.ring.domain, p.ring.var.display_name, copy(p.coeffs))
end

"""
    from_exact_univariate_poly(R::UnivariatePolynomialRing{D, C}, ep::ExactUnivariatePoly{D, C}) -> UnivariatePolynomial{D, C}

Lossless conversion from GEN4D `ExactUnivariatePoly` into a specific Phase 3C
`UnivariatePolynomialRing` `R` (verifying coefficient domain equality).
"""
function from_exact_univariate_poly(
        R::UnivariatePolynomialRing{D, C},
        ep::ExactUnivariatePoly{D, C})::UnivariatePolynomial{D, C} where {D, C}
    R.domain == ep.domain ||
        throw(ArgumentError("Domain mismatch: ring has '$(coeff_domain_name(R.domain))', ExactUnivariatePoly has '$(coeff_domain_name(ep.domain))'"))
    return UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(R.domain, ep.coeffs))
end

function from_exact_univariate_poly(ep::ExactUnivariatePoly{D, C})::UnivariatePolynomial{D, C} where {D, C}
    R = univariate_polynomial_ring(ep.domain, Symbol(ep.var); var_display=ep.var)
    return from_exact_univariate_poly(R, ep)
end
