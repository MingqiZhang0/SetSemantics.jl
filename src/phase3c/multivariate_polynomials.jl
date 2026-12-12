# Algebra Phase 3C — Commutative Multivariate Polynomial Rings R[x₁, ..., x_n]
#
# Mathematical contracts:
# - Monomials are exponent vectors α = (α₁, ..., α_n) ∈ ℕⁿ (strictly non-negative).
# - Variable identities use `PolynomialVariable` bound to the parent ring fingerprint.
# - Supports LexOrder and GrLexOrder monomial orderings, arithmetic, total & partial
#   degrees, formal partial derivatives, evaluation, and variable substitution.
# - Refuses evaluating a commutative multivariate polynomial into non-commuting
#   target elements (`a_i * a_j != a_j * a_i`) as an algebra homomorphism!
# - Lossless bidirectional bridge with GEN4A `ScalarPoly` when `D == RationalDomain`.
# - Explicitly records that `K[x₁, ..., x_n]` (n >= 2) is NOT a PID and NOT a Euclidean domain.

# ---------------------------------------------------------------------------
# 1. Monomial Orders for Commutative Exponent Vectors
# ---------------------------------------------------------------------------

abstract type PolyMonomialOrder end
struct PolyLexOrder <: PolyMonomialOrder end
struct PolyGrLexOrder <: PolyMonomialOrder end

function compare_exponents(::PolyLexOrder, a::Vector{Int}, b::Vector{Int})::Int
    for i in eachindex(a)
        a[i] != b[i] && return a[i] > b[i] ? 1 : -1
    end
    return 0
end

function compare_exponents(::PolyGrLexOrder, a::Vector{Int}, b::Vector{Int})::Int
    sa, sb = sum(a), sum(b)
    sa != sb && return sa > sb ? 1 : -1
    return compare_exponents(PolyLexOrder(), a, b)
end

# ---------------------------------------------------------------------------
# 2. Multivariate Polynomial Ring R[x₁, ..., x_n]
# ---------------------------------------------------------------------------

struct MultivariatePolynomialRing{D<:CoefficientDomain, C}
    domain::D
    vars::Vector{PolynomialVariable}
    var_index::Dict{Symbol, Int}
    fingerprint::UInt64
    name::String
    is_integral_domain::Bool
    is_pid::Bool          # false for n >= 2
    is_euclidean::Bool    # false for n >= 2
    formal_carrier_status::Symbol
end

Base.:(==)(a::MultivariatePolynomialRing, b::MultivariatePolynomialRing)::Bool =
    a.fingerprint == b.fingerprint
Base.hash(r::MultivariatePolynomialRing, h::UInt) =
    hash((:MultivariatePolynomialRing, r.fingerprint), h)
Base.show(io::IO, r::MultivariatePolynomialRing) = print(io, r.name)

function multivariate_polynomial_ring(
        domain::D,
        var_syms::AbstractVector{Symbol};
        name::Union{Nothing, String} = nothing) where {D<:CoefficientDomain}
    coeff_is_commutative(domain) ||
        throw(ArgumentError("Commutative multivariate polynomial ring requires a commutative coefficient ring."))
    coeff_is_unital(domain) ||
        throw(ArgumentError("Multivariate polynomial ring requires a unital coefficient ring."))
    isempty(var_syms) && throw(ArgumentError("At least one variable is required."))
    length(unique(var_syms)) == length(var_syms) ||
        throw(ArgumentError("Duplicate variable names in $(var_syms)."))

    C = coeff_type(domain)
    _POLY_RING_COUNTER[] += UInt64(1)
    fp = hash((:MultivariatePolynomialRing, domain, Tuple(var_syms), _POLY_RING_COUNTER[]))
    pvars = [PolynomialVariable(s, string(s), fp, :indeterminate) for s in var_syms]
    vidx = Dict{Symbol, Int}(s => i for (i, s) in enumerate(var_syms))
    rname = name === nothing ? "$(coeff_domain_name(domain))[$(join(string.(var_syms), ", "))]" : name
    is_dom = coeff_is_integral_domain(domain)
    is_pid = (length(var_syms) == 1 && coeff_is_field(domain))
    return MultivariatePolynomialRing{D, C}(
        domain, pvars, vidx, fp, rname, is_dom, is_pid, is_pid,
        :effective_infinite_representation)
end

# ---------------------------------------------------------------------------
# 3. Multivariate Polynomial Element
# ---------------------------------------------------------------------------

struct MultivariatePolynomial{D<:CoefficientDomain, C}
    ring::MultivariatePolynomialRing{D, C}
    terms::Dict{Vector{Int}, C}
end

function _clean_mv_terms(d::D, raw::Dict{Vector{Int}, C}) where {D<:CoefficientDomain, C}
    out = Dict{Vector{Int}, C}()
    for (expv, c) in raw
        if !coeff_zero_decidable(d) || !coeff_iszero(d, c)
            out[expv] = c
        end
    end
    return out
end

function _check_same_mv_ring(p::MultivariatePolynomial, q::MultivariatePolynomial)
    p.ring.fingerprint == q.ring.fingerprint ||
        throw(ArgumentError("Cannot mix multivariate polynomials from distinct rings '$(p.ring.name)' and '$(q.ring.name)'."))
end

mv_zero(R::MultivariatePolynomialRing{D, C}) where {D, C} =
    MultivariatePolynomial{D, C}(R, Dict{Vector{Int}, C}())

function mv_const(R::MultivariatePolynomialRing{D, C}, c)::MultivariatePolynomial{D, C} where {D, C}
    cv = _coerce_poly_coeff(R.domain, c)
    coeff_iszero(R.domain, cv) && return mv_zero(R)
    return MultivariatePolynomial{D, C}(R, Dict{Vector{Int}, C}(zeros(Int, length(R.vars)) => cv))
end

mv_one(R::MultivariatePolynomialRing{D, C}) where {D, C} = mv_const(R, coeff_one(R.domain))

function generator(R::MultivariatePolynomialRing{D, C}, sym::Symbol)::MultivariatePolynomial{D, C} where {D, C}
    haskey(R.var_index, sym) ||
        throw(ArgumentError("Variable :$(sym) is not a generator of $(R.name)"))
    expv = zeros(Int, length(R.vars))
    expv[R.var_index[sym]] = 1
    return MultivariatePolynomial{D, C}(R, Dict{Vector{Int}, C}(expv => coeff_one(R.domain)))
end

function mv_monomial(R::MultivariatePolynomialRing{D, C}, exps::AbstractVector{<:Integer}, coeff=coeff_one(R.domain)) where {D, C}
    length(exps) == length(R.vars) ||
        throw(DimensionMismatch("Expected $(length(R.vars)) exponents, got $(length(exps))."))
    for e in exps
        e >= 0 || throw(ArgumentError("Negative exponent $(e) prohibited in $(R.name)."))
    end
    cv = _coerce_poly_coeff(R.domain, coeff)
    coeff_iszero(R.domain, cv) && return mv_zero(R)
    return MultivariatePolynomial{D, C}(R, Dict{Vector{Int}, C}(Int[Int(e) for e in exps] => cv))
end

Base.iszero(p::MultivariatePolynomial)::Bool = isempty(p.terms)
poly_iszero(p::MultivariatePolynomial)::Bool = isempty(p.terms)

function Base.:(==)(p::MultivariatePolynomial, q::MultivariatePolynomial)::Bool
    p.ring.fingerprint == q.ring.fingerprint || return false
    length(p.terms) == length(q.terms) || return false
    d = p.ring.domain
    for (m, c) in p.terms
        haskey(q.terms, m) || return false
        coeff_equal(d, c, q.terms[m]) || return false
    end
    return true
end

Base.hash(p::MultivariatePolynomial, h::UInt) =
    hash((:MultivariatePolynomial, p.ring.fingerprint, length(p.terms)), h)

# ---------------------------------------------------------------------------
# 4. Arithmetic, Degrees, Leading Term & Partial Derivatives
# ---------------------------------------------------------------------------

function Base.:+(p::MultivariatePolynomial{D, C}, q::MultivariatePolynomial{D, C}) where {D, C}
    _check_same_mv_ring(p, q)
    d = p.ring.domain
    out = copy(p.terms)
    for (m, c) in q.terms
        out[m] = haskey(out, m) ? coeff_add(d, out[m], c) : c
    end
    return MultivariatePolynomial{D, C}(p.ring, _clean_mv_terms(d, out))
end

function Base.:-(p::MultivariatePolynomial{D, C}) where {D, C}
    d = p.ring.domain
    return MultivariatePolynomial{D, C}(p.ring, _clean_mv_terms(d, Dict{Vector{Int}, C}(m => coeff_neg(d, c) for (m, c) in p.terms)))
end

Base.:-(p::MultivariatePolynomial, q::MultivariatePolynomial) = p + (-q)

function Base.:*(p::MultivariatePolynomial{D, C}, q::MultivariatePolynomial{D, C}) where {D, C}
    _check_same_mv_ring(p, q)
    d = p.ring.domain
    (iszero(p) || iszero(q)) && return mv_zero(p.ring)
    out = Dict{Vector{Int}, C}()
    for (m1, c1) in p.terms, (m2, c2) in q.terms
        m = m1 .+ m2
        prod_c = coeff_mul(d, c1, c2)
        out[m] = haskey(out, m) ? coeff_add(d, out[m], prod_c) : prod_c
    end
    return MultivariatePolynomial{D, C}(p.ring, _clean_mv_terms(d, out))
end

function Base.:^(p::MultivariatePolynomial{D, C}, n::Integer) where {D, C}
    n >= 0 || throw(ArgumentError("Polynomial exponent must be non-negative, got $(n)"))
    n == 0 && return mv_one(p.ring)
    res = mv_one(p.ring)
    base = p
    k = BigInt(n)
    while k > 0
        if isodd(k)
            res = res * base
        end
        k >>= 1
        if k > 0
            base = base * base
        end
    end
    return res
end

Base.:+(p::MultivariatePolynomial, c::Union{Integer, Rational}) = p + mv_const(p.ring, c)
Base.:+(c::Union{Integer, Rational}, p::MultivariatePolynomial) = mv_const(p.ring, c) + p
Base.:-(p::MultivariatePolynomial, c::Union{Integer, Rational}) = p - mv_const(p.ring, c)
Base.:-(c::Union{Integer, Rational}, p::MultivariatePolynomial) = mv_const(p.ring, c) - p
Base.:*(c::Union{Integer, Rational}, p::MultivariatePolynomial) = mv_const(p.ring, c) * p
Base.:*(p::MultivariatePolynomial, c::Union{Integer, Rational}) = p * mv_const(p.ring, c)

total_degree(p::MultivariatePolynomial)::Int =
    isempty(p.terms) ? -1 : maximum(sum(m) for m in keys(p.terms))

function partial_degree(p::MultivariatePolynomial, var::Symbol)::Int
    idx = p.ring.var_index[var]
    isempty(p.terms) && return -1
    return maximum(m[idx] for m in keys(p.terms))
end

function leading_monomial(p::MultivariatePolynomial, ord::PolyMonomialOrder = PolyGrLexOrder())
    isempty(p.terms) && return nothing
    best = nothing
    for m in keys(p.terms)
        if best === nothing || compare_exponents(ord, m, best) > 0
            best = m
        end
    end
    return best
end

function leading_coefficient(p::MultivariatePolynomial, ord::PolyMonomialOrder = PolyGrLexOrder())
    lm = leading_monomial(p, ord)
    return lm === nothing ? coeff_zero(p.ring.domain) : p.terms[lm]
end

"""
    partial_derivative(p::MultivariatePolynomial, var::Symbol) -> MultivariatePolynomial

Formal partial derivative `∂p / ∂var`.
"""
function partial_derivative(p::MultivariatePolynomial{D, C}, var::Symbol)::MultivariatePolynomial{D, C} where {D, C}
    haskey(p.ring.var_index, var) ||
        throw(ArgumentError("Variable :$(var) not in $(p.ring.name)"))
    idx = p.ring.var_index[var]
    d = p.ring.domain
    out = Dict{Vector{Int}, C}()
    for (m, c) in p.terms
        e = m[idx]
        e == 0 && continue
        m2 = copy(m)
        m2[idx] = e - 1
        out[m2] = coeff_mul(d, coeff_from_int(d, e), c)
    end
    return MultivariatePolynomial{D, C}(p.ring, _clean_mv_terms(d, out))
end

"""
    mv_eval(p::MultivariatePolynomial, values::Dict{Symbol, Any})

Evaluate `p` at exact coefficient values for all variables (or partial evaluation
returning a `MultivariatePolynomial` if only a subset of variables is provided).
"""
function mv_eval(p::MultivariatePolynomial{D, C}, values::AbstractDict{Symbol}) where {D, C}
    R = p.ring
    d = R.domain
    # Check if all variables are assigned
    all_assigned = all(haskey(values, v.id) for v in R.vars)
    if all_assigned
        vals = C[_coerce_poly_coeff(d, values[v.id]) for v in R.vars]
        acc = coeff_zero(d)
        for (m, c) in p.terms
            term_val = c
            for i in eachindex(m)
                e = m[i]
                e == 0 && continue
                term_val = coeff_mul(d, term_val, _coeff_pow(d, vals[i], BigInt(e)))
            end
            acc = coeff_add(d, acc, term_val)
        end
        return acc
    else
        # Partial evaluation returning a MultivariatePolynomial in R
        out = Dict{Vector{Int}, C}()
        for (m, c) in p.terms
            term_c = c
            m_new = copy(m)
            for (i, v) in enumerate(R.vars)
                if haskey(values, v.id) && m[i] > 0
                    val = _coerce_poly_coeff(d, values[v.id])
                    term_c = coeff_mul(d, term_c, _coeff_pow(d, val, BigInt(m[i])))
                    m_new[i] = 0
                end
            end
            out[m_new] = haskey(out, m_new) ? coeff_add(d, out[m_new], term_c) : term_c
        end
        return MultivariatePolynomial{D, C}(R, _clean_mv_terms(d, out))
    end
end

"""
    mv_eval_algebra(p::MultivariatePolynomial, target_add, target_mul, target_eq, target_zero, target_one, coeff_map, target_vals)

Evaluates a commutative multivariate polynomial `p ∈ R[x₁,...,x_n]` into a target `R`-algebra `B`
ONLY after explicitly verifying pairwise commutativity `b_i * b_j == b_j * b_i` of the
substituted elements! Strictly refuses non-commuting targets (e.g. non-commuting matrices A, B)
since `x*y = y*x` does not hold in `B`.
"""
function mv_eval_algebra(
        p::MultivariatePolynomial,
        target_add::Function,
        target_mul::Function,
        target_eq::Function,
        target_zero,
        target_one,
        coeff_map::Function,
        target_vals::AbstractVector)
    n = length(p.ring.vars)
    length(target_vals) == n ||
        throw(DimensionMismatch("Expected $(n) target values for $(p.ring.name), got $(length(target_vals))."))
    # Check pairwise commutativity of target elements!
    for i in 1:n, j in (i+1):n
        ab = target_mul(target_vals[i], target_vals[j])
        ba = target_mul(target_vals[j], target_vals[i])
        target_eq(ab, ba) ||
            throw(ArgumentError("Cannot evaluate commutative multivariate polynomial in $(p.ring.name) at non-commuting elements (indices $(i), $(j) do not commute); use free noncommutative algebra K⟨X⟩ instead."))
    end
    acc = target_zero
    for (m, c) in p.terms
        t = coeff_map(c)
        for i in 1:n
            for _ in 1:m[i]
                t = target_mul(t, target_vals[i])
            end
        end
        acc = target_add(acc, t)
    end
    return acc
end

function Base.show(io::IO, p::MultivariatePolynomial)
    if isempty(p.terms)
        print(io, "0")
        return
    end
    d = p.ring.domain
    ms = sort!(collect(keys(p.terms)); lt = (a, b) -> compare_exponents(PolyGrLexOrder(), a, b) > 0)
    parts = String[]
    for m in ms
        c = p.terms[m]
        cs = coeff_format(d, c)
        vparts = String[]
        for (i, e) in enumerate(m)
            e == 0 && continue
            vn = p.ring.vars[i].display_name
            push!(vparts, e == 1 ? vn : "$(vn)^$(e)")
        end
        if isempty(vparts)
            push!(parts, cs)
        else
            mstr = join(vparts, "*")
            if coeff_equal(d, c, coeff_one(d))
                push!(parts, mstr)
            elseif coeff_equal(d, c, coeff_neg(d, coeff_one(d)))
                push!(parts, "-$(mstr)")
            else
                push!(parts, "$(cs)*$(mstr)")
            end
        end
    end
    print(io, join(parts, " + "))
end

# ---------------------------------------------------------------------------
# 5. Lossless Bidirectional Bridge with GEN4A ScalarPoly (when D == RationalDomain)
# ---------------------------------------------------------------------------

function to_scalar_poly(p::MultivariatePolynomial{RationalDomain, Rational{BigInt}})::ScalarPoly
    out = Dict{ScalarMonomial, Rational{BigInt}}()
    for (m, c) in p.terms
        pairs = Pair{String, Int}[p.ring.vars[i].display_name => m[i] for i in eachindex(m) if m[i] > 0]
        sm = _norm_scalar_monomial(pairs)
        out[sm] = get(out, sm, Rational{BigInt}(0)) + c
    end
    return _clean_scalar_poly(out)
end

function from_scalar_poly(R::MultivariatePolynomialRing{RationalDomain, Rational{BigInt}}, sp::ScalarPoly)
    out = Dict{Vector{Int}, Rational{BigInt}}()
    n = length(R.vars)
    for (sm, c) in sp.terms
        expv = zeros(Int, n)
        for (vname, e) in sm
            vsym = Symbol(vname)
            haskey(R.var_index, vsym) ||
                throw(ArgumentError("ScalarPoly variable '$(vname)' not present in $(R.name)"))
            expv[R.var_index[vsym]] = e
        end
        out[expv] = get(out, expv, Rational{BigInt}(0)) + c
    end
    return MultivariatePolynomial{RationalDomain, Rational{BigInt}}(R, _clean_mv_terms(RationalDomain(), out))
end
