# JMC-GEN4B-A: Unified Noncommutative Polynomial Representation & Coefficient Domains.
#
# Provides:
# 1. `CoefficientDomain` abstraction:
#    - `RationalDomain` (Q, Rational{BigInt}, field, char 0)
#    - `IntegerDomain` (Z, BigInt, integral domain, char 0, units = {1, -1})
#    - `FiniteFieldPrimeDomain(p)` (F_p, prime p, field, char p)
#    - `ScalarPolyDomain` (Q[α, β, ...], ScalarPoly, integral domain, char 0, units = nonzero constants)
# 2. `NCGenerator`: stable mathematical generator identity bound to
#    (id, algebra_id, theory_id, sort_key) — NEVER display_name.
# 3. `GeneralNCPoly{D, C}`: exact noncommutative polynomials in K⟨X⟩ with
#    strict domain & algebra consistency, deterministic ordering, and
#    generic commutator / anticommutator operations.

# ---------------------------------------------------------------------------
# 1. Coefficient Domains
# ---------------------------------------------------------------------------

abstract type CoefficientDomain end

struct RationalDomain <: CoefficientDomain end
struct IntegerDomain <: CoefficientDomain end
struct ScalarPolyDomain <: CoefficientDomain end

struct FiniteFieldPrimeDomain <: CoefficientDomain
    p::BigInt
    function FiniteFieldPrimeDomain(p::Integer)
        bp = BigInt(p)
        bp >= 2 || throw(ArgumentError("Modulus p must be >= 2, got $(p)"))
        _is_prime_bigint(bp) || throw(ArgumentError("FiniteFieldPrimeDomain requires a prime modulus, got $(p)"))
        return new(bp)
    end
end

function _is_prime_bigint(n::BigInt)::Bool
    n < 2 && return false
    n in (2, 3) && return true
    (iseven(n) || mod(n, 3) == 0) && return false
    i = BigInt(5)
    while i * i <= n
        if mod(n, i) == 0 || mod(n, i + 2) == 0
            return false
        end
        i += 6
    end
    return true
end

Base.:(==)(::RationalDomain, ::RationalDomain) = true
Base.:(==)(::IntegerDomain, ::IntegerDomain) = true
Base.:(==)(::ScalarPolyDomain, ::ScalarPolyDomain) = true
Base.:(==)(a::FiniteFieldPrimeDomain, b::FiniteFieldPrimeDomain) = a.p == b.p

Base.hash(::RationalDomain, h::UInt) = hash(:RationalDomain, h)
Base.hash(::IntegerDomain, h::UInt) = hash(:IntegerDomain, h)
Base.hash(::ScalarPolyDomain, h::UInt) = hash(:ScalarPolyDomain, h)
Base.hash(a::FiniteFieldPrimeDomain, h::UInt) = hash((:FiniteFieldPrimeDomain, a.p), h)

coeff_type(::RationalDomain) = Rational{BigInt}
coeff_type(::IntegerDomain) = BigInt
coeff_type(::ScalarPolyDomain) = ScalarPoly
coeff_type(::FiniteFieldPrimeDomain) = BigInt

coeff_characteristic(::RationalDomain) = BigInt(0)
coeff_characteristic(::IntegerDomain) = BigInt(0)
coeff_characteristic(::ScalarPolyDomain) = BigInt(0)
coeff_characteristic(d::FiniteFieldPrimeDomain) = d.p

coeff_is_field(::RationalDomain) = true
coeff_is_field(::IntegerDomain) = false
coeff_is_field(::ScalarPolyDomain) = false
coeff_is_field(::FiniteFieldPrimeDomain) = true

coeff_domain_name(::RationalDomain) = "Q"
coeff_domain_name(::IntegerDomain) = "Z"
coeff_domain_name(::ScalarPolyDomain) = "Q[params]"
coeff_domain_name(d::FiniteFieldPrimeDomain) = "F_$(d.p)"

# Zero, one, coercion
coeff_zero(::RationalDomain) = Rational{BigInt}(0)
coeff_one(::RationalDomain) = Rational{BigInt}(1)
coeff_from_int(::RationalDomain, n::Integer) = Rational{BigInt}(n)
coeff_coerce(::RationalDomain, c::Union{Integer, Rational}) = Rational{BigInt}(c)

coeff_zero(::IntegerDomain) = BigInt(0)
coeff_one(::IntegerDomain) = BigInt(1)
coeff_from_int(::IntegerDomain, n::Integer) = BigInt(n)
coeff_coerce(::IntegerDomain, c::Integer) = BigInt(c)

coeff_zero(::ScalarPolyDomain) = scalar_zero()
coeff_one(::ScalarPolyDomain) = scalar_const(1)
coeff_from_int(::ScalarPolyDomain, n::Integer) = scalar_const(n)
coeff_coerce(::ScalarPolyDomain, c::ScalarPoly) = c
coeff_coerce(::ScalarPolyDomain, c::Union{Integer, Rational}) = scalar_const(c)

coeff_zero(::FiniteFieldPrimeDomain) = BigInt(0)
coeff_one(d::FiniteFieldPrimeDomain) = mod(BigInt(1), d.p)
coeff_from_int(d::FiniteFieldPrimeDomain, n::Integer) = mod(BigInt(n), d.p)
coeff_coerce(d::FiniteFieldPrimeDomain, c::Integer) = mod(BigInt(c), d.p)

# Arithmetic
coeff_add(::RationalDomain, a::Rational{BigInt}, b::Rational{BigInt}) = a + b
coeff_sub(::RationalDomain, a::Rational{BigInt}, b::Rational{BigInt}) = a - b
coeff_neg(::RationalDomain, a::Rational{BigInt}) = -a
coeff_mul(::RationalDomain, a::Rational{BigInt}, b::Rational{BigInt}) = a * b
coeff_iszero(::RationalDomain, a::Rational{BigInt}) = iszero(a)
coeff_isunit(::RationalDomain, a::Rational{BigInt}) = !iszero(a)
function coeff_inv(::RationalDomain, a::Rational{BigInt})
    iszero(a) && throw(DomainError(a, "Zero is not invertible in Q"))
    return inv(a)
end

coeff_add(::IntegerDomain, a::BigInt, b::BigInt) = a + b
coeff_sub(::IntegerDomain, a::BigInt, b::BigInt) = a - b
coeff_neg(::IntegerDomain, a::BigInt) = -a
coeff_mul(::IntegerDomain, a::BigInt, b::BigInt) = a * b
coeff_iszero(::IntegerDomain, a::BigInt) = iszero(a)
coeff_isunit(::IntegerDomain, a::BigInt) = (a == 1 || a == -1)
function coeff_inv(::IntegerDomain, a::BigInt)
    (a == 1 || a == -1) || throw(DomainError(a, "$(a) is not a unit in Z (only ±1 are invertible)"))
    return a
end

coeff_add(::ScalarPolyDomain, a::ScalarPoly, b::ScalarPoly) = a + b
coeff_sub(::ScalarPolyDomain, a::ScalarPoly, b::ScalarPoly) = a - b
coeff_neg(::ScalarPolyDomain, a::ScalarPoly) = -a
coeff_mul(::ScalarPolyDomain, a::ScalarPoly, b::ScalarPoly) = a * b
coeff_iszero(::ScalarPolyDomain, a::ScalarPoly) = iszero(a)
function coeff_isunit(::ScalarPolyDomain, a::ScalarPoly)::Bool
    return length(a.terms) == 1 && haskey(a.terms, ()) && !iszero(a.terms[()])
end
function coeff_inv(d::ScalarPolyDomain, a::ScalarPoly)
    coeff_isunit(d, a) || throw(DomainError(a, "Non-constant or zero scalar polynomial '$(a)' is not a unit in Q[params]"))
    return scalar_const(inv(a.terms[()]))
end

coeff_add(d::FiniteFieldPrimeDomain, a::BigInt, b::BigInt) = mod(a + b, d.p)
coeff_sub(d::FiniteFieldPrimeDomain, a::BigInt, b::BigInt) = mod(a - b, d.p)
coeff_neg(d::FiniteFieldPrimeDomain, a::BigInt) = mod(-a, d.p)
coeff_mul(d::FiniteFieldPrimeDomain, a::BigInt, b::BigInt) = mod(a * b, d.p)
coeff_iszero(d::FiniteFieldPrimeDomain, a::BigInt) = iszero(mod(a, d.p))
coeff_isunit(d::FiniteFieldPrimeDomain, a::BigInt) = !iszero(mod(a, d.p))
function coeff_inv(d::FiniteFieldPrimeDomain, a::BigInt)
    r = mod(a, d.p)
    iszero(r) && throw(DomainError(a, "Zero is not invertible in F_$(d.p)"))
    return invmod(r, d.p)
end

function coeff_format(d::CoefficientDomain, c)::String
    if d isa RationalDomain
        return denominator(c) == 1 ? string(numerator(c)) : "($(numerator(c))//$(denominator(c)))"
    elseif d isa ScalarPolyDomain
        return length(c.terms) > 1 ? "($(c))" : string(c)
    else
        return string(c)
    end
end

# ---------------------------------------------------------------------------
# 2. Mathematical Generator Identity
# ---------------------------------------------------------------------------

"""
    NCGenerator

Stable mathematical identity for a noncommutative algebra generator.
Equality and hashing depend strictly on `(id, algebra_id, theory_id, sort_key)`,
NEVER on `display_name`.
"""
struct NCGenerator
    id::String
    display_name::String
    algebra_id::String
    theory_id::UInt64
    sort_key::String
    op::Union{Nothing, UniversalOperation}
end

function nc_generator(
        id::String;
        display_name::String = id,
        algebra_id::String = "",
        theory_id::UInt64 = UInt64(0),
        sort_key::String = "",
        op::Union{Nothing, UniversalOperation} = nothing)
    isempty(id) && throw(ArgumentError("Generator id must be non-empty"))
    return NCGenerator(id, display_name, algebra_id, theory_id, sort_key, op)
end

function nc_generator_from_op(
        op::NullaryOperation,
        theory::TheorySnapshot;
        algebra_id::String = "",
        display_name::Union{Nothing, String} = nothing)
    ok = operation_key(op)
    dname = if display_name !== nothing
        display_name
    else
        replace(op.op_map.display_name, r"\s+nullary operation$" => "")
    end
    skey = op.carrier.decl.semantic_key
    return NCGenerator(ok, dname, algebra_id, objectid(theory), skey, op)
end

function Base.:(==)(a::NCGenerator, b::NCGenerator)
    return a.id == b.id &&
           a.algebra_id == b.algebra_id &&
           a.theory_id == b.theory_id &&
           a.sort_key == b.sort_key
end

function Base.hash(g::NCGenerator, h::UInt)
    return hash((:NCGenerator, g.id, g.algebra_id, g.theory_id, g.sort_key), h)
end

Base.show(io::IO, g::NCGenerator) = print(io, g.display_name)

const NCGenWord = Tuple{Vararg{NCGenerator}}

function word_string(w::NCGenWord)::String
    isempty(w) && return "I"
    return join([g.display_name for g in w], "*")
end

# ---------------------------------------------------------------------------
# 3. General Noncommutative Polynomials in K⟨X⟩
# ---------------------------------------------------------------------------

"""
    GeneralNCPoly{D<:CoefficientDomain, C}

Exact noncommutative polynomial in the free associative algebra K⟨X⟩ over
coefficient domain `D`. Each monomial is an ordered word `NCGenWord` of
`NCGenerator`s preserving exact factor order.
"""
struct GeneralNCPoly{D<:CoefficientDomain, C}
    domain::D
    terms::Dict{NCGenWord, C}
end

function _clean_general_nc_poly(d::D, raw::Dict{NCGenWord, C}) where {D<:CoefficientDomain, C}
    out = Dict{NCGenWord, C}()
    for (w, c) in raw
        if !coeff_iszero(d, c)
            out[w] = c
        end
    end
    return GeneralNCPoly{D, C}(d, out)
end

function _check_same_domain(p::GeneralNCPoly, q::GeneralNCPoly)
    p.domain == q.domain || throw(ArgumentError(
        "Cannot combine polynomials over different coefficient domains: $(coeff_domain_name(p.domain)) vs $(coeff_domain_name(q.domain))"))
end

function _check_compatible_word_generators(p::GeneralNCPoly, q::GeneralNCPoly)
    # Ensure generators with different non-empty algebra_id or theory_id are not silently mixed
    aid = ""
    tid = UInt64(0)
    for poly in (p, q)
        for w in keys(poly.terms), g in w
            if !isempty(g.algebra_id)
                if isempty(aid)
                    aid = g.algebra_id
                elseif aid != g.algebra_id
                    throw(ArgumentError("Cannot mix generators from different algebras: '$(aid)' vs '$(g.algebra_id)'"))
                end
            end
            if g.theory_id != UInt64(0)
                if tid == UInt64(0)
                    tid = g.theory_id
                elseif tid != g.theory_id
                    throw(ArgumentError("Cannot mix generators from different theories: $(tid) vs $(g.theory_id)"))
                end
            end
        end
    end
end

gnc_zero(d::D) where {D<:CoefficientDomain} = GeneralNCPoly{D, coeff_type(d)}(d, Dict{NCGenWord, coeff_type(d)}())

function gnc_one(d::D) where {D<:CoefficientDomain}
    C = coeff_type(d)
    return GeneralNCPoly{D, C}(d, Dict{NCGenWord, C}(() => coeff_one(d)))
end

function gnc_const(d::D, c) where {D<:CoefficientDomain}
    cv = coeff_coerce(d, c)
    coeff_iszero(d, cv) && return gnc_zero(d)
    C = coeff_type(d)
    return GeneralNCPoly{D, C}(d, Dict{NCGenWord, C}(() => cv))
end

function gnc_gen(d::D, g::NCGenerator) where {D<:CoefficientDomain}
    C = coeff_type(d)
    return GeneralNCPoly{D, C}(d, Dict{NCGenWord, C}((g,) => coeff_one(d)))
end

function gnc_term(d::D, c, w::NCGenWord) where {D<:CoefficientDomain}
    cv = coeff_coerce(d, c)
    coeff_iszero(d, cv) && return gnc_zero(d)
    C = coeff_type(d)
    return GeneralNCPoly{D, C}(d, Dict{NCGenWord, C}(w => cv))
end

Base.iszero(p::GeneralNCPoly) = isempty(p.terms)

function Base.:(==)(p::GeneralNCPoly, q::GeneralNCPoly)
    return p.domain == q.domain && p.terms == q.terms
end

Base.hash(p::GeneralNCPoly, h::UInt) = hash((:GeneralNCPoly, p.domain, p.terms), h)

function Base.:+(p::GeneralNCPoly{D, C}, q::GeneralNCPoly{D, C}) where {D, C}
    _check_same_domain(p, q)
    _check_compatible_word_generators(p, q)
    out = copy(p.terms)
    for (w, c) in q.terms
        out[w] = haskey(out, w) ? coeff_add(p.domain, out[w], c) : c
    end
    return _clean_general_nc_poly(p.domain, out)
end

function Base.:-(p::GeneralNCPoly{D, C}) where {D, C}
    out = Dict{NCGenWord, C}(w => coeff_neg(p.domain, c) for (w, c) in p.terms)
    return _clean_general_nc_poly(p.domain, out)
end

Base.:-(p::GeneralNCPoly{D, C}, q::GeneralNCPoly{D, C}) where {D, C} = p + (-q)

function gnc_smul(c, p::GeneralNCPoly{D, C}) where {D, C}
    cv = coeff_coerce(p.domain, c)
    coeff_iszero(p.domain, cv) && return gnc_zero(p.domain)
    out = Dict{NCGenWord, C}(w => coeff_mul(p.domain, cv, pc) for (w, pc) in p.terms)
    return _clean_general_nc_poly(p.domain, out)
end

Base.:*(c::Union{Integer, Rational}, p::ScalarPoly) = scalar_const(c) * p
Base.:*(p::ScalarPoly, c::Union{Integer, Rational}) = p * scalar_const(c)

Base.:*(c::Union{Integer, Rational, ScalarPoly}, p::GeneralNCPoly) = gnc_smul(c, p)

function Base.:*(p::GeneralNCPoly{D, C}, q::GeneralNCPoly{D, C}) where {D, C}
    _check_same_domain(p, q)
    _check_compatible_word_generators(p, q)
    (iszero(p) || iszero(q)) && return gnc_zero(p.domain)
    out = Dict{NCGenWord, C}()
    for (w1, c1) in p.terms, (w2, c2) in q.terms
        w = (w1..., w2...)
        prod_c = coeff_mul(p.domain, c1, c2)
        out[w] = haskey(out, w) ? coeff_add(p.domain, out[w], prod_c) : prod_c
    end
    return _clean_general_nc_poly(p.domain, out)
end

function Base.:^(p::GeneralNCPoly{D, C}, n::Integer) where {D, C}
    n < 0 && throw(DomainError(n, "Negative powers are not supported in general noncommutative polynomials"))
    n == 0 && return gnc_one(p.domain)
    n == 1 && return p
    acc = gnc_one(p.domain)
    base = p
    k = n
    while k > 0
        if isodd(k)
            acc = acc * base
        end
        k >>= 1
        if k > 0
            base = base * base
        end
    end
    return acc
end

"""
    nc_commutator(p, q) = p * q - q * p
"""
nc_commutator(p::GeneralNCPoly, q::GeneralNCPoly) = p * q - q * p

"""
    nc_anticommutator(p, q) = p * q + q * p
"""
nc_anticommutator(p::GeneralNCPoly, q::GeneralNCPoly) = p * q + q * p

function Base.show(io::IO, p::GeneralNCPoly)
    if iszero(p)
        print(io, "0")
        return
    end
    ws = sort!(collect(keys(p.terms)); by = w -> (length(w), [g.id for g in w]))
    parts = String[]
    one_c = coeff_one(p.domain)
    neg_one_c = coeff_neg(p.domain, one_c)
    for w in ws
        c = p.terms[w]
        w_str = word_string(w)
        if c == one_c
            push!(parts, w_str)
        elseif c == neg_one_c && one_c != neg_one_c
            push!(parts, "-$(w_str)")
        else
            push!(parts, "$(coeff_format(p.domain, c))*$(w_str)")
        end
    end
    print(io, join(parts, " + "))
end
