# Algebra Phase 3C — Generic CoefficientDomain Extensions & Ring Domain Adapters
#
# Provides minimal generic traits on `CoefficientDomain` so polynomial rings,
# Euclidean algorithms, factorization, and rational function fields operate
# purely against mathematical contracts (field, integral domain, commutativity,
# finite order q vs. characteristic p, exact equality) — NEVER dispatching on
# concrete domain type names to bypass mathematical qualification.

# ---------------------------------------------------------------------------
# 1. Generic CoefficientDomain Mathematical Traits
# ---------------------------------------------------------------------------

"""
    coeff_equal(d::CoefficientDomain, a, b) -> Bool

Exact mathematical equality in `d`. Uses `coeff_iszero(d, coeff_sub(d, a, b))`
by default, with specialized fast paths where appropriate.
"""
coeff_equal(d::CoefficientDomain, a, b)::Bool = coeff_iszero(d, coeff_sub(d, a, b))
coeff_equal(::RationalDomain, a::Rational{BigInt}, b::Rational{BigInt})::Bool = (a == b)
coeff_equal(::IntegerDomain, a::BigInt, b::BigInt)::Bool = (a == b)
coeff_equal(::ScalarPolyDomain, a::ScalarPoly, b::ScalarPoly)::Bool = (a == b)
coeff_equal(d::FiniteFieldPrimeDomain, a::BigInt, b::BigInt)::Bool = (mod(a - b, d.p) == 0)
coeff_equal(d::VerifiedFiniteFieldDomain, a, b)::Bool = (_r_eq(d.bindings, a, b) == :EQUAL)

"""
    coeff_is_commutative(d::CoefficientDomain) -> Bool

Whether multiplication in `d` is verified commutative.
"""
coeff_is_commutative(::RationalDomain)::Bool = true
coeff_is_commutative(::IntegerDomain)::Bool = true
coeff_is_commutative(::ScalarPolyDomain)::Bool = true
coeff_is_commutative(::FiniteFieldPrimeDomain)::Bool = true
coeff_is_commutative(::VerifiedFiniteFieldDomain)::Bool = true
coeff_is_commutative(::CoefficientDomain)::Bool = false

"""
    coeff_is_unital(d::CoefficientDomain) -> Bool

Whether `d` has a verified multiplicative identity 1.
"""
coeff_is_unital(::RationalDomain)::Bool = true
coeff_is_unital(::IntegerDomain)::Bool = true
coeff_is_unital(::ScalarPolyDomain)::Bool = true
coeff_is_unital(::FiniteFieldPrimeDomain)::Bool = true
coeff_is_unital(::VerifiedFiniteFieldDomain)::Bool = true
coeff_is_unital(::CoefficientDomain)::Bool = false

"""
    coeff_is_integral_domain(d::CoefficientDomain) -> Bool

Whether `d` is a verified integral domain (nontrivial commutative unital ring
with no zero divisors).
"""
coeff_is_integral_domain(::RationalDomain)::Bool = true
coeff_is_integral_domain(::IntegerDomain)::Bool = true
coeff_is_integral_domain(::ScalarPolyDomain)::Bool = true
coeff_is_integral_domain(::FiniteFieldPrimeDomain)::Bool = true
coeff_is_integral_domain(::VerifiedFiniteFieldDomain)::Bool = true
coeff_is_integral_domain(d::CoefficientDomain)::Bool = coeff_is_field(d)

"""
    coeff_is_finite(d::CoefficientDomain) -> Bool

Whether `d` has a complete finite element enumeration.
"""
coeff_is_finite(::RationalDomain)::Bool = false
coeff_is_finite(::IntegerDomain)::Bool = false
coeff_is_finite(::ScalarPolyDomain)::Bool = false
coeff_is_finite(::FiniteFieldPrimeDomain)::Bool = true
coeff_is_finite(::VerifiedFiniteFieldDomain)::Bool = true
coeff_is_finite(::CoefficientDomain)::Bool = false

"""
    coeff_order(d::CoefficientDomain) -> Union{Nothing, BigInt}

Returns the exact cardinality `q = |d|` for finite domains, or `nothing` for infinite domains.
Strictly distinct from `coeff_characteristic(d) = p` (e.g. for `𝔽₄`, `p = 2` while `q = 4`).
"""
coeff_order(::CoefficientDomain)::Union{Nothing, BigInt} = nothing
coeff_order(d::FiniteFieldPrimeDomain)::BigInt = d.p
coeff_order(d::VerifiedFiniteFieldDomain)::BigInt = BigInt(length(d.bindings.carrier.elements))

"""
    coeff_elements(d::CoefficientDomain) -> Union{Nothing, Vector}

Returns a complete enumeration of all elements of `d` if `coeff_is_finite(d)` is `true`,
or `nothing` otherwise.
"""
coeff_elements(::CoefficientDomain) = nothing
coeff_elements(d::FiniteFieldPrimeDomain) = BigInt[BigInt(i) for i in 0:(Int(d.p) - 1)]
coeff_elements(d::VerifiedFiniteFieldDomain) = copy(d.bindings.carrier.elements)

"""
    coeff_is_valid(d::CoefficientDomain, x) -> Bool

Checks whether `x` is a valid element of `d` (without silently coercing floats or foreign domains).
"""
coeff_is_valid(::RationalDomain, x)::Bool = (x isa Rational{BigInt})
coeff_is_valid(::IntegerDomain, x)::Bool = (x isa BigInt)
coeff_is_valid(::ScalarPolyDomain, x)::Bool = (x isa ScalarPoly)
coeff_is_valid(d::FiniteFieldPrimeDomain, x)::Bool = (x isa BigInt && 0 <= x < d.p)
coeff_is_valid(d::VerifiedFiniteFieldDomain, x)::Bool = d.bindings.carrier.is_valid_element(x)
coeff_is_valid(d::CoefficientDomain, x)::Bool = (x isa coeff_type(d))

"""
    coeff_zero_decidable(d::CoefficientDomain) -> Bool

Whether zero-testing `coeff_iszero(d, x)` is decidable for elements of `d`.
"""
coeff_zero_decidable(::CoefficientDomain)::Bool = true

# ---------------------------------------------------------------------------
# 2. VerifiedRingDomain <: CoefficientDomain (General Verified Finite Rings)
# ---------------------------------------------------------------------------

"""
    VerifiedRingDomain <: CoefficientDomain

A `CoefficientDomain` backed by any verified finite commutative unital ring
`RingPropertyReport` (including rings with zero divisors such as `ℤ/4ℤ` or `ℤ/6ℤ`).
Preserves exact Phase 3A ring property qualifications (`is_field`, `is_integral_domain`,
`unit_group`) so polynomial algorithms enforce true ring-theoretic preconditions
rather than falsely treating every ring as a field or integral domain.
"""
struct VerifiedRingDomain <: CoefficientDomain
    report::RingPropertyReport
    bindings::RingRoleBindings
    inv_table::Vector{Tuple{Any, Any}}
    characteristic::BigInt
    is_comm::Bool
    is_unital::Bool
    is_domain::Bool
    is_fld::Bool
    name::String

    function VerifiedRingDomain(report::RingPropertyReport; name::Union{Nothing, String}=nothing)
        b = report.bindings
        report.ring_axioms.status == :VERIFIED ||
            throw(ArgumentError("VerifiedRingDomain requires a verified ring; got ring_axioms=$(report.ring_axioms.status)"))
        is_c = (report.is_commutative.status == :VERIFIED)
        is_u = (report.is_unital.status == :VERIFIED)
        is_d = (report.is_integral_domain.status == :VERIFIED)
        is_f = (report.is_field.status == :VERIFIED)

        inv_tbl = Tuple{Any, Any}[]
        if report.unit_group !== nothing && report.unit_group.status == :VERIFIED
            ug = report.unit_group
            for i in eachindex(ug.elements)
                push!(inv_tbl, (ug.elements[i], ug.inverses[i]))
            end
        end

        ch = BigInt(0)
        if is_u && b.one_val !== nothing && b.carrier.elements !== nothing
            if _r_eq(b, b.one_val, b.zero_val) == :EQUAL
                ch = BigInt(1)
            else
                acc = b.one_val
                ch = BigInt(1)
                max_ch = length(b.carrier.elements) + 1
                while _r_eq(b, acc, b.zero_val) != :EQUAL && ch <= max_ch
                    acc = _r_add(b, acc, b.one_val)
                    ch += 1
                end
            end
        end
        dname = name === nothing ? "VerifiedRing($(b.ring_name))" : name
        return new(report, b, inv_tbl, ch, is_c, is_u, is_d, is_f, dname)
    end
end

Base.:(==)(a::VerifiedRingDomain, b::VerifiedRingDomain) =
    a.bindings.fingerprint == b.bindings.fingerprint
Base.hash(a::VerifiedRingDomain, h::UInt) =
    hash((:VerifiedRingDomain, a.bindings.fingerprint), h)

coeff_type(::VerifiedRingDomain) = Any
coeff_characteristic(d::VerifiedRingDomain) = d.characteristic
coeff_is_field(d::VerifiedRingDomain) = d.is_fld
coeff_is_commutative(d::VerifiedRingDomain) = d.is_comm
coeff_is_unital(d::VerifiedRingDomain) = d.is_unital
coeff_is_integral_domain(d::VerifiedRingDomain) = d.is_domain
coeff_is_finite(d::VerifiedRingDomain) = (d.bindings.carrier.elements !== nothing)
coeff_order(d::VerifiedRingDomain) = d.bindings.carrier.elements === nothing ? nothing : BigInt(length(d.bindings.carrier.elements))
coeff_elements(d::VerifiedRingDomain) = d.bindings.carrier.elements === nothing ? nothing : copy(d.bindings.carrier.elements)
coeff_domain_name(d::VerifiedRingDomain) = d.name
coeff_zero(d::VerifiedRingDomain) = d.bindings.zero_val
coeff_one(d::VerifiedRingDomain) = d.is_unital ? d.bindings.one_val : throw(DomainError(d.name, "Ring has no multiplicative identity"))

function coeff_from_int(d::VerifiedRingDomain, n::Integer)
    d.is_unital || throw(DomainError(d.name, "Ring has no multiplicative identity"))
    b = d.bindings
    k = d.characteristic > 0 ? mod(BigInt(n), d.characteristic) : BigInt(n)
    acc = b.zero_val
    step = k >= 0 ? b.one_val : _r_neg(b, b.one_val)
    for _ in 1:Int(abs(k))
        acc = _r_add(b, acc, step)
    end
    return acc
end

function coeff_coerce(d::VerifiedRingDomain, c)
    if d.bindings.carrier.is_valid_element(c)
        return c
    elseif c isa Integer && d.is_unital
        return coeff_from_int(d, c)
    else
        throw(ArgumentError("Cannot coerce $(repr(c)) into $(d.name)"))
    end
end

coeff_add(d::VerifiedRingDomain, a, b) = _r_add(d.bindings, a, b)
coeff_sub(d::VerifiedRingDomain, a, b) = _r_sub(d.bindings, a, b)
coeff_neg(d::VerifiedRingDomain, a) = _r_neg(d.bindings, a)
coeff_mul(d::VerifiedRingDomain, a, b) = _r_mul(d.bindings, a, b)
coeff_iszero(d::VerifiedRingDomain, a)::Bool = (_r_eq(d.bindings, a, d.bindings.zero_val) == :EQUAL)
coeff_equal(d::VerifiedRingDomain, a, b)::Bool = (_r_eq(d.bindings, a, b) == :EQUAL)
coeff_is_valid(d::VerifiedRingDomain, x)::Bool = d.bindings.carrier.is_valid_element(x)

function coeff_isunit(d::VerifiedRingDomain, a)::Bool
    for (u, _) in d.inv_table
        if _r_eq(d.bindings, u, a) == :EQUAL
            return true
        end
    end
    return false
end

function coeff_inv(d::VerifiedRingDomain, a)
    for (u, uinv) in d.inv_table
        if _r_eq(d.bindings, u, a) == :EQUAL
            return uinv
        end
    end
    throw(DomainError(a, "Element $(repr(a)) is not a unit in $(d.name)"))
end

coeff_format(::VerifiedRingDomain, a) = string(a)

"""
    effective_ring_domain(report::RingPropertyReport; name=nothing) -> VerifiedRingDomain

Construct a `VerifiedRingDomain` from any verified ring `RingPropertyReport`
(without requiring field status).
"""
effective_ring_domain(report::RingPropertyReport; name::Union{Nothing, String}=nothing) =
    VerifiedRingDomain(report; name=name)

# ---------------------------------------------------------------------------
# 3. EffectiveFractionFieldDomain <: CoefficientDomain (Phase 3B Bridge)
# ---------------------------------------------------------------------------

"""
    EffectiveFractionFieldDomain <: CoefficientDomain

Adapts any Phase 3B `EffectiveFractionField` to `CoefficientDomain`, allowing
polynomials, GCD, factorization, and GEN4C linear solving over `Frac(R)`.
"""
struct EffectiveFractionFieldDomain <: CoefficientDomain
    field::EffectiveFractionField
    characteristic::BigInt
    name::String

    function EffectiveFractionFieldDomain(F::EffectiveFractionField; name::Union{Nothing, String}=nothing)
        F.evidence.status == :VERIFIED ||
            throw(ArgumentError("EffectiveFractionFieldDomain requires a verified fraction field"))
        ch = F.is_integer_fraction_field ? BigInt(0) : BigInt(0)
        if !F.is_integer_fraction_field && F.base_bindings.carrier.elements !== nothing
            b = F.base_bindings
            acc = b.one_val
            ch = BigInt(1)
            max_ch = length(b.carrier.elements) + 1
            while _r_eq(b, acc, b.zero_val) != :EQUAL && ch <= max_ch
                acc = _r_add(b, acc, b.one_val)
                ch += 1
            end
        end
        dname = name === nothing ? F.name : name
        return new(F, ch, dname)
    end
end

Base.:(==)(a::EffectiveFractionFieldDomain, b::EffectiveFractionFieldDomain) =
    a.field.fingerprint == b.field.fingerprint
Base.hash(a::EffectiveFractionFieldDomain, h::UInt) =
    hash((:EffectiveFractionFieldDomain, a.field.fingerprint), h)

coeff_type(::EffectiveFractionFieldDomain) = ExactFractionElement
coeff_characteristic(d::EffectiveFractionFieldDomain) = d.characteristic
coeff_is_field(::EffectiveFractionFieldDomain) = true
coeff_is_commutative(::EffectiveFractionFieldDomain) = true
coeff_is_unital(::EffectiveFractionFieldDomain) = true
coeff_is_integral_domain(::EffectiveFractionFieldDomain) = true
coeff_is_finite(::EffectiveFractionFieldDomain) = false
coeff_domain_name(d::EffectiveFractionFieldDomain) = d.name
coeff_zero(d::EffectiveFractionFieldDomain) = frac_zero(d.field)
coeff_one(d::EffectiveFractionFieldDomain) = frac_one(d.field)
coeff_from_int(d::EffectiveFractionFieldDomain, n::Integer) =
    d.field.is_integer_fraction_field ? frac_element(d.field, BigInt(n), BigInt(1)) :
    throw(ArgumentError("Integer coercion not defined for general fraction field $(d.name)"))

function coeff_coerce(d::EffectiveFractionFieldDomain, c)
    if c isa ExactFractionElement
        c.field.fingerprint == d.field.fingerprint ||
            throw(ArgumentError("Fraction element belongs to '$(c.field.name)', not '$(d.name)'"))
        return c
    elseif d.field.is_integer_fraction_field && c isa Integer
        return frac_element(d.field, BigInt(c), BigInt(1))
    elseif d.field.is_integer_fraction_field && c isa Rational
        return frac_element(d.field, BigInt(numerator(c)), BigInt(denominator(c)))
    else
        throw(ArgumentError("Cannot coerce $(repr(c)) into $(d.name)"))
    end
end

coeff_add(::EffectiveFractionFieldDomain, a::ExactFractionElement, b::ExactFractionElement) = a + b
coeff_sub(::EffectiveFractionFieldDomain, a::ExactFractionElement, b::ExactFractionElement) = a - b
coeff_neg(::EffectiveFractionFieldDomain, a::ExactFractionElement) = -a
coeff_mul(::EffectiveFractionFieldDomain, a::ExactFractionElement, b::ExactFractionElement) = a * b
coeff_iszero(::EffectiveFractionFieldDomain, a::ExactFractionElement) = frac_iszero(a)
coeff_equal(::EffectiveFractionFieldDomain, a::ExactFractionElement, b::ExactFractionElement) = frac_equal(a, b)
coeff_isunit(::EffectiveFractionFieldDomain, a::ExactFractionElement) = !frac_iszero(a)
coeff_inv(::EffectiveFractionFieldDomain, a::ExactFractionElement) = frac_inv(a)
coeff_is_valid(d::EffectiveFractionFieldDomain, x)::Bool =
    (x isa ExactFractionElement && x.field.fingerprint == d.field.fingerprint)
coeff_format(::EffectiveFractionFieldDomain, a::ExactFractionElement) = string(a)

effective_coefficient_domain(F::EffectiveFractionField; name::Union{Nothing, String}=nothing) =
    EffectiveFractionFieldDomain(F; name=name)
