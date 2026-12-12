# Algebra Phase 3B — Fraction Fields of Integral Domains, Frac(ℤ), RationalDomain Bridge,
# and Specific Localizations of ℤ (ℤ[1/2] and local ring ℤ_(5)).
#
# Mathematical boundaries:
# - Fraction fields require an integral domain (nontrivial commutative unital ring with
#   no zero divisors, so S = R \ {0} is multiplicatively closed and cancellative).
# - Normalization (e.g. gcd reduction) is an optional representation optimization, NOT
#   an existence condition for a fraction field.
# - Exact arithmetic uses BigInt / Rational{BigInt}; Float64 is never silently introduced.

"""
    FractionFieldEvidence

Structured evidence for an effective fraction field `Frac(R)`.
"""
struct FractionFieldEvidence
    status::Symbol
    source::Symbol
    scope::String
    is_nontrivial_verified::Bool
    is_integral_domain_verified::Bool
    cancellative_cross_multiply_valid::Bool
    uses_gcd_normalization::Bool
    explanation::String
    ring_fingerprint::UInt64
end

"""
    EffectiveFractionField

Effective fraction field `Frac(R)` supporting both:
- finite integral domains (backed by `LocalizedRing` over `S = R \\ {0}`)
- infinite effective integral domains such as `ℤ` (backed by exact `BigInt` fraction pairs
  with optional gcd normalization).
"""
struct EffectiveFractionField
    base_bindings::RingRoleBindings
    localization::Union{Nothing, LocalizedRing}
    is_integer_fraction_field::Bool
    normalize_with_gcd::Bool
    evidence::FractionFieldEvidence
    fingerprint::UInt64
    name::String
end

"""
    ExactFractionElement

An exact element `num / den` of an `EffectiveFractionField`, carrying parent identity.
"""
struct ExactFractionElement
    field::EffectiveFractionField
    num::Any
    den::Any
end

function Base.show(io::IO, x::ExactFractionElement)
    print(io, "($(x.num)/$(x.den))")
end

function _check_same_ff(x::ExactFractionElement, y::ExactFractionElement)
    x.field.fingerprint == y.field.fingerprint ||
        throw(ArgumentError("Cannot mix fraction elements from distinct fraction fields '$(x.field.name)' and '$(y.field.name)'"))
end

"""
    frac_element(F::EffectiveFractionField, a, s) -> ExactFractionElement

Construct `a/s ∈ Frac(R)`. Strictly rejects zero denominator (`s = 0`) and invalid elements.
"""
function frac_element(F::EffectiveFractionField, a, s)::ExactFractionElement
    R = F.base_bindings
    if F.is_integer_fraction_field
        (a isa Integer && s isa Integer) ||
            throw(ArgumentError("Frac(ℤ) requires exact Integer numerator and denominator (Float64 is forbidden)"))
        na = BigInt(a)
        ns = BigInt(s)
        ns == 0 && throw(DomainError(ns, "Denominator cannot be zero in Frac(ℤ)"))
        if F.normalize_with_gcd
            if ns < 0
                na = -na
                ns = -ns
            end
            g = gcd(abs(na), ns)
            na = div(na, g)
            ns = div(ns, g)
        end
        return ExactFractionElement(F, na, ns)
    end

    R.carrier.is_valid_element(a) || throw(ArgumentError("Numerator $(repr(a)) invalid in $(R.ring_name)"))
    R.carrier.is_valid_element(s) || throw(ArgumentError("Denominator $(repr(s)) invalid in $(R.ring_name)"))
    _r_eq(R, s, R.zero_val) == :NOT_EQUAL ||
        throw(DomainError(s, "Denominator $(repr(s)) does not have verified nonzero status in $(R.ring_name)"))
    return ExactFractionElement(F, a, s)
end

frac_zero(F::EffectiveFractionField) = frac_element(F, F.base_bindings.zero_val, F.base_bindings.one_val)
frac_one(F::EffectiveFractionField)  = frac_element(F, F.base_bindings.one_val, F.base_bindings.one_val)

function frac_equal(x::ExactFractionElement, y::ExactFractionElement)::Bool
    _check_same_ff(x, y)
    F = x.field
    if F.is_integer_fraction_field
        return x.num * y.den == y.num * x.den
    end
    R = F.base_bindings
    # Valid because Frac(R) is verified cancellative (integral domain)
    d = _r_eq(R, _r_mul(R, x.num, y.den), _r_mul(R, y.num, x.den))
    d == :UNKNOWN && throw(ErrorException("Equality undecided in $(F.name)"))
    return d == :EQUAL
end

Base.:(==)(x::ExactFractionElement, y::ExactFractionElement)::Bool = frac_equal(x, y)

function frac_iszero(x::ExactFractionElement)::Bool
    F = x.field
    # By cancellation: a/s = 0 ⟺ a = 0
    if F.is_integer_fraction_field
        return x.num == 0
    end
    return _r_eq(F.base_bindings, x.num, F.base_bindings.zero_val) == :EQUAL
end

function Base.:+(x::ExactFractionElement, y::ExactFractionElement)::ExactFractionElement
    _check_same_ff(x, y)
    F = x.field
    if F.is_integer_fraction_field
        return frac_element(F, x.num * y.den + y.num * x.den, x.den * y.den)
    end
    R = F.base_bindings
    return frac_element(F, _r_add(R, _r_mul(R, x.num, y.den), _r_mul(R, y.num, x.den)), _r_mul(R, x.den, y.den))
end

function Base.:-(x::ExactFractionElement)::ExactFractionElement
    F = x.field
    if F.is_integer_fraction_field
        return frac_element(F, -x.num, x.den)
    end
    return frac_element(F, _r_neg(F.base_bindings, x.num), x.den)
end

Base.:-(x::ExactFractionElement, y::ExactFractionElement)::ExactFractionElement = x + (-y)

function Base.:*(x::ExactFractionElement, y::ExactFractionElement)::ExactFractionElement
    _check_same_ff(x, y)
    F = x.field
    if F.is_integer_fraction_field
        return frac_element(F, x.num * y.num, x.den * y.den)
    end
    R = F.base_bindings
    return frac_element(F, _r_mul(R, x.num, y.num), _r_mul(R, x.den, y.den))
end

"""
    frac_inv(x::ExactFractionElement) -> ExactFractionElement

Compute `(a/s)⁻¹ = s/a` after explicitly verifying `a ≠ 0` (nonzero qualification).
"""
function frac_inv(x::ExactFractionElement)::ExactFractionElement
    frac_iszero(x) && throw(DomainError(x, "Cannot invert zero element $(x) in $(x.field.name)"))
    return frac_element(x.field, x.den, x.num)
end

Base.inv(x::ExactFractionElement)::ExactFractionElement = frac_inv(x)
Base.:/(x::ExactFractionElement, y::ExactFractionElement)::ExactFractionElement = x * frac_inv(y)

"""
    integer_ring_bindings() -> RingRoleBindings

Construct effective `RingRoleBindings` for the ring of integers `ℤ` backed by exact `BigInt`.
"""
function integer_ring_bindings()::RingRoleBindings
    t = TheorySnapshot(SemanticSetCore())
    t, Z_car = algebraic_carrier(t, "integers.Z", "ℤ")
    t, add_op = binary_operation(t, Z_car, "integers.add", "+")
    t, mul_op = binary_operation(t, Z_car, "integers.mul", "*")
    t, neg_op = unary_operation(t, Z_car, Z_car, "integers.neg", "-")
    ec = general_carrier_representation(t, Z_car, Integer;
        eq_decider=(x, y) -> (x isa Integer && y isa Integer) ? (BigInt(x) == BigInt(y) ? :EQUAL : :NOT_EQUAL) : :UNKNOWN,
        is_valid=x -> x isa Integer)
    eff_add = callback_operation_realization(t, add_op, [ec, ec], ec, (x, y) -> BigInt(x) + BigInt(y))
    eff_mul = callback_operation_realization(t, mul_op, [ec, ec], ec, (x, y) -> BigInt(x) * BigInt(y))
    eff_neg = callback_operation_realization(t, neg_op, [ec], ec, x -> -BigInt(x))
    return ring_role_bindings(ec, eff_add, eff_mul, BigInt(0);
        neg_op=eff_neg, one_val=BigInt(1), has_one=true, ring_name="ℤ")
end

"""
    construct_integer_fraction_field(; normalize_with_gcd=true) -> EffectiveFractionField

Construct `Frac(ℤ)` over exact `BigInt` pairs. Setting `normalize_with_gcd=false`
uses unreduced fraction pairs with exact cross-multiplication equality, demonstrating
that gcd normalization is an optimization rather than an existence prerequisite.
"""
function construct_integer_fraction_field(; normalize_with_gcd::Bool = true)::EffectiveFractionField
    Z = integer_ring_bindings()
    ev = FractionFieldEvidence(
        :VERIFIED, :computational,
        "exact BigInt integral domain ℤ (infinite; gcd_normalization=$(normalize_with_gcd))",
        true, true, true, normalize_with_gcd,
        "Frac(ℤ) constructed over exact BigInt pairs with S = ℤ\\{0}; 1≠0 and integer cancellation hold.",
        Z.fingerprint)
    fp = hash((:EffectiveFractionField, Z.fingerprint, :FracZ, normalize_with_gcd))
    return EffectiveFractionField(Z, nothing, true, normalize_with_gcd, ev, fp, "Frac(ℤ)")
end

"""
    construct_fraction_field(b::RingRoleBindings; budget=200_000) -> EffectiveFractionField

Construct `Frac(R)` for any complete finite integral domain `b`.
Strictly verifies `b` is a nontrivial commutative unital ring with no zero divisors
(rejecting zero rings and non-domains such as ℤ/6ℤ or ℤ/12ℤ).
"""
function construct_fraction_field(b::RingRoleBindings; budget::Int = 200_000)::EffectiveFractionField
    rep = inspect_ring_properties(b; budget=budget)
    rep.ring_axioms.status == :VERIFIED ||
        throw(ArgumentError("Cannot construct Frac($(b.ring_name)): ring axioms status=$(rep.ring_axioms.status)"))
    rep.is_nontrivial.status == :VERIFIED ||
        throw(ArgumentError("Cannot construct Frac($(b.ring_name)): ring is not verified nontrivial (zero ring rejected)"))
    rep.is_integral_domain.status == :VERIFIED ||
        throw(ArgumentError("Cannot construct Frac($(b.ring_name)): '$(b.ring_name)' is not a verified integral domain (status=$(rep.is_integral_domain.status): $(rep.is_integral_domain.explanation))"))

    S = nonzero_multiplicative_set(b; budget=budget)
    L = localize(b, S; allow_zero_in_S=false, name="Frac($(b.ring_name))", budget=budget)
    ev = FractionFieldEvidence(
        :VERIFIED, :finite_model_verified,
        "complete finite integral domain $(b.ring_name) (n=$(length(b.carrier.elements)))",
        true, true, true, false,
        "Constructed Frac($(b.ring_name)) as S⁻¹R with S = R\\{0}; verified integral domain and cancellative denominators.",
        b.fingerprint)
    fp = hash((:EffectiveFractionField, b.fingerprint, L.fingerprint))
    return EffectiveFractionField(b, L, false, false, ev, fp, "Frac($(b.ring_name))")
end

# ---------------------------------------------------------------------------
# Bridge between Frac(ℤ) and GEN4B RationalDomain & GEN4C Exact Linear Solver
# ---------------------------------------------------------------------------

"""
    to_rational_domain_value(x::ExactFractionElement) -> Rational{BigInt}

Map an element of `Frac(ℤ)` to its exact `Rational{BigInt}` representation for `RationalDomain`.
"""
function to_rational_domain_value(x::ExactFractionElement)::Rational{BigInt}
    x.field.is_integer_fraction_field ||
        throw(ArgumentError("to_rational_domain_value is defined for Frac(ℤ), not '$(x.field.name)'"))
    return Rational{BigInt}(x.num, x.den)
end

"""
    from_rational_domain_value(F::EffectiveFractionField, q::Rational) -> ExactFractionElement

Map an exact `Rational` value back into `Frac(ℤ)`.
"""
function from_rational_domain_value(F::EffectiveFractionField, q::Rational)::ExactFractionElement
    F.is_integer_fraction_field ||
        throw(ArgumentError("from_rational_domain_value is defined for Frac(ℤ), not '$(F.name)'"))
    return frac_element(F, numerator(q), denominator(q))
end

"""
    verify_rational_domain_correspondence(F::EffectiveFractionField, samples::AbstractVector{ExactFractionElement})
        -> RingPropertyEvidence

Verify representation correspondence between `Frac(ℤ)` and GEN4B `RationalDomain` on `samples`:
checks exact preservation of `+`, `*`, `-`, `inv` (for nonzero elements), and equality.
"""
function verify_rational_domain_correspondence(
        F::EffectiveFractionField,
        samples::AbstractVector{ExactFractionElement})::RingPropertyEvidence
    F.is_integer_fraction_field ||
        throw(ArgumentError("RationalDomain correspondence applies to Frac(ℤ)"))
    dom = RationalDomain()
    for x in samples
        qx = to_rational_domain_value(x)
        if from_rational_domain_value(F, qx) != x
            return RingPropertyEvidence(:rational_domain_bridge, :REFUTED, :finite_sample,
                F.name, x, "Roundtrip correspondence failed on $(x).", F.fingerprint)
        end
        if to_rational_domain_value(-x) != coeff_neg(dom, qx)
            return RingPropertyEvidence(:rational_domain_bridge, :REFUTED, :finite_sample,
                F.name, x, "Negation correspondence failed on $(x).", F.fingerprint)
        end
        if !frac_iszero(x)
            if to_rational_domain_value(frac_inv(x)) != coeff_inv(dom, qx)
                return RingPropertyEvidence(:rational_domain_bridge, :REFUTED, :finite_sample,
                    F.name, x, "Inverse correspondence failed on $(x).", F.fingerprint)
            end
        end
        for y in samples
            qy = to_rational_domain_value(y)
            if (x == y) != (qx == qy)
                return RingPropertyEvidence(:rational_domain_bridge, :REFUTED, :finite_sample,
                    F.name, (x, y), "Equality correspondence failed.", F.fingerprint)
            end
            if to_rational_domain_value(x + y) != coeff_add(dom, qx, qy)
                return RingPropertyEvidence(:rational_domain_bridge, :REFUTED, :finite_sample,
                    F.name, (x, y), "Addition correspondence failed.", F.fingerprint)
            end
            if to_rational_domain_value(x * y) != coeff_mul(dom, qx, qy)
                return RingPropertyEvidence(:rational_domain_bridge, :REFUTED, :finite_sample,
                    F.name, (x, y), "Multiplication correspondence failed.", F.fingerprint)
            end
        end
    end
    return RingPropertyEvidence(:rational_domain_bridge, :VERIFIED, :finite_sample,
        "$(length(samples)) exact samples in Frac(ℤ) ↔ RationalDomain",
        (sample_count = length(samples),),
        "Verified exact +, *, -, inv, and equality correspondence between Frac(ℤ) and GEN4B RationalDomain.",
        F.fingerprint)
end

"""
    solve_linear_system_over_fraction_field(F::EffectiveFractionField,
        A::AbstractMatrix{ExactFractionElement}, b_vec::AbstractVector{ExactFractionElement};
        max_steps=200_000)

Solve `A * x = b_vec` over `Frac(ℤ)` by bridging via exact `Rational{BigInt}` correspondence
to GEN4B `RationalDomain` and GEN4C `solve_exact_linear_system`, returning exact `ExactFractionElement`
solutions.
"""
function solve_linear_system_over_fraction_field(
        F::EffectiveFractionField,
        A::AbstractMatrix{ExactFractionElement},
        b_vec::AbstractVector{ExactFractionElement};
        max_steps::Int = 200_000)
    F.is_integer_fraction_field ||
        throw(ArgumentError("Direct RationalDomain bridge requires Frac(ℤ)"))
    dom = RationalDomain()
    m, n = size(A)
    unks = [scalar_unknown("x$(j)", dom) for j in 1:n]
    A_q = Matrix{Rational{BigInt}}(undef, m, n)
    for i in 1:m, j in 1:n
        A[i, j].field.fingerprint == F.fingerprint || throw(ArgumentError("Matrix entry belongs to wrong fraction field"))
        A_q[i, j] = to_rational_domain_value(A[i, j])
    end
    b_q = Vector{Rational{BigInt}}(undef, m)
    for i in 1:m
        b_vec[i].field.fingerprint == F.fingerprint || throw(ArgumentError("RHS entry belongs to wrong fraction field"))
        b_q[i] = to_rational_domain_value(b_vec[i])
    end
    sys = ExactLinearSystem{RationalDomain, Rational{BigInt}}(dom, A_q, b_q, unks, ScalarConstraint[],
        Dict{Symbol, Any}(:source => "phase3b_frac_z_bridge"))
    res = solve_exact_linear_system(sys; max_steps=max_steps, completeness_scope="Frac(ℤ) via RationalDomain")
    sol_elems = res.solution_space === nothing ? nothing :
        ExactFractionElement[from_rational_domain_value(F, v) for v in res.solution_space.particular]
    return (status = res.status, domain = dom, solve_result = res, solution_elements = sol_elems, system = sys)
end

# ---------------------------------------------------------------------------
# Specific Infinite Localizations of ℤ: ℤ[1/p] and Local Ring ℤ_(p)
# ---------------------------------------------------------------------------

function _is_power_of(d::BigInt, base::BigInt)::Bool
    d <= 0 && return false
    base <= 1 && return (d == 1)
    x = d
    while mod(x, base) == 0
        x = div(x, base)
    end
    return x == 1
end

"""
    ZLocalizedAtElement

Effective localization `ℤ[1/p]` with denominator set `S = {pⁿ : n ∈ ℕ}`.
Distinguishes raw representative denominator membership (`den ∈ S`) from rational
representability (`∃a', n, a/b = a'/pⁿ`), and proves non-field status via exact
divisibility rather than finite search.
"""
struct ZLocalizedAtElement
    generator::BigInt
    base_bindings::RingRoleBindings
    mset::MultiplicativeSet
    fingerprint::UInt64
    name::String
end

struct ZLocElement
    ring::ZLocalizedAtElement
    num::BigInt
    den::BigInt
end

Base.show(io::IO, x::ZLocElement) = print(io, "($(x.num)/$(x.den)) ∈ $(x.ring.name)")

function construct_z_localized_at_element(p::Integer)::ZLocalizedAtElement
    bp = BigInt(p)
    bp > 1 || throw(ArgumentError("Generator for ℤ[1/p] must be an integer > 1, got $(p)"))
    Z = integer_ring_bindings()
    mem_fn = x -> (x isa Integer && _is_power_of(BigInt(x), bp)) ? :MEMBER : :NOT_MEMBER
    ev = MultiplicativeSetEvidence(:VERIFIED, :computational,
        "S = {$(bp)ⁿ : n ∈ ℕ} ⊆ ℤ (infinite, zero-free, regular)",
        true, true, false, true, false, false, :generated,
        (generator = bp,),
        "1 = $(bp)⁰ ∈ S and $(bp)ᵐ · $(bp)ⁿ = $(bp)^(m+n) ∈ S; all elements are nonzero integers (regular).",
        Z.fingerprint)
    S = multiplicative_set(Z, mem_fn; name="⟨$(bp)⟩", generators=Any[bp],
        is_complete_enumeration=false, evidence=ev)
    lname = "ℤ[1/$(bp)]"
    fp = hash((:ZLocalizedAtElement, bp, Z.fingerprint))
    return ZLocalizedAtElement(bp, Z, S, fp, lname)
end

"""
    zloc_element(L::ZLocalizedAtElement, a::Integer, s::Integer; allow_equivalent_rational=false)
        -> ZLocElement

Construct `a/s ∈ ℤ[1/p]`:
- By default (`allow_equivalent_rational=false`), strictly requires `s ∈ S = {pⁿ}`.
- With `allow_equivalent_rational=true`, checks whether the reduced rational `a/s` has
  a denominator dividing a power of `p` (e.g., `3/6 = 1/2 ∈ ℤ[1/2]`), distinguishing raw
  denominator membership from mathematical element membership!
"""
function zloc_element(L::ZLocalizedAtElement, a::Integer, s::Integer; allow_equivalent_rational::Bool = false)::ZLocElement
    na = BigInt(a); ns = BigInt(s)
    ns == 0 && throw(DomainError(ns, "Zero denominator forbidden in $(L.name)"))
    if _is_power_of(ns, L.generator)
        return ZLocElement(L, na, ns)
    end
    if allow_equivalent_rational
        if ns < 0; na = -na; ns = -ns; end
        g = gcd(abs(na), ns)
        ra = div(na, g); rs = div(ns, g)
        if _is_power_of(rs, L.generator)
            return ZLocElement(L, ra, rs)
        end
    end
    throw(ArgumentError("Denominator $(s) is not a power of $(L.generator) in $(L.name)" *
        (allow_equivalent_rational ? " (and reduced fraction $(na)/$(ns) has no valid representative in $(L.name))" : "")))
end

function Base.:(==)(x::ZLocElement, y::ZLocElement)::Bool
    x.ring.fingerprint == y.ring.fingerprint ||
        throw(ArgumentError("Cannot compare elements from different rings $(x.ring.name) and $(y.ring.name)"))
    return x.num * y.den == y.num * x.den
end
function Base.:+(x::ZLocElement, y::ZLocElement)::ZLocElement
    x.ring.fingerprint == y.ring.fingerprint || throw(ArgumentError("Ring mismatch"))
    return ZLocElement(x.ring, x.num * y.den + y.num * x.den, x.den * y.den)
end
function Base.:-(x::ZLocElement)::ZLocElement
    return ZLocElement(x.ring, -x.num, x.den)
end
Base.:-(x::ZLocElement, y::ZLocElement)::ZLocElement = x + (-y)
function Base.:*(x::ZLocElement, y::ZLocElement)::ZLocElement
    x.ring.fingerprint == y.ring.fingerprint || throw(ArgumentError("Ring mismatch"))
    return ZLocElement(x.ring, x.num * y.num, x.den * y.den)
end

"""
    check_zloc_unit(x::ZLocElement) -> RingPropertyEvidence

Exact divisibility criterion for invertibility in `ℤ[1/p]`:
An element `a/pⁿ` (in reduced form `r/pᵏ`) is a unit in `ℤ[1/p]` iff `|r|` is a power of `p`
(equivalently, no prime `q ∤ p` divides `r`). Proves non-invertibility (e.g., `3` in `ℤ[1/2]`)
by exact arithmetic divisibility, NEVER by finite search!
"""
function check_zloc_unit(x::ZLocElement)::RingPropertyEvidence
    L = x.ring
    x.num == 0 && return RingPropertyEvidence(:unit, :REFUTED, :computational, L.name, x,
        "0 is never a unit in $(L.name).", L.fingerprint)
    g = gcd(abs(x.num), x.den)
    r = div(abs(x.num), g)
    # Remove all factors sharing primes with L.generator
    rem = r
    while true
        d = gcd(rem, L.generator)
        d == 1 && break
        rem = div(rem, d)
    end
    if rem == 1
        # Invertible: inverse is den / num (adjusted for sign and powers of generator)
        return RingPropertyEvidence(:unit, :VERIFIED, :computational, L.name, x,
            "Reduced numerator $(x.num ÷ g) has only prime factors dividing $(L.generator), so $(x) is a unit in $(L.name).",
            L.fingerprint)
    else
        return RingPropertyEvidence(:unit, :REFUTED, :computational, L.name, (element = x, non_invertible_factor = rem),
            "Exact divisibility proof: $(rem) > 1 divides reduced numerator and gcd($(rem), $(L.generator)) = 1, so $(x) has no inverse in $(L.name).",
            L.fingerprint)
    end
end

"""
    ZLocalizedAtPrime

The local ring `ℤ_(p) = {a/b ∈ ℚ : p ∤ b}` for a prime integer `p`, with unique maximal
ideal `pℤ_(p) = {a/b ∈ ℤ_(p) : p ∣ a}` and residue field `ℤ_(p)/pℤ_(p) ≅ 𝔽_p`.
"""
struct ZLocalizedAtPrime
    prime::BigInt
    base_bindings::RingRoleBindings
    mset::MultiplicativeSet
    fingerprint::UInt64
    name::String
end

struct ZLocalRingElement
    ring::ZLocalizedAtPrime
    num::BigInt
    den::BigInt
end

Base.show(io::IO, x::ZLocalRingElement) = print(io, "($(x.num)/$(x.den)) ∈ $(x.ring.name)")

function _is_small_prime(p::BigInt)::Bool
    p < 2 && return false
    p == 2 && return true
    iseven(p) && return false
    d = BigInt(3)
    while d * d <= p
        mod(p, d) == 0 && return false
        d += 2
    end
    return true
end

function construct_z_localized_at_prime(p::Integer)::ZLocalizedAtPrime
    bp = BigInt(p)
    _is_small_prime(bp) || throw(ArgumentError("ℤ_(p) requires a prime integer p, got $(p)"))
    Z = integer_ring_bindings()
    mem_fn = x -> (x isa Integer && mod(BigInt(x), bp) != 0) ? :MEMBER : :NOT_MEMBER
    ev = MultiplicativeSetEvidence(:VERIFIED, :computational,
        "S = ℤ \\ $(bp)ℤ (prime ideal complement, infinite, zero-free, regular)",
        true, true, false, true, false, false, :prime_complement,
        (prime = bp,),
        "Since $(bp) is prime, 1 ∉ $(bp)ℤ and (p ∤ s ∧ p ∤ t) ⇒ p ∤ st.",
        Z.fingerprint)
    S = multiplicative_set(Z, mem_fn; name="ℤ\\$(bp)ℤ", is_complete_enumeration=false, evidence=ev)
    lname = "ℤ_($(bp))"
    fp = hash((:ZLocalizedAtPrime, bp, Z.fingerprint))
    return ZLocalizedAtPrime(bp, Z, S, fp, lname)
end

function zlocal_element(L::ZLocalizedAtPrime, a::Integer, b::Integer)::ZLocalRingElement
    na = BigInt(a); nb = BigInt(b)
    nb == 0 && throw(DomainError(nb, "Zero denominator forbidden in $(L.name)"))
    mod(nb, L.prime) == 0 && throw(ArgumentError("Denominator $(b) is divisible by $(L.prime); not in S = ℤ\\$(L.prime)ℤ"))
    if nb < 0; na = -na; nb = -nb; end
    g = gcd(abs(na), nb)
    return ZLocalRingElement(L, div(na, g), div(nb, g))
end

Base.:(==)(x::ZLocalRingElement, y::ZLocalRingElement)::Bool =
    (x.ring.fingerprint == y.ring.fingerprint || throw(ArgumentError("Ring mismatch"))) && (x.num * y.den == y.num * x.den)
Base.:+(x::ZLocalRingElement, y::ZLocalRingElement)::ZLocalRingElement =
    (x.ring.fingerprint == y.ring.fingerprint || throw(ArgumentError("Ring mismatch")); zlocal_element(x.ring, x.num * y.den + y.num * x.den, x.den * y.den))
Base.:-(x::ZLocalRingElement)::ZLocalRingElement = zlocal_element(x.ring, -x.num, x.den)
Base.:-(x::ZLocalRingElement, y::ZLocalRingElement)::ZLocalRingElement = x + (-y)
Base.:*(x::ZLocalRingElement, y::ZLocalRingElement)::ZLocalRingElement =
    (x.ring.fingerprint == y.ring.fingerprint || throw(ArgumentError("Ring mismatch")); zlocal_element(x.ring, x.num * y.num, x.den * y.den))

is_in_local_maximal_ideal(x::ZLocalRingElement)::Bool = (mod(x.num, x.ring.prime) == 0)
is_unit_in_zlocal(x::ZLocalRingElement)::Bool = !is_in_local_maximal_ideal(x)

function zlocal_inv(x::ZLocalRingElement)::ZLocalRingElement
    is_unit_in_zlocal(x) ||
        throw(DomainError(x, "$(x) lies in the unique maximal ideal $(x.ring.prime)$(x.ring.name) and is not a unit"))
    return zlocal_element(x.ring, x.den, x.num)
end

"""
    zlocal_residue_map(x::ZLocalRingElement) -> BigInt

Canonical residue homomorphism `ℤ_(p) → ℤ_(p)/pℤ_(p) ≅ 𝔽_p`: maps `a/b ↦ a · b⁻¹ mod p`.
"""
function zlocal_residue_map(x::ZLocalRingElement)::BigInt
    p = x.ring.prime
    b_inv = invmod(mod(x.den, p), p)
    return mod(x.num * b_inv, p)
end
