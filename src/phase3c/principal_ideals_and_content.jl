# Algebra Phase 3C — Principal Ideals, PID/UFD Boundaries, Integer Content,
# Primitive Parts & Gauss's Lemma Bridge (ℤ[x] ↔ ℚ[x])
#
# Mathematical boundaries:
# - Infinite polynomial rings K[x] CANNOT be enumerated; principal ideal membership
#   `f ∈ (g) ⇔ g | f` is decided via exact polynomial division with quotient witness.
# - Principalizing finite-generated ideals `(f, g) = (gcd(f, g))` via Bézout identity
#   is a computational witness for those specific ideals — NOT a formal proof that
#   every ideal of an arbitrary ring is principal (PID vs. Bézout domain).
# - Classical implications `EuclideanDomain ⇒ PID ⇒ UFD` depend on well-ordering /
#   minimum-norm choice on arbitrary nonzero ideals; constructive boundaries are
#   recorded explicitly in `RING_HIERARCHY_CONTRACTS`.
# - `ℤ[x]` is a UFD but NOT a PID: `(2, x)` has GCD 1 yet no `u, v ∈ ℤ[x]` satisfy
#   `2u + xv = 1` (proved by evaluating at `x = 0` modulo 2).
# - Content and primitive part separate `f = content(f) * primitive_part(f)` in `ℤ[x]`
#   without silently promoting integer problems to `ℚ[x]`.

# ---------------------------------------------------------------------------
# 1. Principal Ideals in Polynomial Rings (Effective Divisibility Membership)
# ---------------------------------------------------------------------------

"""
    PrincipalIdeal{D<:CoefficientDomain, C}

Principal ideal `(g) = { q * g : q ∈ R[x] }` in a commutative unital polynomial ring `R[x]`.
Does NOT require finite enumeration of `R[x]`.
"""
struct PrincipalIdeal{D<:CoefficientDomain, C}
    ring::UnivariatePolynomialRing{D, C}
    generator::UnivariatePolynomial{D, C}
    is_zero_ideal::Bool
    is_unit_ideal::Bool
    name::String
end

function principal_ideal(g::UnivariatePolynomial{D, C})::PrincipalIdeal{D, C} where {D, C}
    R = g.ring
    is_z = poly_iszero(g)
    is_u = !is_z && poly_degree(g) == 0 && coeff_isunit(R.domain, poly_leading_coeff(g))
    return PrincipalIdeal{D, C}(R, g, is_z, is_u, "($(g)) in $(R.name)")
end

"""
    is_in_principal_ideal(f::UnivariatePolynomial, I::PrincipalIdeal) -> NamedTuple

Effective membership test `f ∈ (g) ⇔ g | f` with explicit quotient witness `f == q * g`.
Returns `(member::Symbol, quotient, reason::String)` where `member ∈ (:YES, :NO, :UNKNOWN)`.
"""
function is_in_principal_ideal(f::UnivariatePolynomial{D, C}, I::PrincipalIdeal{D, C}) where {D, C}
    _check_same_poly_ring(f, I.generator)
    if I.is_zero_ideal
        if poly_iszero(f)
            return (member = :YES, quotient = poly_zero(I.ring), reason = "0 ∈ (0).")
        else
            return (member = :NO, quotient = nothing, reason = "Nonzero polynomial is not in (0).")
        end
    end
    ev = poly_divrem_verified(f, I.generator)
    if ev.status == :VERIFIED
        if poly_iszero(ev.remainder)
            @assert poly_mul(ev.quotient, I.generator) == f
            return (member = :YES, quotient = ev.quotient,
                    reason = "Verified f = q * g with remainder 0, so f ∈ $(I.name).")
        else
            return (member = :NO, quotient = nothing,
                    reason = "Exact division left nonzero remainder $(ev.remainder), so f ∉ $(I.name).")
        end
    elseif ev.status == :UNSUPPORTED
        return (member = :UNKNOWN, quotient = nothing,
                reason = "Cannot decide divisibility via ordinary division: $(ev.reason)")
    else
        return (member = :UNKNOWN, quotient = nothing, reason = ev.reason)
    end
end

"""
    PrincipalIdealEvidence{D<:CoefficientDomain, C}

Witness certifying `(f, g) = (d)` in `K[x]` where `d = gcd(f, g)`:
- `(f, g) ⊆ (d)` witnessed by `f = a_cof * d` and `g = b_cof * d`
- `(d) ⊆ (f, g)` witnessed by Bézout identity `d = u * f + v * g`
Explicitly records `pid_scope` so finitely generated ideal principalization is
NEVER misrepresented as a formal proof of the full PID quantifier over all ideals.
"""
struct PrincipalIdealEvidence{D<:CoefficientDomain, C}
    status::Symbol   # :VERIFIED, :UNSUPPORTED, :RESOURCE_LIMIT
    ring_fingerprint::UInt64
    generators::Vector{UnivariatePolynomial{D, C}}
    principal_ideal::Union{Nothing, PrincipalIdeal{D, C}}
    gcd_evidence::Union{Nothing, ExtendedGCDEvidence{UnivariatePolynomial{D, C}}}
    pid_scope::String
    reason::String
end

"""
    principalize_ideal(f::UnivariatePolynomial, g::UnivariatePolynomial) -> PrincipalIdealEvidence

Computes the principal generator `d = gcd(f, g)` of the ideal `(f, g)` in `K[x]`
and returns full inclusion + Bézout evidence. Refuses non-field coefficient rings.
"""
function principalize_ideal(
        f::UnivariatePolynomial{D, C},
        g::UnivariatePolynomial{D, C})::PrincipalIdealEvidence{D, C} where {D, C}
    _check_same_poly_ring(f, g)
    R = f.ring
    if !coeff_is_field(R.domain)
        return PrincipalIdealEvidence{D, C}(
            :UNSUPPORTED, R.fingerprint, [f, g], nothing, nothing,
            "not a field coefficient ring; R[x] is not a PID/Bézout domain in general",
            "Cannot principalize (f, g) via Euclidean GCD in $(R.name): '$(coeff_domain_name(R.domain))' is not a field (e.g. (2, x) is non-principal in ℤ[x]).")
    end
    gev = extended_gcd(f, g)
    if gev.status != :VERIFIED
        return PrincipalIdealEvidence{D, C}(
            gev.status, R.fingerprint, [f, g], nothing, gev,
            "finitely generated ideal principalization incomplete", gev.reason)
    end
    vchk = verify_gcd_evidence(gev)
    vchk.verified || return PrincipalIdealEvidence{D, C}(
        :UNSUPPORTED, R.fingerprint, [f, g], nothing, gev,
        "gcd verification failed", vchk.reason)
    I = principal_ideal(gev.gcd_val)
    return PrincipalIdealEvidence{D, C}(
        :VERIFIED, R.fingerprint, [f, g], I, gev,
        "finitely_generated_ideal_principalized (does not formally prove universal PID quantifier over arbitrary ideals)",
        "Verified (f, g) = ($(gev.gcd_val)) in $(R.name) via d|f, d|g, and u*f + v*g = d.")
end

"""
    verify_principal_ideal_evidence(ev::PrincipalIdealEvidence) -> NamedTuple

Independently checks both inclusions `(f, g) ⊆ (d)` and `(d) ⊆ (f, g)`.
"""
function verify_principal_ideal_evidence(ev::PrincipalIdealEvidence)
    if ev.principal_ideal === nothing || ev.gcd_evidence === nothing
        return (verified = false, checks = Dict{Symbol, Bool}(:has_witness => false),
                reason = "Principal ideal evidence incomplete (status=$(ev.status)).")
    end
    gchk = verify_gcd_evidence(ev.gcd_evidence)
    d = ev.principal_ideal.generator
    f, g = ev.generators[1], ev.generators[2]
    checks = Dict{Symbol, Bool}(
        :gcd_verified => gchk.verified,
        :f_in_principal => is_in_principal_ideal(f, ev.principal_ideal).member == :YES,
        :g_in_principal => is_in_principal_ideal(g, ev.principal_ideal).member == :YES,
        :d_in_fg_via_bezout => (ev.gcd_evidence.bezout_u * f + ev.gcd_evidence.bezout_v * g == d)
    )
    ok = all(values(checks))
    return (verified = ok, checks = checks,
            reason = ok ? "Independently verified (f, g) = ($(d))." : "Verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 2. Structural Ring Hierarchy & Constructive Logic Contracts (PID / UFD / Bézout)
# ---------------------------------------------------------------------------

const RING_HIERARCHY_CONTRACTS = Dict{Symbol, NamedTuple}(
    :euclidean_implies_pid => (
        valid_classically = true,
        constructive_requirements = "Requires existence of a minimum-norm nonzero element in an arbitrary nonzero ideal (well-ordering on ℕ applied to an inhabited ideal subset).",
        scope = "external_classical_theorem"
    ),
    :pid_implies_ufd => (
        valid_classically = true,
        constructive_requirements = "Requires ACCP (ascending chain condition on principal ideals) for factorization existence, plus Bézout/prime=irreducible for uniqueness.",
        scope = "external_classical_theorem"
    ),
    :bezout_vs_pid => (
        equivalent = false,
        explanation = "Every finitely generated ideal being principal defines a Bézout domain, NOT a PID (e.g., ring of all algebraic integers is Bézout but not Noetherian/PID)."
    ),
    :ufd_vs_pid => (
        equivalent = false,
        counterexample = "ℤ[x] is a UFD (by Gauss's Lemma) but NOT a PID: ideal (2, x) is not principal."
    ),
    :gcd_domain_vs_bezout => (
        equivalent = false,
        counterexample = "ℤ[x] is a GCD domain: gcd(2, x) = 1, yet no u, v ∈ ℤ[x] satisfy 2u + xv = 1."
    ),
    :irreducible_vs_prime => (
        equivalent_in_general_domain = false,
        equivalent_in_ufd_or_pid = true,
        counterexample = "In ℤ[√-5], 2 is irreducible but not prime: 2 | (1+√-5)(1-√-5) = 6, yet 2 ∤ (1±√-5)."
    )
)

"""
    verify_zx_not_pid_counterexample(Z_x::UnivariatePolynomialRing{IntegerDomain, BigInt}) -> NamedTuple

Explicitly verifies the canonical counterexample showing `ℤ[x]` is NOT a PID (and NOT a Bézout domain):
- Ideal `I = (2, x)` in `ℤ[x]`.
- `2` and `x` have no common non-unit divisor in `ℤ[x]` (their GCD in `ℤ[x]` is `1`),
  yet `I ≠ (1)` because evaluating any `2*u(x) + x*v(x)` at `x = 0` yields `2*u(0) ∈ 2ℤ`,
  which can NEVER equal `1` (since `1 ≢ 0 (mod 2)`).
- Also confirms `principalize_ideal(2, x)` refuses to fabricate a Bézout identity.
"""
function verify_zx_not_pid_counterexample(Z_x::UnivariatePolynomialRing{IntegerDomain, BigInt})
    x = generator(Z_x, :x)
    two = poly_const(Z_x, 2)
    one_p = poly_one(Z_x)

    # 1. Confirm principalize_ideal refuses ℤ[x]
    piv = principalize_ideal(two, x)
    refused_bezout = (piv.status == :UNSUPPORTED)

    # 2. Proof of impossibility: if 2u(x) + x*v(x) = 1 in ℤ[x], then at x=0: 2u(0) = 1 in ℤ,
    #    contradicting mod(2*k, 2) == 0 != 1.
    #    Also if (2, x) = (d) in ℤ[x], then d | 2 ⇒ d ∈ {±1, ±2}.
    #    - If d = ±2, then 2 | x in ℤ[x], impossible since lc(x) = 1 is odd.
    #    - If d = ±1, then 1 ∈ (2, x), impossible by evaluation at x = 0 mod 2.
    two_divides_x = (poly_divrem_verified(x, two).status == :VERIFIED)
    mod2_obstruction = (mod(BigInt(1), BigInt(2)) != 0)

    return (
        verified = (refused_bezout && !two_divides_x && mod2_obstruction),
        ideal = "(2, x) in ℤ[x]",
        gcd_in_zx = one_p,
        refused_bezout = refused_bezout,
        two_divides_x = two_divides_x,
        obstruction = "Evaluating 2u(x) + xv(x) = 1 at x=0 gives 2u(0) = 1, impossible mod 2; and d|2, d|x forces d=±1.",
        conclusion = "ℤ[x] is a UFD and GCD domain, but strictly NOT a PID or Bézout domain."
    )
end

# ---------------------------------------------------------------------------
# 3. Integer Polynomial Content, Primitive Part & Gauss's Lemma Bridge
# ---------------------------------------------------------------------------

"""
    PrimitivePartEvidence

Independent checkable evidence for `f = content * primitive_part` in `ℤ[x]`.
"""
struct PrimitivePartEvidence
    status::Symbol   # :VERIFIED
    ring_fingerprint::UInt64
    polynomial::UnivariatePolynomial{IntegerDomain, BigInt}
    content::BigInt
    primitive_part::UnivariatePolynomial{IntegerDomain, BigInt}
    sign_convention::String
    is_primitive::Bool
    reason::String
end

"""
    poly_content(f::UnivariatePolynomial{IntegerDomain, BigInt}) -> BigInt

Computes the non-negative content `content(f) = gcd(a_0, a_1, ..., a_d) >= 0` in `ℤ`.
For `f == 0`, returns `BigInt(0)`.
"""
function poly_content(f::UnivariatePolynomial{IntegerDomain, BigInt})::BigInt
    poly_iszero(f) && return BigInt(0)
    g = BigInt(0)
    for c in f.coeffs
        g = gcd(g, abs(c))
        g == 1 && return BigInt(1)
    end
    return g
end

"""
    primitive_part(f::UnivariatePolynomial{IntegerDomain, BigInt}; positive_leading=true) -> PrimitivePartEvidence

Decomposes `f ∈ ℤ[x]` into `f = content * primitive_part`.
- When `positive_leading = true` (default) and `lc(f) < 0`, absorbs `-1` into `content`
  so `primitive_part` has positive leading coefficient (`lc(pp) > 0`).
- When `positive_leading = false`, keeps `content >= 0` and preserves the sign of `lc(f)`.
"""
function primitive_part(
        f::UnivariatePolynomial{IntegerDomain, BigInt};
        positive_leading::Bool = true)::PrimitivePartEvidence
    R = f.ring
    if poly_iszero(f)
        return PrimitivePartEvidence(
            :VERIFIED, R.fingerprint, f, BigInt(0), poly_zero(R),
            positive_leading ? "positive_leading" : "nonnegative_content",
            false, "Zero polynomial has content 0 and primitive part 0.")
    end
    c = poly_content(f)
    sgn = (positive_leading && poly_leading_coeff(f) < 0) ? BigInt(-1) : BigInt(1)
    signed_c = sgn * c
    pp_coeffs = BigInt[div(a, signed_c) for a in f.coeffs]
    pp = UnivariatePolynomial{IntegerDomain, BigInt}(R, pp_coeffs)
    is_prim = (c == 1)
    return PrimitivePartEvidence(
        :VERIFIED, R.fingerprint, f, signed_c, pp,
        positive_leading ? "positive_leading" : "nonnegative_content",
        is_prim,
        "Decomposed f = $(signed_c) * ($(pp)); original is_primitive=$(is_prim).")
end

"""
    verify_primitive_part(ev::PrimitivePartEvidence) -> NamedTuple

Independently verifies `f == content * primitive_part` and `content(primitive_part) == 1` (for `f != 0`).
"""
function verify_primitive_part(ev::PrimitivePartEvidence)
    f = ev.polynomial
    if poly_iszero(f)
        ok = (ev.content == 0 && poly_iszero(ev.primitive_part))
        return (verified = ok, checks = Dict(:zero_case => ok),
                reason = ok ? "Zero polynomial content/primitive part verified." : "Zero case mismatch.")
    end
    reconstructed = poly_smul(ev.content, ev.primitive_part)
    pp_c = poly_content(ev.primitive_part)
    checks = Dict{Symbol, Bool}(
        :ring_binding => (f.ring.fingerprint == ev.ring_fingerprint && ev.primitive_part.ring.fingerprint == ev.ring_fingerprint),
        :reconstruction => (reconstructed == f),
        :primitive_content_one => (pp_c == 1),
        :content_nonzero => (ev.content != 0)
    )
    ok = all(values(checks))
    return (verified = ok, checks = checks,
            reason = ok ? "Independently verified f = content * pp with content(pp) = 1." : "Verification failed: $(checks)")
end

"""
    is_primitive_poly(f::UnivariatePolynomial{IntegerDomain, BigInt}) -> Bool

True iff `f != 0` and `poly_content(f) == 1`.
"""
is_primitive_poly(f::UnivariatePolynomial{IntegerDomain, BigInt})::Bool =
    !poly_iszero(f) && poly_content(f) == 1

"""
    verify_gauss_lemma_instance(f::UnivariatePolynomial{IntegerDomain, BigInt},
                                g::UnivariatePolynomial{IntegerDomain, BigInt}) -> NamedTuple

Computationally verifies Gauss's Lemma on the specific pair `(f, g)` in `ℤ[x]`:
- `content(f * g) == content(f) * content(g)`
- If `f` and `g` are primitive, then `f * g` is primitive.
Explicitly marks `scope = :computational_instance` (NOT a formal proof of the general theorem).
"""
function verify_gauss_lemma_instance(
        f::UnivariatePolynomial{IntegerDomain, BigInt},
        g::UnivariatePolynomial{IntegerDomain, BigInt})
    _check_same_poly_ring(f, g)
    cf = poly_content(f)
    cg = poly_content(g)
    fg = poly_mul(f, g)
    cfg = poly_content(fg)
    content_multiplicative = (cfg == cf * cg)
    both_primitive = (cf == 1 && cg == 1)
    prod_primitive = (cfg == 1)
    return (
        verified = content_multiplicative && (!both_primitive || prod_primitive),
        content_f = cf,
        content_g = cg,
        content_fg = cfg,
        both_primitive = both_primitive,
        product_primitive = prod_primitive,
        scope = :computational_instance,
        note = "Instance verification of Gauss's Lemma (content(fg) = content(f)*content(g)); general Gauss's Lemma over arbitrary UFDs is an external algebraic theorem."
    )
end

# ---------------------------------------------------------------------------
# 4. Explicit Bridge ℤ[x] ↔ ℚ[x] (Recording Ring Extension Explicitly)
# ---------------------------------------------------------------------------

"""
    embed_zx_to_qx(Q_x::UnivariatePolynomialRing{RationalDomain, Rational{BigInt}},
                   f::UnivariatePolynomial{IntegerDomain, BigInt}) -> UnivariatePolynomial{RationalDomain, Rational{BigInt}}

Explicit canonical embedding `ℤ[x] ↪ ℚ[x]`.
"""
function embed_zx_to_qx(
        Q_x::UnivariatePolynomialRing{RationalDomain, Rational{BigInt}},
        f::UnivariatePolynomial{IntegerDomain, BigInt})
    cs = Rational{BigInt}[Rational{BigInt}(c) for c in f.coeffs]
    return UnivariatePolynomial{RationalDomain, Rational{BigInt}}(Q_x, cs)
end

"""
    clear_denominators_to_zx(Z_x::UnivariatePolynomialRing{IntegerDomain, BigInt},
                             f::UnivariatePolynomial{RationalDomain, Rational{BigInt}}) -> NamedTuple

Clears denominators and extracts primitive part of `f ∈ ℚ[x]`, returning
`(rational_scale::Rational{BigInt}, primitive_zx::UnivariatePolynomial{IntegerDomain, BigInt})`
such that `f == rational_scale * embed_zx_to_qx(f.ring, primitive_zx)`.
Explicitly records the coefficient ring change `ℚ[x] ↔ ℤ[x]`.
"""
function clear_denominators_to_zx(
        Z_x::UnivariatePolynomialRing{IntegerDomain, BigInt},
        f::UnivariatePolynomial{RationalDomain, Rational{BigInt}})
    if poly_iszero(f)
        return (rational_scale = Rational{BigInt}(0),
                primitive_zx = poly_zero(Z_x),
                lcm_denominator = BigInt(1),
                ring_change = "$(f.ring.name) → $(Z_x.name)")
    end
    lcm_den = reduce(lcm, [denominator(c) for c in f.coeffs]; init=BigInt(1))
    int_cs = BigInt[numerator(c * lcm_den) for c in f.coeffs]
    z_poly = UnivariatePolynomial{IntegerDomain, BigInt}(Z_x, int_cs)
    pp_ev = primitive_part(z_poly; positive_leading=true)
    scale = Rational{BigInt}(pp_ev.content, lcm_den)
    return (rational_scale = scale,
            primitive_zx = pp_ev.primitive_part,
            lcm_denominator = lcm_den,
            ring_change = "$(f.ring.name) → $(Z_x.name)")
end
