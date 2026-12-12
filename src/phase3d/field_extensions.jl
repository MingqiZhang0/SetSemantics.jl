# Algebra Phase 3D — General Finite Simple Algebraic Field Extensions K[x]/(f),
# Algebraic Elements, Verified Bézout Inversion & Effective CoefficientDomain Adapter
#
# Mathematical contracts:
# - Reuses Phase 3C `UnivariatePolynomialRing`, `PolynomialQuotientRing`, `extended_gcd`,
#   `poly_mod_inv`, `check_irreducibility`, and `IrreducibilityEvidence` directly.
# - NEVER trusts an unverified `status == :IRREDUCIBLE` field on `IrreducibilityEvidence`:
#   `verify_irreducibility_evidence` independently re-checks the mathematical criterion
#   (Rabin, Eisenstein, degree 1, degree 2-3 root-free, degree 4 quadratic-free) and
#   binding to the exact polynomial and ring fingerprint.
# - Strictly distinguishes:
#     * `:VERIFIED_FIELD_EXTENSION` (irreducibility independently certified)
#     * `:CONDITIONAL_ASSUMED_IRREDUCIBLE` (irreducibility unknown/unsupported, explicitly assumed)
#   Conditional extensions CANNOT be promoted to verified `AlgebraicExtensionDomain`.
# - Degree-1 extensions `K[x]/(x - a) ≅ K` are explicitly flagged `is_trivial_degree_one = true`.
# - Strictly distinguishes `characteristic` (`p`) from finite `order` (`q^n`), and NEVER
#   force-allocates `q^n` elements when `q^n` exceeds `max_enum_budget`.
# - Elements carry strict parent-extension fingerprint binding; mixing elements from
#   distinct extensions (even with identical generator display names) throws `ArgumentError`.

# ---------------------------------------------------------------------------
# 1. Independent Irreducibility Evidence Verifier (Anti-Forgery Gate)
# ---------------------------------------------------------------------------

"""
    verify_irreducibility_evidence(ev::IrreducibilityEvidence) -> NamedTuple

Independently re-verifies an `IrreducibilityEvidence` WITHOUT trusting `ev.status`:
1. Checks ring fingerprint binding `ev.polynomial.ring.fingerprint == ev.ring_fingerprint`.
2. Checks `f != 0`, `deg(f) >= 1`, and base domain qualification.
3. Re-runs/re-checks the claimed mathematical criterion (`ev.method`) directly on `ev.polynomial`:
   - `:degree_one_over_field`
   - `:rabin_finite_field`
   - `:eisenstein_criterion`
   - `:no_rational_root_deg_2_3`
   - `:no_linear_or_quadratic_factor_deg4`
   Unknown or forged methods are rejected!
"""
function verify_irreducibility_evidence(ev::IrreducibilityEvidence{D, C}) where {D<:CoefficientDomain, C}
    f = ev.polynomial
    R = f.ring
    d = R.domain
    checks = Dict{Symbol, Bool}()

    checks[:ring_binding] = (R.fingerprint == ev.ring_fingerprint)
    checks[:nonzero] = !poly_iszero(f)
    checks[:positive_degree] = (poly_degree(f) >= 1)
    checks[:claimed_irreducible] = (ev.status == :IRREDUCIBLE)

    if !(checks[:ring_binding] && checks[:nonzero] && checks[:positive_degree] && checks[:claimed_irreducible])
        return (verified = false, checks = checks, method = ev.method,
                reason = "Irreducibility evidence failed basic preconditions: $(checks)")
    end

    n = poly_degree(f)
    criterion_ok = false
    reason = ""

    if ev.method == :degree_one_over_field
        criterion_ok = coeff_is_field(d) && (n == 1)
        reason = criterion_ok ? "Independently verified degree-1 polynomial over field $(coeff_domain_name(d))." :
                                "Claimed :degree_one_over_field invalid (is_field=$(coeff_is_field(d)), deg=$(n))."
    elseif ev.method == :rabin_finite_field
        if coeff_is_field(d) && coeff_is_finite(d)
            recheck = check_irreducibility_finite_field(f)
            criterion_ok = (recheck.status == :IRREDUCIBLE)
            reason = criterion_ok ? "Independently re-verified Rabin irreducibility over $(coeff_domain_name(d))." :
                                    "Rabin re-verification failed: $(recheck.reason)"
        else
            criterion_ok = false
            reason = "Claimed :rabin_finite_field on non-finite-field domain $(coeff_domain_name(d))."
        end
    elseif ev.method == :eisenstein_criterion
        if d isa IntegerDomain
            recheck = check_eisenstein_criterion(f)
            criterion_ok = (recheck.status == :IRREDUCIBLE)
            reason = criterion_ok ? "Independently re-verified Eisenstein criterion in ℤ[x]." :
                                    "Eisenstein re-verification failed: $(recheck.reason)"
        elseif d isa RationalDomain
            Z_x = univariate_polynomial_ring(IntegerDomain(), R.var.id; var_display=R.var.display_name)
            z_prim = clear_denominators_to_zx(Z_x, f).primitive_zx
            recheck = check_eisenstein_criterion(z_prim)
            criterion_ok = (recheck.status == :IRREDUCIBLE)
            reason = criterion_ok ? "Independently re-verified Eisenstein criterion on primitive counterpart in ℤ[x] (Gauss's Lemma)." :
                                    "Eisenstein re-verification failed on primitive counterpart: $(recheck.reason)"
        else
            criterion_ok = false
            reason = "Claimed :eisenstein_criterion on unsupported domain $(coeff_domain_name(d))."
        end
    elseif ev.method == :no_rational_root_deg_2_3
        if d isa RationalDomain && (n == 2 || n == 3)
            rts = rational_roots(to_exact_univariate_poly(f))
            criterion_ok = isempty(rts)
            reason = criterion_ok ? "Independently verified degree-$(n) polynomial over ℚ has no rational roots." :
                                    "Polynomial has rational root(s): $(rts); claimed irreducibility is FALSE."
        else
            criterion_ok = false
            reason = "Claimed :no_rational_root_deg_2_3 invalid (domain=$(coeff_domain_name(d)), deg=$(n))."
        end
    elseif ev.method == :no_linear_or_quadratic_factor_deg4
        if d isa RationalDomain && n == 4
            rts = rational_roots(to_exact_univariate_poly(f))
            Z_x = univariate_polynomial_ring(IntegerDomain(), R.var.id; var_display=R.var.display_name)
            z_prim = clear_denominators_to_zx(Z_x, f).primitive_zx
            qsplit = _find_quadratic_factor_zx(z_prim)
            a0 = z_prim.coeffs[1]
            a4 = z_prim.coeffs[5]
            f1 = poly_eval(z_prim, BigInt(1))
            search_complete = a0 != 0 && a4 != 0 && f1 != 0 &&
                length(_int_divisors(a4)) <= 32 && length(_int_divisors(a0)) <= 64 && length(_int_divisors(f1)) <= 128
            criterion_ok = isempty(rts) && qsplit === nothing && search_complete
            reason = criterion_ok ? "Independently verified degree-4 polynomial over ℚ has no rational roots or quadratic factors." :
                                    "Degree-4 irreducibility re-verification failed."
        else
            criterion_ok = false
            reason = "Claimed :no_linear_or_quadratic_factor_deg4 invalid."
        end
    else
        criterion_ok = false
        reason = "Unrecognized or unverified irreducibility method :$(ev.method); refusing to trust unverified claim."
    end

    checks[:criterion_reverified] = criterion_ok
    return (verified = all(values(checks)), checks = checks, method = ev.method, reason = reason)
end

# ---------------------------------------------------------------------------
# 2. General Finite Simple Algebraic Field Extension L = K[x]/(f)
# ---------------------------------------------------------------------------

const _ALG_EXT_COUNTER = Ref{UInt64}(0)

function _next_alg_ext_fingerprint(poly_ring_fp::UInt64, mod_coeffs, gen_sym::Symbol)::UInt64
    _ALG_EXT_COUNTER[] += UInt64(1)
    return hash((:AlgebraicExtension, poly_ring_fp, mod_coeffs, gen_sym, _ALG_EXT_COUNTER[]))
end

"""
    AlgebraicExtension{D<:CoefficientDomain, C}

General finite simple algebraic field extension `L = K[x]/(f)` where `K` is a verified
field (`coeff_is_field(K)`), `f ∈ K[x]` is monic with `deg(f) >= 1`, and irreducibility
is either independently verified (`qualification == :VERIFIED_FIELD_EXTENSION`) or
explicitly marked conditional (`qualification == :CONDITIONAL_ASSUMED_IRREDUCIBLE`).

Reuses Phase 3C `PolynomialQuotientRing{D, C}` directly.
"""
struct AlgebraicExtension{D<:CoefficientDomain, C}
    base_domain::D
    poly_ring::UnivariatePolynomialRing{D, C}
    quotient_ring::PolynomialQuotientRing{D, C}
    modulus::UnivariatePolynomial{D, C}             # monic normalized f
    original_polynomial::UnivariatePolynomial{D, C}
    degree::Int                                     # [L : K] = deg(f)
    is_trivial_degree_one::Bool                     # true iff deg(f) == 1 (L ≅ K)
    generator_symbol::Symbol
    generator_display::String
    irreducibility_evidence::IrreducibilityEvidence{D, C}
    qualification::Symbol                           # :VERIFIED_FIELD_EXTENSION or :CONDITIONAL_ASSUMED_IRREDUCIBLE
    is_field_verified::Bool
    characteristic::BigInt
    is_finite::Bool
    order::Union{Nothing, BigInt}                   # q^n when finite, nothing when infinite
    fingerprint::UInt64
    name::String
    formal_carrier_status::Symbol                   # :effective_quotient_extension
end

Base.:(==)(a::AlgebraicExtension, b::AlgebraicExtension)::Bool = (a.fingerprint == b.fingerprint)
Base.hash(a::AlgebraicExtension, h::UInt) = hash((:AlgebraicExtension, a.fingerprint), h)
Base.show(io::IO, L::AlgebraicExtension) = print(io, L.name)

"""
    algebraic_extension(base_domain::D, f::UnivariatePolynomial{D, C};
        irreducibility_evidence=nothing, generator_name=:α, generator_display=nothing,
        name=nothing, allow_assumed_irreducible=false) -> AlgebraicExtension{D, C}

Constructs the finite simple algebraic extension `L = K[x]/(f)`:
- Requires `coeff_is_field(base_domain)` and `f.ring.domain == base_domain`.
- Rejects zero polynomials, constant polynomials (`deg(f) < 1`), reducible polynomials,
  forged or mismatched `irreducibility_evidence`, and `:UNKNOWN`/`:UNSUPPORTED` unless
  `allow_assumed_irreducible=true` (in which case `is_field_verified == false`).
"""
function algebraic_extension(
        base_domain::D,
        f::UnivariatePolynomial{D, C};
        irreducibility_evidence::Union{Nothing, IrreducibilityEvidence{D, C}} = nothing,
        generator_name::Symbol = :α,
        generator_display::Union{Nothing, String} = nothing,
        name::Union{Nothing, String} = nothing,
        allow_assumed_irreducible::Bool = false)::AlgebraicExtension{D, C} where {D<:CoefficientDomain, C}
    coeff_is_field(base_domain) ||
        throw(ArgumentError("Algebraic field extension requires a verified field base domain; '$(coeff_domain_name(base_domain))' is not a field."))
    f.ring.domain == base_domain ||
        throw(ArgumentError("Polynomial f belongs to domain '$(coeff_domain_name(f.ring.domain))', not '$(coeff_domain_name(base_domain))'."))
    poly_iszero(f) &&
        throw(ArgumentError("Defining polynomial f cannot be the zero polynomial."))
    n = poly_degree(f)
    n >= 1 ||
        throw(ArgumentError("Defining polynomial f must be non-constant (deg(f) >= 1), got deg=$(n)."))

    f_monic = poly_make_monic(f)
    R = f.ring

    # Obtain & independently verify irreducibility evidence
    ev = if irreducibility_evidence !== nothing
        # Verify evidence binds to the same ring and same polynomial (up to unit scaling)
        irreducibility_evidence.ring_fingerprint == R.fingerprint ||
            throw(ArgumentError("IrreducibilityEvidence ring fingerprint does not match polynomial ring '$(R.name)'."))
        ev_p = irreducibility_evidence.polynomial
        (!poly_iszero(ev_p) && poly_degree(ev_p) >= 1 && poly_make_monic(ev_p) == f_monic) ||
            throw(ArgumentError("IrreducibilityEvidence polynomial '$(ev_p)' does not match defining polynomial '$(f)'."))
        irreducibility_evidence
    else
        check_irreducibility(f_monic)
    end

    qual = :UNQUALIFIED
    is_fld = false

    if ev.status == :IRREDUCIBLE
        vchk = verify_irreducibility_evidence(ev)
        vchk.verified ||
            throw(ArgumentError("Provided IrreducibilityEvidence failed independent verification: $(vchk.reason)"))
        qual = :VERIFIED_FIELD_EXTENSION
        is_fld = true
    elseif ev.status == :REDUCIBLE
        throw(ArgumentError("Defining polynomial f = $(f) is REDUCIBLE in $(R.name): $(ev.reason). Cannot form a field extension."))
    elseif ev.status in (:UNKNOWN, :UNSUPPORTED, :RESOURCE_LIMIT)
        if allow_assumed_irreducible
            qual = :CONDITIONAL_ASSUMED_IRREDUCIBLE
            is_fld = false
        else
            throw(ArgumentError("Irreducibility of f = $(f) in $(R.name) is $(ev.status) ($(ev.reason)). Refusing to construct verified field extension without verified irreducibility evidence."))
        end
    else
        throw(ArgumentError("Invalid irreducibility status :$(ev.status) for f = $(f): $(ev.reason)"))
    end

    # Reuse Phase 3C PolynomialQuotientRing directly (with monic modulus)
    qring = PolynomialQuotientRing{D, C}(
        R, f_monic, is_fld, ev,
        hash((:PolynomialQuotientRing, R.fingerprint, f_monic.coeffs)),
        "$(R.name)/($(f_monic))"
    )

    ch = coeff_characteristic(base_domain)
    is_fin = coeff_is_finite(base_domain)
    ord = is_fin ? (coeff_order(base_domain)^n) : nothing

    gdisp = generator_display === nothing ? string(generator_name) : generator_display
    fp = _next_alg_ext_fingerprint(R.fingerprint, f_monic.coeffs, generator_name)
    lname = name === nothing ? "$(coeff_domain_name(base_domain))[$(R.var.display_name)]/($(f_monic))" : name

    return AlgebraicExtension{D, C}(
        base_domain, R, qring, f_monic, f, n, (n == 1),
        generator_name, gdisp, ev, qual, is_fld,
        ch, is_fin, ord, fp, lname, :effective_quotient_extension
    )
end

# Catch mismatched polynomial domain vs base_domain with a clean ArgumentError
function algebraic_extension(base_domain::CoefficientDomain, f::UnivariatePolynomial; kwargs...)
    throw(ArgumentError("Base domain '$(coeff_domain_name(base_domain))' does not match polynomial ring domain '$(coeff_domain_name(f.ring.domain))'."))
end

# ---------------------------------------------------------------------------
# 3. Algebraic Extension Elements (Canonical Remainders)
# ---------------------------------------------------------------------------

"""
    AlgebraicExtensionElement{D<:CoefficientDomain, C}

Canonical element `[p] ∈ L = K[x]/(f)` represented by the unique remainder
`rep = p mod f` with `deg(rep) < deg(f)` (or `0`).
Strictly bound to `extension::AlgebraicExtension{D, C}`.
"""
struct AlgebraicExtensionElement{D<:CoefficientDomain, C}
    extension::AlgebraicExtension{D, C}
    rep::UnivariatePolynomial{D, C}
end

function _check_same_extension(a::AlgebraicExtensionElement, b::AlgebraicExtensionElement)
    a.extension.fingerprint == b.extension.fingerprint ||
        throw(ArgumentError("Cannot mix elements from distinct extensions '$(a.extension.name)' (fp=$(a.extension.fingerprint)) and '$(b.extension.name)' (fp=$(b.extension.fingerprint))."))
end

"""
    ext_element(L::AlgebraicExtension, p::UnivariatePolynomial) -> AlgebraicExtensionElement
    ext_element(L::AlgebraicExtension, coeffs::AbstractVector) -> AlgebraicExtensionElement

Constructs the canonical element `[p] ∈ L` by reducing `p` modulo `L.modulus`.
"""
function ext_element(L::AlgebraicExtension{D, C}, p::UnivariatePolynomial{D, C})::AlgebraicExtensionElement{D, C} where {D, C}
    p.ring.fingerprint == L.poly_ring.fingerprint ||
        throw(ArgumentError("Polynomial belongs to ring '$(p.ring.name)', not '$(L.poly_ring.name)'."))
    return AlgebraicExtensionElement{D, C}(L, poly_mod_reduce(L.quotient_ring, p))
end

function ext_element(L::AlgebraicExtension{D, C}, coeffs::AbstractVector)::AlgebraicExtensionElement{D, C} where {D, C}
    p = univariate_poly(L.poly_ring, coeffs)
    return AlgebraicExtensionElement{D, C}(L, poly_mod_reduce(L.quotient_ring, p))
end

ext_zero(L::AlgebraicExtension{D, C}) where {D, C} =
    AlgebraicExtensionElement{D, C}(L, poly_zero(L.poly_ring))

ext_one(L::AlgebraicExtension{D, C}) where {D, C} =
    AlgebraicExtensionElement{D, C}(L, poly_mod_reduce(L.quotient_ring, poly_one(L.poly_ring)))

function ext_const(L::AlgebraicExtension{D, C}, c)::AlgebraicExtensionElement{D, C} where {D, C}
    if c isa AbstractFloat
        throw(ArgumentError("Silent floating-point coercion ($(repr(c))) into exact extension '$(L.name)' is prohibited."))
    end
    p = poly_const(L.poly_ring, c)
    return AlgebraicExtensionElement{D, C}(L, poly_mod_reduce(L.quotient_ring, p))
end

"""
    extension_generator(L::AlgebraicExtension) -> AlgebraicExtensionElement

Returns the canonical algebraic generator `α = [x] ∈ L = K[x]/(f)` satisfying `f(α) = 0`.
"""
extension_generator(L::AlgebraicExtension{D, C}) where {D, C} =
    AlgebraicExtensionElement{D, C}(L, poly_mod_reduce(L.quotient_ring, generator(L.poly_ring)))

Base.iszero(a::AlgebraicExtensionElement)::Bool = poly_iszero(a.rep)
Base.isone(a::AlgebraicExtensionElement)::Bool = (a.rep == ext_one(a.extension).rep)

function Base.:(==)(a::AlgebraicExtensionElement, b::AlgebraicExtensionElement)::Bool
    a.extension.fingerprint == b.extension.fingerprint || return false
    return a.rep == b.rep
end

function Base.hash(a::AlgebraicExtensionElement, h::UInt)
    return hash((:AlgebraicExtensionElement, a.extension.fingerprint, a.rep), h)
end

# ---------------------------------------------------------------------------
# 4. Exact Field Arithmetic & Verified Bézout Inversion
# ---------------------------------------------------------------------------

function Base.:+(a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C}
    _check_same_extension(a, b)
    return AlgebraicExtensionElement{D, C}(a.extension, poly_mod_add(a.extension.quotient_ring, a.rep, b.rep))
end

function Base.:-(a::AlgebraicExtensionElement{D, C}) where {D, C}
    return AlgebraicExtensionElement{D, C}(a.extension, poly_mod_reduce(a.extension.quotient_ring, poly_neg(a.rep)))
end

function Base.:-(a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C}
    _check_same_extension(a, b)
    return AlgebraicExtensionElement{D, C}(a.extension, poly_mod_reduce(a.extension.quotient_ring, poly_sub(a.rep, b.rep)))
end

function Base.:*(a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C}
    _check_same_extension(a, b)
    return AlgebraicExtensionElement{D, C}(a.extension, poly_mod_mul(a.extension.quotient_ring, a.rep, b.rep))
end

# Cross-extension safety fallbacks
Base.:+(a::AlgebraicExtensionElement{D1, C1}, b::AlgebraicExtensionElement{D2, C2}) where {D1, C1, D2, C2} =
    throw(ArgumentError("Cannot add elements from distinct extensions '$(a.extension.name)' and '$(b.extension.name)'."))
Base.:-(a::AlgebraicExtensionElement{D1, C1}, b::AlgebraicExtensionElement{D2, C2}) where {D1, C1, D2, C2} =
    throw(ArgumentError("Cannot subtract elements from distinct extensions '$(a.extension.name)' and '$(b.extension.name)'."))
Base.:*(a::AlgebraicExtensionElement{D1, C1}, b::AlgebraicExtensionElement{D2, C2}) where {D1, C1, D2, C2} =
    throw(ArgumentError("Cannot multiply elements from distinct extensions '$(a.extension.name)' and '$(b.extension.name)'."))

# Exact integer/rational convenience operators (strictly rejecting floats!)
Base.:+(a::AlgebraicExtensionElement, c::Union{Integer, Rational}) = a + ext_const(a.extension, c)
Base.:+(c::Union{Integer, Rational}, a::AlgebraicExtensionElement) = ext_const(a.extension, c) + a
Base.:-(a::AlgebraicExtensionElement, c::Union{Integer, Rational}) = a - ext_const(a.extension, c)
Base.:-(c::Union{Integer, Rational}, a::AlgebraicExtensionElement) = ext_const(a.extension, c) - a
Base.:*(c::Union{Integer, Rational}, a::AlgebraicExtensionElement) = ext_const(a.extension, c) * a
Base.:*(a::AlgebraicExtensionElement, c::Union{Integer, Rational}) = a * ext_const(a.extension, c)

"""
    ExtensionInverseEvidence{D, C}

Independent checkable evidence for `[p]⁻¹ = [u]` in `L = K[x]/(f)` obtained via
Phase 3C `extended_gcd(p, f)` (`u*p + v*f = 1`).
"""
struct ExtensionInverseEvidence{D<:CoefficientDomain, C}
    invertible::Bool
    extension_fingerprint::UInt64
    element::AlgebraicExtensionElement{D, C}
    inverse::Union{Nothing, AlgebraicExtensionElement{D, C}}
    gcd_evidence::Union{Nothing, ExtendedGCDEvidence}
    reason::String
end

"""
    ext_inv_verified(a::AlgebraicExtensionElement) -> ExtensionInverseEvidence

Computes the multiplicative inverse `a⁻¹` in `L = K[x]/(f)` via the general Phase 3C
extended Euclidean algorithm (`poly_mod_inv`), returning full Bézout evidence.
Rejects zero (and any zero-divisor in conditional extensions).
"""
function ext_inv_verified(a::AlgebraicExtensionElement{D, C})::ExtensionInverseEvidence{D, C} where {D, C}
    L = a.extension
    if iszero(a)
        return ExtensionInverseEvidence{D, C}(false, L.fingerprint, a, nothing, nothing,
            "Zero element is not invertible in $(L.name).")
    end
    res = poly_mod_inv(L.quotient_ring, a.rep)
    if !res.invertible || res.inverse === nothing
        return ExtensionInverseEvidence{D, C}(false, L.fingerprint, a, nothing, res.gcd_evidence,
            "Element $(a) is not invertible in $(L.name): $(res.reason)")
    end
    inv_el = AlgebraicExtensionElement{D, C}(L, res.inverse)
    return ExtensionInverseEvidence{D, C}(true, L.fingerprint, a, inv_el, res.gcd_evidence,
        "Verified multiplicative inverse via Bézout identity in $(L.name).")
end

"""
    verify_extension_inverse(ev::ExtensionInverseEvidence) -> NamedTuple

Independently verifies an `ExtensionInverseEvidence`:
1. Element is non-zero and bound to `ev.extension_fingerprint`.
2. `gcd_evidence` passes `verify_gcd_evidence` with `gcd == 1` and right argument `== L.modulus`.
3. `ev.inverse.rep` has degree `< deg(L.modulus)`.
4. `ev.element * ev.inverse == ext_one(L)` and `ev.inverse * ev.element == ext_one(L)`.
"""
function verify_extension_inverse(ev::ExtensionInverseEvidence{D, C}) where {D, C}
    L = ev.element.extension
    checks = Dict{Symbol, Bool}()
    checks[:extension_binding] = (L.fingerprint == ev.extension_fingerprint)
    checks[:nonzero_input] = !iszero(ev.element)
    if !ev.invertible || ev.inverse === nothing || ev.gcd_evidence === nothing
        return (verified = false, checks = checks, reason = "Evidence reports non-invertible: $(ev.reason)")
    end
    checks[:inverse_extension_binding] = (ev.inverse.extension.fingerprint == L.fingerprint)
    checks[:canonical_degree] = (poly_iszero(ev.inverse.rep) || poly_degree(ev.inverse.rep) < L.degree)
    checks[:modulus_match] = (ev.gcd_evidence.b == L.modulus && ev.gcd_evidence.a == ev.element.rep)
    gchk = verify_gcd_evidence(ev.gcd_evidence)
    checks[:bezout_gcd_verified] = gchk.verified && (ev.gcd_evidence.gcd_val == poly_one(L.poly_ring))
    one_L = ext_one(L)
    checks[:right_inverse] = (ev.element * ev.inverse == one_L)
    checks[:left_inverse] = (ev.inverse * ev.element == one_L)
    ok = all(values(checks))
    return (verified = ok, checks = checks,
            reason = ok ? "Independently verified Bézout inverse in $(L.name)." :
                          "Inverse verification failed: $(checks)")
end

function Base.inv(a::AlgebraicExtensionElement{D, C})::AlgebraicExtensionElement{D, C} where {D, C}
    ev = ext_inv_verified(a)
    ev.invertible || throw(DomainError(a, ev.reason))
    return ev.inverse
end

Base.:/(a::AlgebraicExtensionElement, b::AlgebraicExtensionElement) = a * inv(b)
Base.:/(a::AlgebraicExtensionElement, c::Union{Integer, Rational}) = a * inv(ext_const(a.extension, c))
Base.:/(c::Union{Integer, Rational}, a::AlgebraicExtensionElement) = ext_const(a.extension, c) * inv(a)

function Base.:^(a::AlgebraicExtensionElement{D, C}, n::Integer)::AlgebraicExtensionElement{D, C} where {D, C}
    L = a.extension
    if n == 0
        return ext_one(L)
    elseif n < 0
        return inv(a)^(-BigInt(n))
    end
    res = ext_one(L)
    base = a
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

Base.literal_pow(::typeof(^), a::AlgebraicExtensionElement, ::Val{n}) where {n} = a^n

function Base.show(io::IO, a::AlgebraicExtensionElement)
    if iszero(a)
        print(io, "0")
        return
    end
    L = a.extension
    d = L.base_domain
    g = L.generator_display
    parts = String[]
    for k in (length(a.rep.coeffs) - 1):-1:0
        c = a.rep.coeffs[k + 1]
        coeff_iszero(d, c) && continue
        cs = coeff_format(d, c)
        if k == 0
            push!(parts, cs)
        else
            gpart = k == 1 ? g : "$(g)^$(k)"
            if coeff_equal(d, c, coeff_one(d))
                push!(parts, gpart)
            elseif coeff_equal(d, c, coeff_neg(d, coeff_one(d)))
                push!(parts, "-$(gpart)")
            else
                push!(parts, "($(cs))*$(gpart)")
            end
        end
    end
    print(io, join(parts, " + "))
end

# ---------------------------------------------------------------------------
# 5. Independent Extension Verification & Finite Enumeration with Budget
# ---------------------------------------------------------------------------

"""
    verify_extension(L::AlgebraicExtension) -> NamedTuple

Independently verifies an `AlgebraicExtension` `L = K[x]/(f)`:
1. Base domain is a field.
2. Modulus is monic of degree `L.degree >= 1`.
3. Irreducibility evidence passes independent re-verification (if `:VERIFIED_FIELD_EXTENSION`).
4. Generator `α = [x]` satisfies `f(α) == 0` in `L`.
5. Characteristic matches `K`, and finite order equals `|K|^n` if finite.
"""
function verify_extension(L::AlgebraicExtension{D, C}) where {D, C}
    checks = Dict{Symbol, Bool}()
    checks[:base_is_field] = coeff_is_field(L.base_domain)
    checks[:modulus_monic] = poly_is_monic(L.modulus)
    checks[:degree_match] = (poly_degree(L.modulus) == L.degree && L.degree >= 1)
    checks[:trivial_flag_accurate] = (L.is_trivial_degree_one == (L.degree == 1))
    checks[:characteristic_match] = (L.characteristic == coeff_characteristic(L.base_domain))
    if L.is_finite
        checks[:order_exact] = (coeff_is_finite(L.base_domain) && L.order == coeff_order(L.base_domain)^L.degree)
    else
        checks[:order_exact] = (!coeff_is_finite(L.base_domain) && L.order === nothing)
    end
    if L.qualification == :VERIFIED_FIELD_EXTENSION
        ir_chk = verify_irreducibility_evidence(L.irreducibility_evidence)
        checks[:irreducibility_verified] = ir_chk.verified && L.is_field_verified
    else
        checks[:irreducibility_verified] = !L.is_field_verified
    end

    # Check f(α) == 0 via polynomial evaluation in L
    alpha = extension_generator(L)
    f_at_alpha = poly_eval_algebra(
        L.modulus,
        (u, v) -> u + v,
        (u, v) -> u * v,
        ext_zero(L),
        ext_one(L),
        c -> ext_const(L, c),
        alpha
    )
    checks[:generator_satisfies_modulus] = iszero(f_at_alpha)

    ok = all(values(checks))
    return (verified = ok, is_field_verified = (ok && L.is_field_verified),
            checks = checks,
            reason = ok ? "Independently verified algebraic extension $(L.name) (deg=$(L.degree), qual=$(L.qualification))." :
                          "Extension verification failed: $(checks)")
end

"""
    enumerate_extension_elements(L::AlgebraicExtension; max_elements=4096) -> NamedTuple

Enumerates all `|K|^n` elements of a finite `AlgebraicExtension` `L` via power-basis
coordinate combinations, strictly respecting `max_elements` so huge finite fields
NEVER trigger runaway memory allocation.
Returns `(status, elements, order, reason)` where `status` is `:COMPLETE`,
`:RESOURCE_LIMIT`, or `:UNSUPPORTED` (infinite field).
"""
function enumerate_extension_elements(
        L::AlgebraicExtension{D, C};
        max_elements::Int = 4096) where {D, C}
    if !L.is_finite
        return (status = :UNSUPPORTED, elements = AlgebraicExtensionElement{D, C}[],
                order = nothing, reason = "Extension $(L.name) is infinite; complete enumeration is impossible.")
    end
    ord = L.order
    if ord > BigInt(max_elements)
        return (status = :RESOURCE_LIMIT, elements = AlgebraicExtensionElement{D, C}[],
                order = ord,
                reason = "Extension $(L.name) has exact order $(ord) > max_elements=$(max_elements); refusing to allocate all elements.")
    end
    base_elems = coeff_elements(L.base_domain)
    if base_elems === nothing
        return (status = :RESOURCE_LIMIT, elements = AlgebraicExtensionElement{D, C}[],
                order = ord, reason = "Base domain $(coeff_domain_name(L.base_domain)) did not supply element enumeration within budget.")
    end
    n = L.degree
    out = AlgebraicExtensionElement{D, C}[]
    sizehint!(out, Int(ord))
    buf = Vector{C}(undef, n)

    function _rec(pos::Int)
        if pos > n
            push!(out, ext_element(L, buf))
            return
        end
        for c in base_elems
            buf[pos] = c
            _rec(pos + 1)
        end
    end
    _rec(1)
    return (status = :COMPLETE, elements = out, order = ord,
            reason = "Enumerated all $(length(out)) elements of finite extension $(L.name).")
end

# ---------------------------------------------------------------------------
# 6. AlgebraicExtensionDomain <: CoefficientDomain (Full Engine Bridge)
# ---------------------------------------------------------------------------

"""
    AlgebraicExtensionDomain{D<:CoefficientDomain, C} <: CoefficientDomain

Adapts any verified `AlgebraicExtension{D, C}` to `CoefficientDomain`, automatically
granting full access to:
- Phase 3C polynomial rings `L[y]`, division, extended GCD, factorization, rational functions `L(y)`
- Phase 3D recursive field extensions `L[y]/(g)` and extension towers
- GEN4B noncommutative algebras `L⟨X⟩` and certified rewriting
- GEN4C exact linear solving (`solve_exact_linear_system`)
- GEN4D matrix polynomials, traces, determinants, inverses, and exact eigenspaces

Refuses to wrap unverified / conditional extensions!
"""
struct AlgebraicExtensionDomain{D<:CoefficientDomain, C} <: CoefficientDomain
    extension::AlgebraicExtension{D, C}
    max_enum_budget::Int
    name::String

    function AlgebraicExtensionDomain(
            L::AlgebraicExtension{D, C};
            max_enum_budget::Int = 4096,
            name::Union{Nothing, String} = nothing) where {D<:CoefficientDomain, C}
        L.is_field_verified && L.qualification == :VERIFIED_FIELD_EXTENSION ||
            throw(ArgumentError("AlgebraicExtensionDomain requires a verified field extension; '$(L.name)' has qualification $(L.qualification)."))
        vchk = verify_extension(L)
        vchk.verified && vchk.is_field_verified ||
            throw(ArgumentError("Extension '$(L.name)' failed independent verification: $(vchk.reason)"))
        dname = name === nothing ? L.name : name
        return new{D, C}(L, max_enum_budget, dname)
    end
end

Base.:(==)(a::AlgebraicExtensionDomain, b::AlgebraicExtensionDomain)::Bool =
    a.extension.fingerprint == b.extension.fingerprint
Base.hash(a::AlgebraicExtensionDomain, h::UInt) =
    hash((:AlgebraicExtensionDomain, a.extension.fingerprint), h)

coeff_type(::AlgebraicExtensionDomain{D, C}) where {D, C} = AlgebraicExtensionElement{D, C}
coeff_characteristic(d::AlgebraicExtensionDomain) = d.extension.characteristic
coeff_is_field(::AlgebraicExtensionDomain) = true
coeff_is_commutative(::AlgebraicExtensionDomain) = true
coeff_is_unital(::AlgebraicExtensionDomain) = true
coeff_is_integral_domain(::AlgebraicExtensionDomain) = true
coeff_is_finite(d::AlgebraicExtensionDomain) = d.extension.is_finite
coeff_order(d::AlgebraicExtensionDomain) = d.extension.order
coeff_domain_name(d::AlgebraicExtensionDomain) = d.name

function coeff_elements(d::AlgebraicExtensionDomain)
    d.extension.is_finite || return nothing
    res = enumerate_extension_elements(d.extension; max_elements=d.max_enum_budget)
    return res.status == :COMPLETE ? res.elements : nothing
end

coeff_zero(d::AlgebraicExtensionDomain) = ext_zero(d.extension)
coeff_one(d::AlgebraicExtensionDomain) = ext_one(d.extension)
coeff_from_int(d::AlgebraicExtensionDomain, n::Integer) = ext_const(d.extension, coeff_from_int(d.extension.base_domain, n))

function coeff_coerce(d::AlgebraicExtensionDomain{D, C}, c)::AlgebraicExtensionElement{D, C} where {D, C}
    if c isa AbstractFloat
        throw(ArgumentError("Silent floating-point coercion ($(repr(c))) into exact extension domain '$(d.name)' is prohibited."))
    elseif c isa AlgebraicExtensionElement{D, C}
        c.extension.fingerprint == d.extension.fingerprint ||
            throw(ArgumentError("Element belongs to extension '$(c.extension.name)', not '$(d.name)'."))
        return c
    elseif c isa AlgebraicExtensionElement
        throw(ArgumentError("Element belongs to distinct extension '$(c.extension.name)', not '$(d.name)'."))
    elseif coeff_is_valid(d.extension.base_domain, c)
        return ext_const(d.extension, c)
    elseif c isa Integer
        return coeff_from_int(d, c)
    elseif c isa Rational && d.extension.base_domain isa RationalDomain
        return ext_const(d.extension, Rational{BigInt}(c))
    else
        # Try base domain coercion (e.g. recursive tower coercion) if base domain accepts it
        try
            bc = coeff_coerce(d.extension.base_domain, c)
            return ext_const(d.extension, bc)
        catch
            throw(ArgumentError("Cannot coerce $(repr(c)) into $(d.name)."))
        end
    end
end

coeff_add(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C} = a + b
coeff_sub(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C} = a - b
coeff_neg(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}) where {D, C} = -a
coeff_mul(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C} = a * b
coeff_iszero(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}) where {D, C} = iszero(a)
coeff_equal(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}, b::AlgebraicExtensionElement{D, C}) where {D, C} = (a == b)
coeff_isunit(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}) where {D, C} = !iszero(a)
coeff_inv(::AlgebraicExtensionDomain{D, C}, a::AlgebraicExtensionElement{D, C}) where {D, C} = inv(a)
coeff_is_valid(d::AlgebraicExtensionDomain{D, C}, x) where {D, C} =
    (x isa AlgebraicExtensionElement{D, C} && x.extension.fingerprint == d.extension.fingerprint)
coeff_format(::AlgebraicExtensionDomain, a::AlgebraicExtensionElement) = string(a)

"""
    effective_coefficient_domain(L::AlgebraicExtension; max_enum_budget=4096, name=nothing) -> AlgebraicExtensionDomain

Constructs a verified `AlgebraicExtensionDomain <: CoefficientDomain` for `L`.
"""
effective_coefficient_domain(
        L::AlgebraicExtension;
        max_enum_budget::Int = 4096,
        name::Union{Nothing, String} = nothing) =
    AlgebraicExtensionDomain(L; max_enum_budget=max_enum_budget, name=name)
