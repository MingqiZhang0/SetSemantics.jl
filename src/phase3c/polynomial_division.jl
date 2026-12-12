# Algebra Phase 3C — Property-Driven Polynomial Division & Pseudo-Division
#
# Mathematical contracts:
# - Ordinary polynomial division `f = q * g + r` (with `r == 0` or `deg(r) < deg(g)`)
#   is valid over ANY commutative unital ring `R` whenever `lc(g)` is a unit in `R`
#   (which includes all nonzero `g` when `R` is a field, AND all monic `g` over `ℤ`,
#   `ℤ/4ℤ`, or any commutative unital ring!).
# - When `lc(g)` is NOT a unit in `R` (e.g., dividing `x` by `2x` in `ℤ[x]`), ordinary
#   long division is strictly refused (`:UNSUPPORTED`) — NEVER silently promoting `ℤ` to `ℚ`.
# - Pseudo-division `lc(g)^k * f = q * g + r` (with `r == 0` or `deg(r) < deg(g)`)
#   is strictly distinguished from ordinary division via its own evidence type
#   `PseudoDivisionEvidence` recording the scaling factor `lc(g)^k` and exponent `k`.
# - Every division result is independently verifiable (`verify_polynomial_division`,
#   `verify_pseudo_division`) without trusting the solver's status flag.

# ---------------------------------------------------------------------------
# 1. Ordinary Polynomial Division Evidence & Algorithm
# ---------------------------------------------------------------------------

"""
    PolynomialDivisionEvidence{D<:CoefficientDomain, C}

Independent checkable evidence for ordinary polynomial division `f = q * g + r`
in `R[x]` with `r == 0` or `deg(r) < deg(g)`.
"""
struct PolynomialDivisionEvidence{D<:CoefficientDomain, C}
    status::Symbol   # :VERIFIED, :INVALID_INPUT, :UNSUPPORTED, :RESOURCE_LIMIT
    ring_fingerprint::UInt64
    domain_name::String
    dividend::UnivariatePolynomial{D, C}
    divisor::UnivariatePolynomial{D, C}
    quotient::Union{Nothing, UnivariatePolynomial{D, C}}
    remainder::Union{Nothing, UnivariatePolynomial{D, C}}
    lc_divisor_inv::Union{Nothing, C}
    uniqueness_condition::String
    steps::Int
    reason::String
end

"""
    poly_divrem_verified(f::UnivariatePolynomial{D, C}, g::UnivariatePolynomial{D, C};
                         max_steps=100_000) -> PolynomialDivisionEvidence{D, C}

Property-driven polynomial long division `f = q * g + r` in `R[x]`.
Requires ONLY:
1. `f` and `g` belong to the same `UnivariatePolynomialRing`.
2. `g != 0`.
3. `lc(g)` is a unit in `R` (`coeff_isunit(R.domain, lc(g))`).
"""
function poly_divrem_verified(
        f::UnivariatePolynomial{D, C},
        g::UnivariatePolynomial{D, C};
        max_steps::Int = 100_000)::PolynomialDivisionEvidence{D, C} where {D, C}
    _check_same_poly_ring(f, g)
    R = f.ring
    d = R.domain
    dname = coeff_domain_name(d)

    if poly_iszero(g)
        return PolynomialDivisionEvidence{D, C}(
            :INVALID_INPUT, R.fingerprint, dname, f, g, nothing, nothing, nothing,
            "division by zero polynomial is undefined", 0,
            "Cannot divide by zero polynomial in $(R.name).")
    end

    lc_g = poly_leading_coeff(g)
    if !coeff_isunit(d, lc_g)
        return PolynomialDivisionEvidence{D, C}(
            :UNSUPPORTED, R.fingerprint, dname, f, g, nothing, nothing, nothing,
            "ordinary division requires invertible lc(g) in $(dname)", 0,
            "Leading coefficient $(coeff_format(d, lc_g)) of divisor is not a unit in $(dname); ordinary polynomial division is not applicable (consider pseudo-division over integral domains).")
    end

    lc_inv = coeff_inv(d, lc_g)
    dq = poly_degree(g)
    rem = copy(f.coeffs)

    uniq_cond = if coeff_is_field(d)
        "unique in $(R.name) because $(dname) is a field (every nonzero leading coeff is a unit)"
    elseif coeff_is_integral_domain(d)
        "unique in $(R.name) because $(dname) is an integral domain and lc(g) is a unit"
    else
        "unique in $(R.name) because lc(g) is a unit (non-zero-divisor) in commutative unital ring $(dname)"
    end

    if length(rem) - 1 < dq
        return PolynomialDivisionEvidence{D, C}(
            :VERIFIED, R.fingerprint, dname, f, g, poly_zero(R), f, lc_inv,
            uniq_cond, 0, "deg(f) < deg(g): quotient is 0, remainder is f.")
    end

    quot = C[coeff_zero(d) for _ in 1:(length(rem) - dq)]
    steps = 0
    while !isempty(rem) && (length(rem) - 1 >= dq)
        steps += 1
        if steps > max_steps
            return PolynomialDivisionEvidence{D, C}(
                :RESOURCE_LIMIT, R.fingerprint, dname, f, g, nothing, nothing, lc_inv,
                uniq_cond, steps, "Polynomial division exceeded max_steps=$(max_steps).")
        end
        shift = length(rem) - 1 - dq
        factor = coeff_mul(d, rem[end], lc_inv)
        quot[shift + 1] = factor
        for j in 0:dq
            rem[shift + j + 1] = coeff_sub(d, rem[shift + j + 1], coeff_mul(d, factor, g.coeffs[j + 1]))
        end
        while !isempty(rem) && coeff_iszero(d, rem[end])
            pop!(rem)
        end
    end

    q_poly = UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(d, quot))
    r_poly = UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(d, rem))
    return PolynomialDivisionEvidence{D, C}(
        :VERIFIED, R.fingerprint, dname, f, g, q_poly, r_poly, lc_inv,
        uniq_cond, steps, "Polynomial division completed in $(steps) step(s).")
end

"""
    verify_polynomial_division(ev::PolynomialDivisionEvidence) -> NamedTuple

Independently verifies a `PolynomialDivisionEvidence` without trusting `ev.status`:
1. Ring fingerprint matches dividend, divisor, quotient, remainder.
2. Divisor is nonzero and `lc(g) * lc_divisor_inv == 1`.
3. `f == q * g + r` in `R[x]`.
4. `r == 0` or `deg(r) < deg(g)`.
"""
function verify_polynomial_division(ev::PolynomialDivisionEvidence)
    if ev.quotient === nothing || ev.remainder === nothing || ev.lc_divisor_inv === nothing
        return (verified = false,
                checks = Dict{Symbol, Bool}(:has_outputs => false),
                reason = "Division evidence has no quotient/remainder (status=$(ev.status)).")
    end
    f, g, q, r = ev.dividend, ev.divisor, ev.quotient, ev.remainder
    R = f.ring
    d = R.domain
    checks = Dict{Symbol, Bool}()
    checks[:ring_binding] = (R.fingerprint == ev.ring_fingerprint &&
                             g.ring.fingerprint == ev.ring_fingerprint &&
                             q.ring.fingerprint == ev.ring_fingerprint &&
                             r.ring.fingerprint == ev.ring_fingerprint)
    checks[:divisor_nonzero] = !poly_iszero(g)
    checks[:lc_unit_inverse] = checks[:divisor_nonzero] &&
        coeff_equal(d, coeff_mul(d, poly_leading_coeff(g), ev.lc_divisor_inv), coeff_one(d))
    reconstructed = poly_add(poly_mul(q, g), r)
    checks[:equation_holds] = (reconstructed == f)
    checks[:remainder_degree_valid] = poly_iszero(r) || (poly_degree(r) < poly_degree(g))
    ok = all(values(checks))
    return (verified = ok,
            checks = checks,
            reason = ok ? "Independently verified f = q*g + r with deg(r) < deg(g)." :
                          "Polynomial division verification failed: $(checks)")
end

"""
    poly_divrem(f::UnivariatePolynomial, g::UnivariatePolynomial) -> Tuple{UnivariatePolynomial, UnivariatePolynomial}

Convenience wrapper returning `(q, r)` from `poly_divrem_verified`, throwing on failure.
"""
function poly_divrem(f::UnivariatePolynomial{D, C}, g::UnivariatePolynomial{D, C}) where {D, C}
    ev = poly_divrem_verified(f, g)
    if ev.status == :INVALID_INPUT
        throw(DivideError())
    elseif ev.status != :VERIFIED
        throw(DomainError(g, ev.reason))
    end
    return (ev.quotient, ev.remainder)
end

function poly_divides(g::UnivariatePolynomial{D, C}, f::UnivariatePolynomial{D, C})::Bool where {D, C}
    _check_same_poly_ring(g, f)
    poly_iszero(g) && return poly_iszero(f)
    ev = poly_divrem_verified(f, g)
    ev.status == :VERIFIED || return false
    return poly_iszero(ev.remainder)
end

# ---------------------------------------------------------------------------
# 2. Pseudo-Division over Integral Domains (e.g. ℤ[x])
# ---------------------------------------------------------------------------

"""
    PseudoDivisionEvidence{D<:CoefficientDomain, C}

Independent checkable evidence for polynomial pseudo-division in `R[x]`:
    `lc(g)^k * f = q * g + r`
with `r == 0` or `deg(r) < deg(g)`.
Strictly distinct from `PolynomialDivisionEvidence` — `q, r` are NOT ordinary
quotient and remainder unless `lc(g)^k == 1`.
"""
struct PseudoDivisionEvidence{D<:CoefficientDomain, C}
    status::Symbol   # :VERIFIED, :INVALID_INPUT, :UNSUPPORTED, :RESOURCE_LIMIT
    ring_fingerprint::UInt64
    domain_name::String
    dividend::UnivariatePolynomial{D, C}
    divisor::UnivariatePolynomial{D, C}
    pseudo_quotient::Union{Nothing, UnivariatePolynomial{D, C}}
    pseudo_remainder::Union{Nothing, UnivariatePolynomial{D, C}}
    scaling_factor::Union{Nothing, C}   # lc(g)^k
    scaling_exponent::Int               # k >= 0
    steps::Int
    reason::String
end

"""
    poly_pseudo_divrem(f::UnivariatePolynomial{D, C}, g::UnivariatePolynomial{D, C};
                       max_steps=100_000) -> PseudoDivisionEvidence{D, C}

Computes pseudo-division `lc(g)^k * f = q * g + r` with `r == 0` or `deg(r) < deg(g)`
over any commutative unital integral domain `R` (e.g. `ℤ[x]`).
"""
function poly_pseudo_divrem(
        f::UnivariatePolynomial{D, C},
        g::UnivariatePolynomial{D, C};
        max_steps::Int = 100_000)::PseudoDivisionEvidence{D, C} where {D, C}
    _check_same_poly_ring(f, g)
    R = f.ring
    d = R.domain
    dname = coeff_domain_name(d)

    if !coeff_is_integral_domain(d)
        return PseudoDivisionEvidence{D, C}(
            :UNSUPPORTED, R.fingerprint, dname, f, g, nothing, nothing, nothing, 0, 0,
            "Pseudo-division requires an integral domain; '$(dname)' is not a verified integral domain.")
    end
    if poly_iszero(g)
        return PseudoDivisionEvidence{D, C}(
            :INVALID_INPUT, R.fingerprint, dname, f, g, nothing, nothing, nothing, 0, 0,
            "Cannot pseudo-divide by zero polynomial in $(R.name).")
    end

    df = poly_degree(f)
    dg = poly_degree(g)
    if poly_iszero(f) || df < dg
        return PseudoDivisionEvidence{D, C}(
            :VERIFIED, R.fingerprint, dname, f, g, poly_zero(R), f, coeff_one(d), 0, 0,
            "deg(f) < deg(g): scaling exponent k=0, pseudo-quotient 0, pseudo-remainder f.")
    end

    lc_g = poly_leading_coeff(g)
    rem = copy(f.coeffs)
    quot = C[coeff_zero(d) for _ in 1:(df - dg + 1)]
    scale = coeff_one(d)
    k = 0
    steps = 0

    while !isempty(rem) && (length(rem) - 1 >= dg)
        steps += 1
        if steps > max_steps
            return PseudoDivisionEvidence{D, C}(
                :RESOURCE_LIMIT, R.fingerprint, dname, f, g, nothing, nothing, nothing, k, steps,
                "Pseudo-division exceeded max_steps=$(max_steps).")
        end
        shift = length(rem) - 1 - dg
        lc_r = rem[end]
        # Scale current rem and quot by lc(g)
        for i in eachindex(rem)
            rem[i] = coeff_mul(d, rem[i], lc_g)
        end
        for i in eachindex(quot)
            quot[i] = coeff_mul(d, quot[i], lc_g)
        end
        scale = coeff_mul(d, scale, lc_g)
        k += 1

        quot[shift + 1] = coeff_add(d, quot[shift + 1], lc_r)
        for j in 0:dg
            rem[shift + j + 1] = coeff_sub(d, rem[shift + j + 1], coeff_mul(d, lc_r, g.coeffs[j + 1]))
        end
        while !isempty(rem) && coeff_iszero(d, rem[end])
            pop!(rem)
        end
    end

    q_poly = UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(d, quot))
    r_poly = UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(d, rem))
    return PseudoDivisionEvidence{D, C}(
        :VERIFIED, R.fingerprint, dname, f, g, q_poly, r_poly, scale, k, steps,
        "Pseudo-division completed: lc(g)^$(k) * f = q * g + r in $(steps) step(s).")
end

"""
    verify_pseudo_division(ev::PseudoDivisionEvidence) -> NamedTuple

Independently verifies `lc(g)^k * f == q * g + r` and `(r == 0 || deg(r) < deg(g))`.
"""
function verify_pseudo_division(ev::PseudoDivisionEvidence)
    if ev.pseudo_quotient === nothing || ev.pseudo_remainder === nothing || ev.scaling_factor === nothing
        return (verified = false,
                checks = Dict{Symbol, Bool}(:has_outputs => false),
                reason = "Pseudo-division evidence has no outputs (status=$(ev.status)).")
    end
    f, g, q, r = ev.dividend, ev.divisor, ev.pseudo_quotient, ev.pseudo_remainder
    R = f.ring
    d = R.domain
    checks = Dict{Symbol, Bool}()
    checks[:ring_binding] = (R.fingerprint == ev.ring_fingerprint &&
                             g.ring.fingerprint == ev.ring_fingerprint &&
                             q.ring.fingerprint == ev.ring_fingerprint &&
                             r.ring.fingerprint == ev.ring_fingerprint)
    checks[:divisor_nonzero] = !poly_iszero(g)
    # Independently recompute lc(g)^k
    lc_g = poly_leading_coeff(g)
    expected_scale = coeff_one(d)
    for _ in 1:ev.scaling_exponent
        expected_scale = coeff_mul(d, expected_scale, lc_g)
    end
    checks[:scaling_factor_matches] = coeff_equal(d, expected_scale, ev.scaling_factor)
    lhs = poly_smul(ev.scaling_factor, f)
    rhs = poly_add(poly_mul(q, g), r)
    checks[:pseudo_equation_holds] = (lhs == rhs)
    checks[:remainder_degree_valid] = poly_iszero(r) || (poly_degree(r) < poly_degree(g))
    ok = all(values(checks))
    return (verified = ok,
            checks = checks,
            reason = ok ? "Independently verified lc(g)^$(ev.scaling_exponent)*f = q*g + r with deg(r) < deg(g)." :
                          "Pseudo-division verification failed: $(checks)")
end
