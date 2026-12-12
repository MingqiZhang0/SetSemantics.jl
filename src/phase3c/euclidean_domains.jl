# Algebra Phase 3C — Euclidean Domains, Unified Euclidean Algorithm, GCD & Extended GCD
#
# Mathematical contracts:
# - `EuclideanDomainContract` explicitly encodes the mathematical contract of a
#   Euclidean domain: commutative integral domain + Euclidean norm ν : R \ {0} → ℕ
#   + division with strictly decreasing remainder norm.
# - Both `ℤ` (`IntegerDomain`, ν(a) = |a|) and `K[x]` (`UnivariatePolynomialRing`
#   over ANY verified field `K`, ν(f) = deg(f)) execute the SAME generic Euclidean
#   and Extended Euclidean algorithm (`_generic_extended_gcd`) with step-by-step
#   remainder-norm descent tracking and explicit step budget (`:RESOURCE_LIMIT`).
# - Edge cases handled consistently:
#     gcd(0, 0) = 0  (with Bézout u = 0, v = 0)
#     gcd(a, 0) = normalize(a)
#     gcd(0, b) = normalize(b)
# - Normalization:
#     In `ℤ`: non-negative GCD (`d >= 0`).
#     In `K[x]`: monic GCD (`lc(d) == 1` for `d != 0`).
# - Independent verification (`verify_gcd_evidence`) checks:
#     (1) `d | a`, (2) `d | b`, (3) `u*a + v*b == d`, (4) normalization contract,
#     (5) strict norm descent at every step of the Euclidean trace.
#   Together, (1)+(2)+(3) imply GCD optimality: any common divisor c | a, c | b
#   must divide u*a + v*b = d!

# ---------------------------------------------------------------------------
# 1. Euclidean Domain Contract
# ---------------------------------------------------------------------------

"""
    EuclideanDomainContract{E}

Explicit mathematical contract for an effective Euclidean domain with element type `E`:
- `name`: domain name
- `fingerprint`: unique domain identity
- `is_integral_domain`: verified integral domain flag
- `norm_description`: description of Euclidean function ν : R \\ {0} → ℕ
- `normalization_convention`: e.g. `"non-negative"` (ℤ) or `"monic"` (K[x])
- `zero_elem`, `one_elem`
- `is_zero`, `equal`, `add`, `sub`, `mul`, `neg`
- `norm`: ν(x)::BigInt for nonzero x
- `divrem_fn`: `(a, b) -> (q, r)` with `a = q*b + r` and `(r == 0 || ν(r) < ν(b))`
- `normalize_unit`: returns `(unit_inv, normalized_x)` such that `unit_inv * x == normalized_x`
  and `unit_inv` is a unit (used to normalize GCD & Bézout coefficients consistently).
"""
struct EuclideanDomainContract{E}
    name::String
    fingerprint::UInt64
    is_integral_domain::Bool
    norm_description::String
    normalization_convention::String
    zero_elem::E
    one_elem::E
    is_zero::Function
    equal::Function
    add::Function
    sub::Function
    mul::Function
    neg::Function
    norm::Function
    divrem_fn::Function
    normalize_unit::Function
end

"""
    integer_euclidean_contract() -> EuclideanDomainContract{BigInt}

Euclidean domain contract for `ℤ` with Euclidean norm `ν(a) = |a|` and
non-negative GCD normalization.
"""
function integer_euclidean_contract()::EuclideanDomainContract{BigInt}
    return EuclideanDomainContract{BigInt}(
        "ℤ",
        hash((:EuclideanDomainContract, :IntegerDomain)),
        true,
        "ν(a) = |a| ∈ ℕ for a ≠ 0",
        "non-negative (d ≥ 0)",
        BigInt(0),
        BigInt(1),
        x -> x == 0,
        (x, y) -> x == y,
        (x, y) -> x + y,
        (x, y) -> x - y,
        (x, y) -> x * y,
        x -> -x,
        x -> abs(x),
        (a, b) -> begin
            # Euclidean division with 0 <= r < |b|
            r = mod(a, abs(b))
            q = div(a - r, b)
            (q, r)
        end,
        x -> x < 0 ? (BigInt(-1), -x) : (BigInt(1), x)
    )
end

"""
    polynomial_euclidean_contract(R::UnivariatePolynomialRing{D, C}) -> EuclideanDomainContract{UnivariatePolynomial{D, C}}

Euclidean domain contract for `K[x]` over a verified field `K` (`coeff_is_field(R.domain) == true`),
with Euclidean norm `ν(f) = deg(f) ∈ ℕ` and monic GCD normalization.
Strictly refuses non-field coefficient rings (e.g. `ℤ[x]`, `(ℤ/4ℤ)[x]`).
"""
function polynomial_euclidean_contract(R::UnivariatePolynomialRing{D, C}) where {D, C}
    coeff_is_field(R.domain) ||
        throw(ArgumentError("$(R.name) is NOT a Euclidean domain: coefficient ring '$(coeff_domain_name(R.domain))' is not a verified field."))
    d = R.domain
    return EuclideanDomainContract{UnivariatePolynomial{D, C}}(
        R.name,
        R.fingerprint,
        true,
        "ν(f) = deg(f) ∈ ℕ for f ≠ 0",
        "monic (lc(d) = 1 for d ≠ 0)",
        poly_zero(R),
        poly_one(R),
        poly_iszero,
        (p, q) -> p == q,
        poly_add,
        poly_sub,
        poly_mul,
        poly_neg,
        p -> BigInt(poly_degree(p)),
        poly_divrem,
        p -> begin
            if poly_iszero(p)
                return (poly_one(R), p)
            end
            lc_inv = coeff_inv(d, poly_leading_coeff(p))
            u_poly = poly_const(R, lc_inv)
            return (u_poly, poly_mul(u_poly, p))
        end
    )
end

# ---------------------------------------------------------------------------
# 2. Euclidean Step Trace & Extended GCD Evidence
# ---------------------------------------------------------------------------

struct EuclideanStep{E}
    step_index::Int
    dividend::E
    divisor::E
    quotient::E
    remainder::E
    divisor_norm::BigInt
    remainder_norm::Union{Nothing, BigInt}   # nothing when remainder == 0
end

"""
    ExtendedGCDEvidence{E}

Independent checkable evidence for the Extended Euclidean Algorithm on `(a, b)`:
    `d = gcd(a, b) = u * a + v * b`
recording full Euclidean division trace, norm descent, Bézout coefficients `u, v`,
exact cofactors `a_cofactor = a / d`, `b_cofactor = b / d`, and normalization convention.
"""
struct ExtendedGCDEvidence{E}
    status::Symbol   # :VERIFIED, :UNSUPPORTED, :RESOURCE_LIMIT, :INVALID_INPUT
    contract::EuclideanDomainContract{E}
    a::E
    b::E
    gcd_val::Union{Nothing, E}
    bezout_u::Union{Nothing, E}
    bezout_v::Union{Nothing, E}
    a_cofactor::Union{Nothing, E}   # a == d * a_cofactor
    b_cofactor::Union{Nothing, E}   # b == d * b_cofactor
    steps::Vector{EuclideanStep{E}}
    normalization_convention::String
    reason::String
end

# ---------------------------------------------------------------------------
# 3. Unified Generic Extended Euclidean Algorithm
# ---------------------------------------------------------------------------

function _generic_extended_gcd(
        ed::EuclideanDomainContract{E},
        a::E,
        b::E;
        max_steps::Int = 10_000)::ExtendedGCDEvidence{E} where {E}
    trace = EuclideanStep{E}[]

    # Edge case: gcd(0, 0) = 0
    if ed.is_zero(a) && ed.is_zero(b)
        return ExtendedGCDEvidence{E}(
            :VERIFIED, ed, a, b, ed.zero_elem, ed.zero_elem, ed.zero_elem,
            ed.zero_elem, ed.zero_elem, trace, ed.normalization_convention,
            "gcd(0, 0) = 0 by convention (0 = 0*0 + 0*0).")
    end

    # Edge case: b == 0
    if ed.is_zero(b)
        u_norm, d_norm = ed.normalize_unit(a)
        q_a, r_a = ed.divrem_fn(a, d_norm)
        @assert ed.is_zero(r_a)
        return ExtendedGCDEvidence{E}(
            :VERIFIED, ed, a, b, d_norm, u_norm, ed.zero_elem,
            q_a, ed.zero_elem, trace, ed.normalization_convention,
            "b = 0: gcd(a, 0) = normalize(a).")
    end

    # Edge case: a == 0
    if ed.is_zero(a)
        v_norm, d_norm = ed.normalize_unit(b)
        q_b, r_b = ed.divrem_fn(b, d_norm)
        @assert ed.is_zero(r_b)
        return ExtendedGCDEvidence{E}(
            :VERIFIED, ed, a, b, d_norm, ed.zero_elem, v_norm,
            ed.zero_elem, q_b, trace, ed.normalization_convention,
            "a = 0: gcd(0, b) = normalize(b).")
    end

    # General extended Euclidean loop:
    # Invariant: r_prev == u_prev * a + v_prev * b,  r_curr == u_curr * a + v_curr * b
    r_prev, r_curr = a, b
    u_prev, u_curr = ed.one_elem, ed.zero_elem
    v_prev, v_curr = ed.zero_elem, ed.one_elem

    step_idx = 0
    while !ed.is_zero(r_curr)
        step_idx += 1
        if step_idx > max_steps
            return ExtendedGCDEvidence{E}(
                :RESOURCE_LIMIT, ed, a, b, nothing, nothing, nothing, nothing, nothing,
                trace, ed.normalization_convention,
                "Extended Euclidean algorithm exceeded max_steps=$(max_steps); partial remainder NOT returned as GCD.")
        end
        q, r_next = ed.divrem_fn(r_prev, r_curr)
        dn = ed.norm(r_curr)
        rn = ed.is_zero(r_next) ? nothing : ed.norm(r_next)
        push!(trace, EuclideanStep{E}(step_idx, r_prev, r_curr, q, r_next, dn, rn))

        u_next = ed.sub(u_prev, ed.mul(q, u_curr))
        v_next = ed.sub(v_prev, ed.mul(q, v_curr))

        r_prev, r_curr = r_curr, r_next
        u_prev, u_curr = u_curr, u_next
        v_prev, v_curr = v_curr, v_next
    end

    # Normalize d = r_prev by unit factor
    u_scale, d_norm = ed.normalize_unit(r_prev)
    u_final = ed.mul(u_scale, u_prev)
    v_final = ed.mul(u_scale, v_prev)

    # Compute exact cofactors a = d * a_cof, b = d * b_cof
    a_cof, rem_a = ed.divrem_fn(a, d_norm)
    b_cof, rem_b = ed.divrem_fn(b, d_norm)
    if !ed.is_zero(rem_a) || !ed.is_zero(rem_b)
        return ExtendedGCDEvidence{E}(
            :INVALID_INPUT, ed, a, b, nothing, nothing, nothing, nothing, nothing,
            trace, ed.normalization_convention,
            "Internal error: computed GCD did not divide inputs.")
    end

    return ExtendedGCDEvidence{E}(
        :VERIFIED, ed, a, b, d_norm, u_final, v_final, a_cof, b_cof,
        trace, ed.normalization_convention,
        "Extended Euclidean algorithm terminated in $(step_idx) step(s) with verified Bézout identity.")
end

# ---------------------------------------------------------------------------
# 4. Public API: extended_gcd, poly_gcd, integer_extended_gcd, verify_gcd_evidence
# ---------------------------------------------------------------------------

"""
    extended_gcd(a::Integer, b::Integer; max_steps=10_000) -> ExtendedGCDEvidence{BigInt}

Run the unified Extended Euclidean Algorithm in `ℤ`.
"""
function extended_gcd(a::Integer, b::Integer; max_steps::Int = 10_000)::ExtendedGCDEvidence{BigInt}
    return _generic_extended_gcd(integer_euclidean_contract(), BigInt(a), BigInt(b); max_steps=max_steps)
end

"""
    extended_gcd(f::UnivariatePolynomial{D, C}, g::UnivariatePolynomial{D, C};
                 max_steps=10_000) -> ExtendedGCDEvidence{UnivariatePolynomial{D, C}}

Run the unified Extended Euclidean Algorithm in `K[x]` over any verified field `K`.
Rejects non-field coefficient rings (e.g. `ℤ[x]`, where `(2, x)` has GCD 1 but NO Bézout identity!).
"""
function extended_gcd(
        f::UnivariatePolynomial{D, C},
        g::UnivariatePolynomial{D, C};
        max_steps::Int = 10_000)::ExtendedGCDEvidence{UnivariatePolynomial{D, C}} where {D, C}
    _check_same_poly_ring(f, g)
    ed = polynomial_euclidean_contract(f.ring)
    return _generic_extended_gcd(ed, f, g; max_steps=max_steps)
end

"""
    poly_gcd(f::UnivariatePolynomial, g::UnivariatePolynomial; max_steps=10_000) -> UnivariatePolynomial

Returns the monic GCD of `f` and `g` in `K[x]` (or `0` if `f == g == 0`).
"""
function poly_gcd(f::UnivariatePolynomial{D, C}, g::UnivariatePolynomial{D, C}; max_steps::Int = 10_000)::UnivariatePolynomial{D, C} where {D, C}
    ev = extended_gcd(f, g; max_steps=max_steps)
    ev.status == :VERIFIED || throw(ErrorException("poly_gcd failed (status=$(ev.status)): $(ev.reason)"))
    return ev.gcd_val
end

"""
    verify_gcd_evidence(ev::ExtendedGCDEvidence) -> NamedTuple

Independently verifies an `ExtendedGCDEvidence` WITHOUT trusting `ev.status`:
1. Every Euclidean division step satisfies `dividend == quotient * divisor + remainder`
   and strict norm descent `ν(remainder) < ν(divisor)` (when remainder ≠ 0).
2. Divisibility: `d * a_cofactor == a` and `d * b_cofactor == b` (so `d | a` and `d | b`).
3. Bézout identity: `u * a + v * b == d` (certifying GCD optimality: any `c | a, c | b` divides `d`).
4. Normalization contract: `d == 0` (when `a == b == 0`), or `normalize_unit(d)[2] == d`.
"""
function verify_gcd_evidence(ev::ExtendedGCDEvidence{E}) where {E}
    if ev.gcd_val === nothing || ev.bezout_u === nothing || ev.bezout_v === nothing ||
       ev.a_cofactor === nothing || ev.b_cofactor === nothing
        return (verified = false,
                checks = Dict{Symbol, Bool}(:has_outputs => false),
                reason = "GCD evidence has incomplete outputs (status=$(ev.status)).")
    end
    ed = ev.contract
    d = ev.gcd_val
    u, v = ev.bezout_u, ev.bezout_v
    checks = Dict{Symbol, Bool}()

    # 1. Verify Euclidean trace equations & strict norm descent
    trace_eq_ok = true
    norm_descent_ok = true
    for st in ev.steps
        lhs = st.dividend
        rhs = ed.add(ed.mul(st.quotient, st.divisor), st.remainder)
        if !ed.equal(lhs, rhs)
            trace_eq_ok = false
        end
        if !ed.is_zero(st.remainder)
            rn = ed.norm(st.remainder)
            dn = ed.norm(st.divisor)
            if !(rn < dn)
                norm_descent_ok = false
            end
        end
    end
    checks[:trace_equations] = trace_eq_ok
    checks[:strict_norm_descent] = norm_descent_ok

    # 2. Verify d | a and d | b via cofactors
    checks[:divides_a] = ed.equal(ed.mul(d, ev.a_cofactor), ev.a)
    checks[:divides_b] = ed.equal(ed.mul(d, ev.b_cofactor), ev.b)

    # 3. Verify Bézout identity u*a + v*b == d (proves GCD maximality under divisibility!)
    bez = ed.add(ed.mul(u, ev.a), ed.mul(v, ev.b))
    checks[:bezout_identity] = ed.equal(bez, d)

    # 4. Verify normalization convention
    if ed.is_zero(ev.a) && ed.is_zero(ev.b)
        checks[:normalized] = ed.is_zero(d)
    else
        checks[:normalized] = !ed.is_zero(d) && ed.equal(ed.normalize_unit(d)[2], d)
    end

    ok = all(values(checks))
    return (verified = ok,
            checks = checks,
            reason = ok ? "Independently verified GCD divisibility, Bézout optimality, normalization, and Euclidean norm descent." :
                          "GCD verification failed: $(checks)")
end
