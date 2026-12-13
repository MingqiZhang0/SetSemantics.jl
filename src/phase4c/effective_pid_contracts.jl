# Algebra Phase 4C — Effective PID & Euclidean Domain Contracts
#
# Reuses Phase 3C `EuclideanDomainContract`, `_generic_extended_gcd`, `ExtendedGCDEvidence`,
# `verify_gcd_evidence`, `integer_euclidean_contract`, `polynomial_euclidean_contract`.
#
# Mathematical contracts:
# - Strictly distinguishes abstract PIDs from effective Euclidean domains with
#   executable division, norm descent, exact divisibility, unit recognition, and
#   unit inversion.
# - Units are NEVER equated with nonzero elements (e.g. in ℤ, only ±1 are units;
#   in K[x], only nonzero constant polynomials are units).
# - Rejects non-Euclidean / non-PID rings (e.g. ℤ[x], (ℤ/4ℤ)[x], zero rings) and
#   refuses silent coercion to Float64 or fraction fields.

"""
    EffectiveEuclideanDomain{E}

Unified effective mathematical contract for an executable Euclidean domain with
element type `E`, wrapping Phase 3C `EuclideanDomainContract{E}` and adding
exact unit recognition, unit inversion, element validity, and formatting.
"""
struct EffectiveEuclideanDomain{E}
    contract::EuclideanDomainContract{E}
    is_unit_fn::Function
    unit_inv_fn::Function
    is_valid_fn::Function
    coerce_fn::Function
    format_fn::Function
    has_canonical_normalization::Bool
end

Base.show(io::IO, R::EffectiveEuclideanDomain{E}) where {E} =
    print(io, "EffectiveEuclideanDomain($(R.contract.name), E=$(E))")

function _assert_same_pid(R1::EffectiveEuclideanDomain{E1}, R2::EffectiveEuclideanDomain{E2}, ctx::String) where {E1, E2}
    (E1 === E2 && R1.contract.fingerprint == R2.contract.fingerprint && R1.contract.name == R2.contract.name) ||
        throw(ArgumentError("$(ctx): scalar ring mismatch ('$(R1.contract.name)' vs '$(R2.contract.name)')."))
    return nothing
end

function _assert_valid_pid_elem(R::EffectiveEuclideanDomain{E}, x, ctx::String) where {E}
    R.is_valid_fn(x) ||
        throw(ArgumentError("$(ctx): element $(repr(x)) is not a valid element of '$(R.contract.name)'."))
    return nothing
end

"""
    effective_euclidean_domain(ed::EuclideanDomainContract{E};
        is_unit_fn, unit_inv_fn, is_valid_fn, coerce_fn, format_fn,
        has_canonical_normalization=true) -> EffectiveEuclideanDomain{E}

Construct an `EffectiveEuclideanDomain{E}` from a Phase 3C `EuclideanDomainContract{E}`.
Verifies that `0 ≠ 1` (rejecting zero rings) and `ed.is_integral_domain == true`.
"""
function effective_euclidean_domain(
        ed::EuclideanDomainContract{E};
        is_unit_fn::Function,
        unit_inv_fn::Function,
        is_valid_fn::Function = x -> x isa E,
        coerce_fn::Function = x -> x isa E ? x : throw(ArgumentError("Cannot coerce $(typeof(x)) into $(ed.name)")),
        format_fn::Function = string,
        has_canonical_normalization::Bool = true)::EffectiveEuclideanDomain{E} where {E}
    ed.is_integral_domain ||
        throw(ArgumentError("$(ed.name) is not a verified integral domain; cannot form EffectiveEuclideanDomain."))
    ed.equal(ed.zero_elem, ed.one_elem) &&
        throw(ArgumentError("$(ed.name) is a zero ring (0 == 1); not an integral domain or PID."))
    return EffectiveEuclideanDomain{E}(
        ed, is_unit_fn, unit_inv_fn, is_valid_fn, coerce_fn, format_fn, has_canonical_normalization
    )
end

"""
    integer_effective_pid() -> EffectiveEuclideanDomain{BigInt}

Effective Euclidean domain contract for `ℤ` with units `{+1, -1}` and
non-negative canonical normalization.
"""
function integer_effective_pid()::EffectiveEuclideanDomain{BigInt}
    ed = integer_euclidean_contract()
    return effective_euclidean_domain(
        ed;
        is_unit_fn = x -> (x == 1 || x == -1),
        unit_inv_fn = x -> (x == 1 || x == -1) ? x : throw(ArgumentError("$(x) is not a unit in ℤ.")),
        is_valid_fn = x -> x isa BigInt,
        coerce_fn = x -> begin
            x isa Bool && throw(ArgumentError("Bool $(x) is not an integer element of ℤ."))
            x isa Integer || throw(ArgumentError("Cannot coerce $(typeof(x)) into ℤ (exact integers only)."))
            BigInt(x)
        end,
        format_fn = string,
        has_canonical_normalization = true,
    )
end

"""
    polynomial_effective_pid(R::UnivariatePolynomialRing{D, C}) -> EffectiveEuclideanDomain{UnivariatePolynomial{D, C}}

Effective Euclidean domain contract for `K[x]` over a verified field `K`,
with units = nonzero constant polynomials and monic canonical normalization.
Refuses non-field coefficient rings (e.g. `ℤ[x]`, `(ℤ/4ℤ)[x]`).
"""
function polynomial_effective_pid(R::UnivariatePolynomialRing{D, C}) where {D, C}
    ed = polynomial_euclidean_contract(R) # enforces coeff_is_field(R.domain)
    d = R.domain
    PType = UnivariatePolynomial{D, C}
    return effective_euclidean_domain(
        ed;
        is_unit_fn = p -> !poly_iszero(p) && poly_degree(p) == 0 && coeff_isunit(d, poly_leading_coeff(p)),
        unit_inv_fn = p -> begin
            (!poly_iszero(p) && poly_degree(p) == 0 && coeff_isunit(d, poly_leading_coeff(p))) ||
                throw(ArgumentError("Polynomial $(p) is not a unit in $(R.name)."))
            poly_const(R, coeff_inv(d, poly_leading_coeff(p)))
        end,
        is_valid_fn = p -> p isa PType && p.ring.fingerprint == R.fingerprint,
        coerce_fn = p -> begin
            if p isa PType
                p.ring.fingerprint == R.fingerprint ||
                    throw(ArgumentError("Polynomial belongs to '$(p.ring.name)', not '$(R.name)'."))
                return p
            end
            # Allow coercing a scalar from K into a constant polynomial
            c = coeff_coerce(d, p)
            return poly_const(R, c)
        end,
        format_fn = string,
        has_canonical_normalization = true,
    )
end

# ---------------------------------------------------------------------------
# Basic Operations & Coercion
# ---------------------------------------------------------------------------

pid_zero(R::EffectiveEuclideanDomain{E}) where {E} = R.contract.zero_elem
pid_one(R::EffectiveEuclideanDomain{E}) where {E} = R.contract.one_elem
pid_coerce(R::EffectiveEuclideanDomain{E}, x) where {E} = R.coerce_fn(x)::E

function pid_iszero(R::EffectiveEuclideanDomain{E}, a::E)::Bool where {E}
    _assert_valid_pid_elem(R, a, "pid_iszero")
    return R.contract.is_zero(a)
end

function pid_equal(R::EffectiveEuclideanDomain{E}, a::E, b::E)::Bool where {E}
    _assert_valid_pid_elem(R, a, "pid_equal")
    _assert_valid_pid_elem(R, b, "pid_equal")
    return R.contract.equal(a, b)
end

function pid_add(R::EffectiveEuclideanDomain{E}, a::E, b::E)::E where {E}
    _assert_valid_pid_elem(R, a, "pid_add")
    _assert_valid_pid_elem(R, b, "pid_add")
    return R.contract.add(a, b)
end

function pid_sub(R::EffectiveEuclideanDomain{E}, a::E, b::E)::E where {E}
    _assert_valid_pid_elem(R, a, "pid_sub")
    _assert_valid_pid_elem(R, b, "pid_sub")
    return R.contract.sub(a, b)
end

function pid_mul(R::EffectiveEuclideanDomain{E}, a::E, b::E)::E where {E}
    _assert_valid_pid_elem(R, a, "pid_mul")
    _assert_valid_pid_elem(R, b, "pid_mul")
    return R.contract.mul(a, b)
end

function pid_neg(R::EffectiveEuclideanDomain{E}, a::E)::E where {E}
    _assert_valid_pid_elem(R, a, "pid_neg")
    return R.contract.neg(a)
end

function pid_norm(R::EffectiveEuclideanDomain{E}, a::E)::BigInt where {E}
    _assert_valid_pid_elem(R, a, "pid_norm")
    pid_iszero(R, a) && throw(ArgumentError("Euclidean norm is undefined for 0 in $(R.contract.name)."))
    return R.contract.norm(a)
end

function pid_is_unit(R::EffectiveEuclideanDomain{E}, a::E)::Bool where {E}
    _assert_valid_pid_elem(R, a, "pid_is_unit")
    return R.is_unit_fn(a)
end

function pid_unit_inv(R::EffectiveEuclideanDomain{E}, a::E)::E where {E}
    _assert_valid_pid_elem(R, a, "pid_unit_inv")
    pid_is_unit(R, a) || throw(ArgumentError("Element $(R.format_fn(a)) is not a unit in $(R.contract.name)."))
    inv_a = R.unit_inv_fn(a)
    pid_equal(R, pid_mul(R, a, inv_a), pid_one(R)) ||
        throw(ErrorException("Unit inverse contract violated for $(R.format_fn(a)) in $(R.contract.name)."))
    return inv_a
end

"""
    pid_normalize(R::EffectiveEuclideanDomain{E}, a::E) -> (unit_inv::E, normalized::E)

Returns `(u_inv, a_norm)` such that `u_inv` is a unit in `R` and `u_inv * a == a_norm`.
"""
function pid_normalize(R::EffectiveEuclideanDomain{E}, a::E) where {E}
    _assert_valid_pid_elem(R, a, "pid_normalize")
    if pid_iszero(R, a)
        return (pid_one(R), a)
    end
    u_inv, a_norm = R.contract.normalize_unit(a)
    pid_is_unit(R, u_inv) ||
        throw(ErrorException("normalize_unit returned non-unit $(R.format_fn(u_inv)) in $(R.contract.name)."))
    pid_equal(R, pid_mul(R, u_inv, a), a_norm) ||
        throw(ErrorException("normalize_unit failed u_inv * a == a_norm in $(R.contract.name)."))
    return (u_inv, a_norm)
end

# ---------------------------------------------------------------------------
# Euclidean Division, Exact Divisibility, Extended GCD & LCM
# ---------------------------------------------------------------------------

"""
    pid_divrem(R::EffectiveEuclideanDomain{E}, a::E, b::E) -> (q::E, r::E)

Verified Euclidean division in `R`: for `b ≠ 0`, returns `(q, r)` such that
`a == q * b + r` and (`r == 0` or `ν(r) < ν(b)`).
"""
function pid_divrem(R::EffectiveEuclideanDomain{E}, a::E, b::E) where {E}
    _assert_valid_pid_elem(R, a, "pid_divrem")
    _assert_valid_pid_elem(R, b, "pid_divrem")
    pid_iszero(R, b) && throw(DivideError())
    q, r = R.contract.divrem_fn(a, b)
    _assert_valid_pid_elem(R, q, "pid_divrem quotient")
    _assert_valid_pid_elem(R, r, "pid_divrem remainder")
    pid_equal(R, pid_add(R, pid_mul(R, q, b), r), a) ||
        throw(ErrorException("Euclidean division identity a == q*b + r failed in $(R.contract.name)."))
    if !pid_iszero(R, r)
        pid_norm(R, r) < pid_norm(R, b) ||
            throw(ErrorException("Euclidean norm descent ν(r) < ν(b) violated in $(R.contract.name)."))
    end
    return (q, r)
end

"""
    DivisibilityEvidence{E}

Exact evidence for whether `divisor | dividend` in `R`:
- If `divides == true`: `quotient * divisor == dividend`.
- If `divides == false`: `remainder` is a nonzero Euclidean remainder (when `divisor ≠ 0`),
  or `reason` records `0 ∤ a` for `a ≠ 0`.
"""
struct DivisibilityEvidence{E}
    ring::EffectiveEuclideanDomain{E}
    divisor::E
    dividend::E
    divides::Bool
    quotient::Union{Nothing, E}
    remainder::Union{Nothing, E}
    reason::String
end

"""
    pid_exact_div(R::EffectiveEuclideanDomain{E}, dividend::E, divisor::E) -> DivisibilityEvidence{E}

Decides `divisor | dividend` in `R`, handling `0 | 0`, `0 ∤ a (a ≠ 0)`, unit divisors,
and zero dividends cleanly without dividing by zero.
"""
function pid_exact_div(R::EffectiveEuclideanDomain{E}, dividend::E, divisor::E)::DivisibilityEvidence{E} where {E}
    _assert_valid_pid_elem(R, dividend, "pid_exact_div dividend")
    _assert_valid_pid_elem(R, divisor, "pid_exact_div divisor")
    if pid_iszero(R, divisor)
        if pid_iszero(R, dividend)
            return DivisibilityEvidence{E}(R, divisor, dividend, true, pid_zero(R), pid_zero(R),
                "0 | 0 with quotient 0.")
        else
            return DivisibilityEvidence{E}(R, divisor, dividend, false, nothing, dividend,
                "0 does not divide nonzero element $(R.format_fn(dividend)).")
        end
    end
    if pid_iszero(R, dividend)
        return DivisibilityEvidence{E}(R, divisor, dividend, true, pid_zero(R), pid_zero(R),
            "Any nonzero element divides 0 with quotient 0.")
    end
    q, r = pid_divrem(R, dividend, divisor)
    if pid_iszero(R, r)
        return DivisibilityEvidence{E}(R, divisor, dividend, true, q, r,
            "Exact division verified: $(R.format_fn(dividend)) == $(R.format_fn(q)) * $(R.format_fn(divisor)).")
    else
        return DivisibilityEvidence{E}(R, divisor, dividend, false, nothing, r,
            "Not divisible: nonzero remainder $(R.format_fn(r)).")
    end
end

function pid_are_associates(R::EffectiveEuclideanDomain{E}, a::E, b::E)::Bool where {E}
    _assert_valid_pid_elem(R, a, "pid_are_associates")
    _assert_valid_pid_elem(R, b, "pid_are_associates")
    if pid_iszero(R, a) && pid_iszero(R, b)
        return true
    elseif pid_iszero(R, a) || pid_iszero(R, b)
        return false
    end
    d1 = pid_exact_div(R, a, b)
    d1.divides || return false
    return pid_is_unit(R, d1.quotient)
end

"""
    pid_extended_gcd(R::EffectiveEuclideanDomain{E}, a::E, b::E; max_steps=10_000) -> ExtendedGCDEvidence{E}

Delegates directly to Phase 3C `_generic_extended_gcd(R.contract, a, b; max_steps=max_steps)`.
"""
function pid_extended_gcd(R::EffectiveEuclideanDomain{E}, a::E, b::E; max_steps::Int = 10_000)::ExtendedGCDEvidence{E} where {E}
    _assert_valid_pid_elem(R, a, "pid_extended_gcd a")
    _assert_valid_pid_elem(R, b, "pid_extended_gcd b")
    return _generic_extended_gcd(R.contract, a, b; max_steps=max_steps)
end

"""
    pid_lcm(R::EffectiveEuclideanDomain{E}, a::E, b::E; max_steps=10_000) -> E

Computes normalized `lcm(a, b)` in `R` via `pid_extended_gcd`.
"""
function pid_lcm(R::EffectiveEuclideanDomain{E}, a::E, b::E; max_steps::Int = 10_000)::E where {E}
    if pid_iszero(R, a) || pid_iszero(R, b)
        return pid_zero(R)
    end
    ev = pid_extended_gcd(R, a, b; max_steps=max_steps)
    ev.status == :VERIFIED || throw(ErrorException("pid_lcm failed: $(ev.reason)"))
    _, norm_lcm = pid_normalize(R, pid_mul(R, ev.a_cofactor, b))
    return norm_lcm
end
