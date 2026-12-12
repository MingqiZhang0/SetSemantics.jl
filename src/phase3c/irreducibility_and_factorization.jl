# Algebra Phase 3C — Irreducibility, Square-Free Decomposition (Char 0 & Char p),
# Finite-Field Factorization (Generic over ANY Verified Finite Field),
# Rational/Integer Factorization & Polynomial Quotient Rings K[x]/(f)
#
# Mathematical contracts:
# - Strictly distinguishes:
#     `:COMPLETE_IRREDUCIBLE` (all factors certified irreducible)
#     `:PARTIAL` (valid nontrivial factorization, at least one factor irreducibility unknown)
#     `:UNIT` / `:ZERO` / `:RESOURCE_LIMIT` / `:UNSUPPORTED`
#   Never mistakes "no factor found" or "no rational roots" for irreducibility!
# - Strictly distinguishes finite-field characteristic `p = coeff_characteristic(K)`
#   from finite-field cardinality `q = coeff_order(K) = p^m` (e.g. 𝔽₄ has p=2, q=4).
# - Positive-characteristic square-free decomposition handles `f' == 0` for non-constant
#   `f` via Frobenius inverse `a ↦ a^(q/p)` on perfect finite fields `𝔽_q`.
# - ALL finite-field algorithms (Rabin irreducibility, square-free, DDF, EDF,
#   polynomial quotient ring) operate purely through the generic `CoefficientDomain`
#   contract — ZERO domain-specific hardcoding for 𝔽₂, 𝔽₅, or 𝔽₄!

# ---------------------------------------------------------------------------
# 1. Irreducibility & Factorization Evidence Types
# ---------------------------------------------------------------------------

"""
    IrreducibilityEvidence{D<:CoefficientDomain, C}

Independent checkable evidence for the irreducibility status of `polynomial` in `R[x]`.
"""
struct IrreducibilityEvidence{D<:CoefficientDomain, C}
    status::Symbol   # :IRREDUCIBLE, :REDUCIBLE, :UNIT, :ZERO, :UNKNOWN, :RESOURCE_LIMIT, :UNSUPPORTED
    ring_fingerprint::UInt64
    polynomial::UnivariatePolynomial{D, C}
    method::Symbol
    witness_factors::Union{Nothing, Tuple{UnivariatePolynomial{D, C}, UnivariatePolynomial{D, C}}}
    details::Dict{Symbol, Any}
    reason::String
end

"""
    FactorizationResult{D<:CoefficientDomain, C}

Result of factoring `polynomial` in `R[x]` as `unit_factor * ∏_i p_i^{e_i}`.
"""
struct FactorizationResult{D<:CoefficientDomain, C}
    status::Symbol   # :COMPLETE_IRREDUCIBLE, :PARTIAL, :UNIT, :ZERO, :RESOURCE_LIMIT, :UNSUPPORTED
    ring_fingerprint::UInt64
    polynomial::UnivariatePolynomial{D, C}
    unit_factor::C
    factors::Vector{Tuple{UnivariatePolynomial{D, C}, Int}}
    irreducibility_evidences::Vector{IrreducibilityEvidence{D, C}}
    metrics::Dict{Symbol, Any}
    reason::String
end

factorization_status(res::FactorizationResult)::Symbol = res.status

# ---------------------------------------------------------------------------
# 2. Modular Polynomial Arithmetic & Fast Exponentiation
# ---------------------------------------------------------------------------

function _poly_mod(a::UnivariatePolynomial{D, C}, m::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    _, r = poly_divrem(a, m)
    return r
end

"""
    poly_powmod(base::UnivariatePolynomial, exp::Integer, mod_poly::UnivariatePolynomial) -> UnivariatePolynomial

Computes `base^exp mod mod_poly` via binary modular exponentiation without
ever forming the unreduced polynomial `base^exp`.
"""
function poly_powmod(
        base::UnivariatePolynomial{D, C},
        exp::Integer,
        mod_poly::UnivariatePolynomial{D, C})::UnivariatePolynomial{D, C} where {D, C}
    _check_same_poly_ring(base, mod_poly)
    exp >= 0 || throw(ArgumentError("Modular exponent must be non-negative, got $(exp)"))
    poly_iszero(mod_poly) && throw(DivideError())
    R = base.ring
    poly_degree(mod_poly) == 0 && return poly_zero(R)

    res = poly_one(R)
    b = _poly_mod(base, mod_poly)
    k = BigInt(exp)
    while k > 0
        if isodd(k)
            res = _poly_mod(poly_mul(res, b), mod_poly)
        end
        k >>= 1
        if k > 0
            b = _poly_mod(poly_mul(b, b), mod_poly)
        end
    end
    return res
end

function _distinct_prime_factors(n::Int)::Vector{Int}
    n <= 1 && return Int[]
    ps = Int[]
    m = n
    d = 2
    while d * d <= m
        if mod(m, d) == 0
            push!(ps, d)
            while mod(m, d) == 0
                m = div(m, d)
            end
        end
        d += (d == 2 ? 1 : 2)
    end
    if m > 1
        push!(ps, m)
    end
    return ps
end

function _coeff_pow(d::CoefficientDomain, a, e::BigInt)
    e == 0 && return coeff_one(d)
    res = coeff_one(d)
    b = a
    k = e
    while k > 0
        if isodd(k)
            res = coeff_mul(d, res, b)
        end
        k >>= 1
        if k > 0
            b = coeff_mul(d, b, b)
        end
    end
    return res
end

# ---------------------------------------------------------------------------
# 3. Square-Free Factorization (Characteristic 0 AND Positive Characteristic p)
# ---------------------------------------------------------------------------

"""
    squarefree_factorization(f::UnivariatePolynomial{D, C}) -> NamedTuple

Computes the square-free decomposition `f = lc(f) * ∏_i g_i^{e_i}` where each `g_i`
is monic, square-free, and pairwise coprime.
- Characteristic 0 (`p == 0`): exact Yun/Musser repeated `gcd(f, f')`.
- Positive characteristic (`p > 0`) over finite field `𝔽_q` (`q = p^m`):
  handles `f' == 0` for non-constant `f` via exact `p`-th root extraction using
  Frobenius inverse `a ↦ a^(q/p)` (so `(a^(q/p))^p = a^q = a` in `𝔽_q`).
- Positive characteristic over infinite imperfect fields: reports `:UNSUPPORTED`
  rather than silently dropping repeated factors.
"""
function squarefree_factorization(f::UnivariatePolynomial{D, C}) where {D, C}
    R = f.ring
    d = R.domain
    if !coeff_is_field(d)
        return (status = :UNSUPPORTED, unit_factor = coeff_one(d),
                factors = Tuple{UnivariatePolynomial{D, C}, Int}[],
                reason = "squarefree_factorization requires a field coefficient domain.")
    end
    if poly_iszero(f)
        return (status = :ZERO, unit_factor = coeff_zero(d),
                factors = Tuple{UnivariatePolynomial{D, C}, Int}[],
                reason = "Zero polynomial.")
    end
    lc = poly_leading_coeff(f)
    if poly_degree(f) == 0
        return (status = :UNIT, unit_factor = lc,
                factors = Tuple{UnivariatePolynomial{D, C}, Int}[],
                reason = "Constant nonzero polynomial is a unit.")
    end

    p_char = coeff_characteristic(d)
    monic_f = poly_make_monic(f)

    if p_char == 0
        return (status = :VERIFIED, unit_factor = lc,
                factors = _sqfree_char0(monic_f),
                reason = "Characteristic-0 square-free decomposition completed.")
    else
        if !coeff_is_finite(d)
            return (status = :UNSUPPORTED, unit_factor = lc,
                    factors = Tuple{UnivariatePolynomial{D, C}, Int}[],
                    reason = "Positive-characteristic p=$(p_char) square-free factorization requires p-th root extraction (finite/perfect field).")
        end
        q_ord = coeff_order(d)
        return (status = :VERIFIED, unit_factor = lc,
                factors = _sqfree_finite_field(monic_f, p_char, q_ord),
                reason = "Positive-characteristic (p=$(p_char), q=$(q_ord)) square-free decomposition completed via Frobenius p-th roots.")
    end
end

function _sqfree_char0(f::UnivariatePolynomial{D, C})::Vector{Tuple{UnivariatePolynomial{D, C}, Int}} where {D, C}
    # Yun's / Musser's algorithm over char 0
    df = poly_derivative(f)
    c = poly_gcd(f, df)
    if poly_degree(c) == 0
        return [(f, 1)]
    end
    w, _ = poly_divrem(f, c)
    w = poly_make_monic(w)
    out = Tuple{UnivariatePolynomial{D, C}, Int}[]
    i = 1
    while poly_degree(w) > 0
        y = poly_gcd(w, c)
        z, _ = poly_divrem(w, y)
        if poly_degree(z) > 0
            push!(out, (poly_make_monic(z), i))
        end
        w = poly_make_monic(y)
        c, _ = poly_divrem(c, y)
        c = poly_make_monic(c)
        i += 1
    end
    return out
end

function _poly_pth_root_finite_field(
        h::UnivariatePolynomial{D, C},
        p_char::BigInt,
        q_ord::BigInt)::UnivariatePolynomial{D, C} where {D, C}
    R = h.ring
    d = R.domain
    p_int = Int(p_char)
    deg_h = poly_degree(h)
    @assert mod(deg_h, p_int) == 0
    frob_inv_exp = div(q_ord, p_char)   # (a^(q/p))^p = a^q = a in F_q
    new_deg = div(deg_h, p_int)
    cs = Vector{C}(undef, new_deg + 1)
    for k in 0:new_deg
        c_kp = poly_coeff(h, k * p_int)
        cs[k + 1] = _coeff_pow(d, c_kp, frob_inv_exp)
    end
    return UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(d, cs))
end

function _sqfree_finite_field(
        f::UnivariatePolynomial{D, C},
        p_char::BigInt,
        q_ord::BigInt)::Vector{Tuple{UnivariatePolynomial{D, C}, Int}} where {D, C}
    R = f.ring
    p_int = Int(p_char)
    out = Dict{UnivariatePolynomial{D, C}, Int}()

    function _add_factor!(poly, mult)
        poly_degree(poly) <= 0 && return
        pm = poly_make_monic(poly)
        # Merge with any equal factor already present
        for (k, v) in out
            if k == pm
                out[k] = v + mult
                return
            end
        end
        out[pm] = mult
    end

    df = poly_derivative(f)
    if poly_iszero(df)
        # f is a p-th power: f(x) = g(x)^p
        g = _poly_pth_root_finite_field(f, p_char, q_ord)
        sub = _sqfree_finite_field(g, p_char, q_ord)
        for (sf, m) in sub
            _add_factor!(sf, m * p_int)
        end
    else
        c = poly_gcd(f, df)
        w, _ = poly_divrem(f, c)
        w = poly_make_monic(w)
        i = 1
        while poly_degree(w) > 0
            y = poly_gcd(w, c)
            z, _ = poly_divrem(w, y)
            if poly_degree(z) > 0
                _add_factor!(z, i)
            end
            w = poly_make_monic(y)
            c, _ = poly_divrem(c, y)
            c = poly_make_monic(c)
            i += 1
        end
        if poly_degree(c) > 0
            # Remaining c has all exponents divisible by p
            g = _poly_pth_root_finite_field(c, p_char, q_ord)
            sub = _sqfree_finite_field(g, p_char, q_ord)
            for (sf, m) in sub
                _add_factor!(sf, m * p_int)
            end
        end
    end

    res = Tuple{UnivariatePolynomial{D, C}, Int}[(k, v) for (k, v) in out]
    sort!(res; by = x -> (x[2], poly_degree(x[1])))
    return res
end

# ---------------------------------------------------------------------------
# 4. Rabin Irreducibility Test over ANY Verified Finite Field 𝔽_q
# ---------------------------------------------------------------------------

"""
    check_irreducibility_finite_field(f::UnivariatePolynomial) -> IrreducibilityEvidence

Applies Rabin's irreducibility criterion over ANY finite field `𝔽_q` (`q = coeff_order(K)`):
For monic `f` of degree `n >= 1`:
1. `x^(q^n) - x ≡ 0 (mod f)`
2. For every distinct prime divisor `ℓ | n`, `gcd(f, x^(q^(n/ℓ)) - x) == 1`.
Uses modular fast exponentiation (`poly_powmod`) and strictly distinguishes `q` from `p`.
"""
function check_irreducibility_finite_field(f::UnivariatePolynomial{D, C})::IrreducibilityEvidence{D, C} where {D, C}
    R = f.ring
    d = R.domain
    if !(coeff_is_field(d) && coeff_is_finite(d))
        return IrreducibilityEvidence{D, C}(
            :UNSUPPORTED, R.fingerprint, f, :rabin_finite_field, nothing,
            Dict{Symbol, Any}(), "Rabin irreducibility test requires a finite field coefficient domain.")
    end
    if poly_iszero(f)
        return IrreducibilityEvidence{D, C}(:ZERO, R.fingerprint, f, :definition, nothing, Dict{Symbol, Any}(), "Zero polynomial is neither unit nor irreducible.")
    end
    n = poly_degree(f)
    if n == 0
        return IrreducibilityEvidence{D, C}(:UNIT, R.fingerprint, f, :definition, nothing, Dict{Symbol, Any}(), "Nonzero constant polynomial is a unit in $(R.name).")
    end
    if n == 1
        return IrreducibilityEvidence{D, C}(:IRREDUCIBLE, R.fingerprint, f, :degree_one_over_field, nothing,
            Dict{Symbol, Any}(:degree => 1), "Every degree-1 polynomial over a field is irreducible.")
    end

    q = coeff_order(d)
    p_char = coeff_characteristic(d)
    fm = poly_make_monic(f)
    x = generator(R)
    primes_n = _distinct_prime_factors(n)

    # Check condition 2 first (finds a nontrivial factor witness if any smaller-degree factor exists)
    for ell in primes_n
        k = div(n, ell)
        # Compute x^(q^k) mod fm by k repeated q-th powering mod fm
        h = x
        for _ in 1:k
            h = poly_powmod(h, q, fm)
        end
        g = poly_gcd(fm, poly_sub(h, x))
        if poly_degree(g) > 0
            wit = if poly_degree(g) < n
                cof, _ = poly_divrem(f, g)
                (g, cof)
            else
                nothing
            end
            return IrreducibilityEvidence{D, C}(
                :REDUCIBLE, R.fingerprint, f, :rabin_finite_field, wit,
                Dict{Symbol, Any}(:q => q, :p => p_char, :degree => n, :failing_prime => ell, :gcd => g),
                "Reducible in $(R.name): gcd(f, x^(q^$(k)) - x) = $(g) has degree $(poly_degree(g)) > 0 (fails Rabin gcd == 1).")
        end
    end

    # Check condition 1: x^(q^n) ≡ x (mod fm)
    h = x
    for _ in 1:n
        h = poly_powmod(h, q, fm)
    end
    rem_final = _poly_mod(poly_sub(h, x), fm)
    if !poly_iszero(rem_final)
        return IrreducibilityEvidence{D, C}(
            :REDUCIBLE, R.fingerprint, f, :rabin_finite_field, nothing,
            Dict{Symbol, Any}(:q => q, :p => p_char, :degree => n, :x_qn_mod_f => h),
            "Reducible in $(R.name): x^(q^$(n)) - x ≢ 0 (mod f) (repeated or non-splitting irreducible factors).")
    end

    return IrreducibilityEvidence{D, C}(
        :IRREDUCIBLE, R.fingerprint, f, :rabin_finite_field, nothing,
        Dict{Symbol, Any}(:q => q, :p => p_char, :degree => n, :prime_divisors_checked => primes_n),
        "Verified irreducible over $(coeff_domain_name(d)) (|K|=$(q), char=$(p_char)) by Rabin criterion (all primes $(primes_n) checked).")
end

# ---------------------------------------------------------------------------
# 5. Complete Finite-Field Factorization (DDF + Deterministic EDF for Any 𝔽_q)
# ---------------------------------------------------------------------------

function _ddf_finite_field(f::UnivariatePolynomial{D, C}, q::BigInt) where {D, C}
    # Distinct-degree factorization of monic square-free f ∈ 𝔽_q[x]
    R = f.ring
    x = generator(R)
    f_star = f
    h = x
    d_deg = 1
    out = Tuple{UnivariatePolynomial{D, C}, Int}[]
    while poly_degree(f_star) >= 2 * d_deg
        h = poly_powmod(h, q, f_star)
        g = poly_gcd(poly_sub(h, x), f_star)
        if poly_degree(g) > 0
            push!(out, (poly_make_monic(g), d_deg))
            f_star, _ = poly_divrem(f_star, g)
            f_star = poly_make_monic(f_star)
            h = _poly_mod(h, f_star)
        end
        d_deg += 1
    end
    if poly_degree(f_star) > 0
        push!(out, (poly_make_monic(f_star), poly_degree(f_star)))
    end
    return out
end

function _edf_split_finite_field(
        f::UnivariatePolynomial{D, C},
        deg_factor::Int,
        p_char::BigInt,
        q_ord::BigInt;
        max_trials::Int = 500)::Vector{UnivariatePolynomial{D, C}} where {D, C}
    R = f.ring
    d = R.domain
    n = poly_degree(f)
    n == deg_factor && return [poly_make_monic(f)]

    # Fast exact root extraction for deg_factor == 1 when |K| is manageable
    if deg_factor == 1 && q_ord <= 2000
        elems = coeff_elements(d)
        x = generator(R)
        found = UnivariatePolynomial{D, C}[]
        rem_f = f
        for a in elems
            if coeff_iszero(d, poly_eval(rem_f, a))
                lin = poly_sub(x, poly_const(R, a))
                push!(found, lin)
                rem_f, _ = poly_divrem(rem_f, lin)
                poly_degree(rem_f) == 0 && break
            end
        end
        if poly_degree(rem_f) == 0
            return found
        end
    end

    # General Cantor-Zassenhaus / Trace-map deterministic splitting
    elems = coeff_elements(d)
    x = generator(R)
    factors = UnivariatePolynomial{D, C}[poly_make_monic(f)]

    # Deterministic generator of candidate polynomials a(x) of degree < n
    function _cand_poly(idx::Int, bound_deg::Int)
        # Base-|elems| digits of idx, shifted so non-constant
        L = length(elems)
        cs = C[]
        m = idx + L
        while m > 0 && length(cs) < bound_deg
            push!(cs, elems[mod(m, L) + 1])
            m = div(m, L)
        end
        return UnivariatePolynomial{D, C}(R, _normalize_uni_coeffs(d, cs))
    end

    is_char2 = (p_char == 2)
    # In char 2, q_ord = 2^m_ext, so q_ord^deg_factor = 2^(m_ext * deg_factor)
    k_bits = 0
    if is_char2
        tmp = q_ord
        while tmp > 1
            k_bits += 1
            tmp >>= 1
        end
        k_bits *= deg_factor
    end
    odd_exp = is_char2 ? BigInt(0) : div(q_ord^deg_factor - BigInt(1), BigInt(2))

    trial = 1
    while any(p -> poly_degree(p) > deg_factor, factors) && trial <= max_trials
        next_factors = UnivariatePolynomial{D, C}[]
        for cur in factors
            if poly_degree(cur) <= deg_factor
                push!(next_factors, cur)
                continue
            end
            a = _cand_poly(trial, poly_degree(cur))
            if poly_degree(a) <= 0
                push!(next_factors, cur)
                continue
            end
            g1 = poly_gcd(a, cur)
            if poly_degree(g1) > 0 && poly_degree(g1) < poly_degree(cur)
                q1, _ = poly_divrem(cur, g1)
                push!(next_factors, poly_make_monic(g1))
                push!(next_factors, poly_make_monic(q1))
                continue
            end
            split_poly = if is_char2
                # Trace map Tr(a) = a + a^2 + a^4 + ... + a^(2^(k_bits - 1)) mod cur
                tr = a
                pw = a
                for _ in 1:(k_bits - 1)
                    pw = _poly_mod(poly_mul(pw, pw), cur)
                    tr = poly_add(tr, pw)
                end
                tr
            else
                poly_sub(poly_powmod(a, odd_exp, cur), poly_one(R))
            end
            g2 = poly_gcd(split_poly, cur)
            if poly_degree(g2) > 0 && poly_degree(g2) < poly_degree(cur)
                q2, _ = poly_divrem(cur, g2)
                push!(next_factors, poly_make_monic(g2))
                push!(next_factors, poly_make_monic(q2))
            else
                push!(next_factors, cur)
            end
        end
        factors = next_factors
        trial += 1
    end
    return factors
end

function _factor_finite_field(f::UnivariatePolynomial{D, C}; max_trials::Int = 500)::FactorizationResult{D, C} where {D, C}
    R = f.ring
    d = R.domain
    p_char = coeff_characteristic(d)
    q_ord = coeff_order(d)

    sq = squarefree_factorization(f)
    if sq.status in (:ZERO, :UNIT, :UNSUPPORTED)
        return FactorizationResult{D, C}(
            sq.status, R.fingerprint, f, sq.unit_factor,
            Tuple{UnivariatePolynomial{D, C}, Int}[], IrreducibilityEvidence{D, C}[],
            Dict{Symbol, Any}(:q => q_ord, :p => p_char), sq.reason)
    end

    all_factors = Tuple{UnivariatePolynomial{D, C}, Int}[]
    irred_evs = IrreducibilityEvidence{D, C}[]
    all_complete = true

    for (sq_poly, mult) in sq.factors
        ddf_list = _ddf_finite_field(sq_poly, q_ord)
        for (ddf_poly, deg_f) in ddf_list
            pieces = _edf_split_finite_field(ddf_poly, deg_f, p_char, q_ord; max_trials=max_trials)
            for piece in pieces
                ev = check_irreducibility_finite_field(piece)
                if ev.status != :IRREDUCIBLE
                    all_complete = false
                end
                push!(all_factors, (piece, mult))
                push!(irred_evs, ev)
            end
        end
    end

    status = all_complete ? :COMPLETE_IRREDUCIBLE : :PARTIAL
    return FactorizationResult{D, C}(
        status, R.fingerprint, f, sq.unit_factor, all_factors, irred_evs,
        Dict{Symbol, Any}(:q => q_ord, :p => p_char, :num_factors => length(all_factors)),
        all_complete ? "Complete irreducible factorization over $(coeff_domain_name(d)) (|K|=$(q_ord), char=$(p_char))." :
                       "Partial factorization over $(coeff_domain_name(d)); some factor irreducibility unresolved.")
end

# ---------------------------------------------------------------------------
# 6. Eisenstein Criterion & Rational / Integer Polynomial Factorization
# ---------------------------------------------------------------------------

"""
    check_eisenstein_criterion(f::UnivariatePolynomial{IntegerDomain, BigInt};
                               max_prime=1000) -> IrreducibilityEvidence

Checks Eisenstein's irreducibility criterion for a primitive integer polynomial `f ∈ ℤ[x]`:
If there exists a prime `p` such that `p ∤ a_n`, `p | a_i` for `0 ≤ i < n`, and `p² ∤ a_0`,
then `f` is irreducible in `ℚ[x]` (and in `ℤ[x]` when `f` is primitive).
"""
function check_eisenstein_criterion(
        f::UnivariatePolynomial{IntegerDomain, BigInt};
        max_prime::Int = 1000)::IrreducibilityEvidence{IntegerDomain, BigInt}
    R = f.ring
    poly_iszero(f) && return IrreducibilityEvidence{IntegerDomain, BigInt}(:ZERO, R.fingerprint, f, :definition, nothing, Dict{Symbol, Any}(), "Zero polynomial.")
    n = poly_degree(f)
    n == 0 && return IrreducibilityEvidence{IntegerDomain, BigInt}(:UNIT, R.fingerprint, f, :definition, nothing, Dict{Symbol, Any}(), "Constant polynomial.")
    is_primitive_poly(f) || return IrreducibilityEvidence{IntegerDomain, BigInt}(
        :REDUCIBLE, R.fingerprint, f, :content_nonunit, nothing,
        Dict{Symbol, Any}(:content => poly_content(f)),
        "Not primitive in ℤ[x]: content = $(poly_content(f)) > 1.")
    n == 1 && return IrreducibilityEvidence{IntegerDomain, BigInt}(:IRREDUCIBLE, R.fingerprint, f, :degree_one_primitive, nothing, Dict{Symbol, Any}(), "Primitive degree-1 polynomial in ℤ[x] is irreducible.")

    a0 = abs(f.coeffs[1])
    an = abs(f.coeffs[end])
    if a0 == 0
        x = generator(R)
        cof, _ = poly_divrem(f, x)
        return IrreducibilityEvidence{IntegerDomain, BigInt}(:REDUCIBLE, R.fingerprint, f, :zero_constant_term, (x, cof), Dict{Symbol, Any}(), "Divisible by x.")
    end

    # Candidate primes are prime divisors of a0 up to max_prime
    cand_primes = BigInt[]
    m = a0
    d = BigInt(2)
    while d * d <= m && d <= max_prime
        if mod(m, d) == 0
            push!(cand_primes, d)
            while mod(m, d) == 0
                m = div(m, d)
            end
        end
        d += (d == 2 ? 1 : 2)
    end
    if m > 1 && m <= max_prime
        push!(cand_primes, m)
    end

    for p in cand_primes
        mod(an, p) == 0 && continue
        mod(a0, p * p) == 0 && continue
        all_mid_div = true
        for i in 1:n
            if mod(f.coeffs[i], p) != 0
                all_mid_div = false
                break
            end
        end
        if all_mid_div
            return IrreducibilityEvidence{IntegerDomain, BigInt}(
                :IRREDUCIBLE, R.fingerprint, f, :eisenstein_criterion, nothing,
                Dict{Symbol, Any}(:prime => p, :degree => n),
                "Irreducible by Eisenstein criterion at prime p=$(p) (p ∤ a_$(n), p | a_i for i<$(n), p² ∤ a_0).")
        end
    end

    return IrreducibilityEvidence{IntegerDomain, BigInt}(
        :UNKNOWN, R.fingerprint, f, :eisenstein_criterion, nothing,
        Dict{Symbol, Any}(:degree => n),
        "Eisenstein criterion did not find a certifying prime up to $(max_prime); irreducibility NOT decided.")
end

function _find_quadratic_factor_zx(f::UnivariatePolynomial{IntegerDomain, BigInt})
    # For a primitive degree-4 polynomial f = a4 x^4 + ... + a0 in ℤ[x] with no linear factors,
    # search for an exact quadratic factor g = b2 x^2 + b1 x + b0 | f in ℤ[x].
    # Since f(k) = g(k)*h(k), g(0) | f(0), g(1) | f(1), g(-1) | f(-1) with b2 | a4, b0 | a0!
    R = f.ring
    poly_degree(f) == 4 || return nothing
    a0 = f.coeffs[1]
    a4 = f.coeffs[5]
    (a0 == 0 || a4 == 0) && return nothing

    d_a4 = _int_divisors(a4)
    d_a0 = _int_divisors(a0)
    f1 = poly_eval(f, BigInt(1))
    fm1 = poly_eval(f, BigInt(-1))
    (f1 == 0 || fm1 == 0) && return nothing

    # Keep divisor search bounded to avoid blowup on huge coefficients
    (length(d_a4) > 32 || length(d_a0) > 64) && return nothing
    d_f1 = _int_divisors(f1)
    length(d_f1) > 128 && return nothing

    for b2 in d_a4
        for b0_abs in d_a0, s0 in (1, -1)
            b0 = s0 * b0_abs
            for v1_abs in d_f1, s1 in (1, -1)
                v1 = s1 * v1_abs
                # g(1) = b2 + b1 + b0 = v1 => b1 = v1 - b2 - b0
                b1 = v1 - b2 - b0
                # Quick filter: g(-1) = b2 - b1 + b0 must divide f(-1)
                vm1 = b2 - b1 + b0
                (vm1 == 0 || mod(fm1, vm1) != 0) && continue
                g = UnivariatePolynomial{IntegerDomain, BigInt}(R, BigInt[b0, b1, b2])
                # Check exact divisibility in ℚ[x] (equivalently pseudo-division with rem 0)
                Q_x = univariate_polynomial_ring(RationalDomain(), R.var.id; var_display=R.var.display_name)
                fQ = embed_zx_to_qx(Q_x, f)
                gQ = embed_zx_to_qx(Q_x, g)
                qQ, rQ = poly_divrem(fQ, gQ)
                if poly_iszero(rQ)
                    pp_g = primitive_part(g; positive_leading=true).primitive_part
                    pp_h = clear_denominators_to_zx(R, qQ).primitive_zx
                    return (pp_g, pp_h)
                end
            end
        end
    end
    return nothing
end

function _factor_rational(f::UnivariatePolynomial{RationalDomain, Rational{BigInt}})::FactorizationResult{RationalDomain, Rational{BigInt}}
    R = f.ring
    d = R.domain
    sq = squarefree_factorization(f)
    if sq.status in (:ZERO, :UNIT, :UNSUPPORTED)
        return FactorizationResult{RationalDomain, Rational{BigInt}}(
            sq.status, R.fingerprint, f, sq.unit_factor,
            Tuple{UnivariatePolynomial{RationalDomain, Rational{BigInt}}, Int}[],
            IrreducibilityEvidence{RationalDomain, Rational{BigInt}}[],
            Dict{Symbol, Any}(), sq.reason)
    end

    Z_x = univariate_polynomial_ring(IntegerDomain(), R.var.id; var_display=R.var.display_name)
    x = generator(R)
    all_factors = Tuple{UnivariatePolynomial{RationalDomain, Rational{BigInt}}, Int}[]
    irred_evs = IrreducibilityEvidence{RationalDomain, Rational{BigInt}}[]
    all_complete = true

    for (sq_poly, mult) in sq.factors
        cur = sq_poly
        # 1. Extract all rational roots via GEN4D `rational_roots`
        rroots = rational_roots(to_exact_univariate_poly(cur))
        for (rt, rmult) in rroots
            lin = poly_sub(x, poly_const(R, rt))
            for _ in 1:rmult
                cur, rem = poly_divrem(cur, lin)
                @assert poly_iszero(rem)
            end
            push!(all_factors, (lin, mult * rmult))
            push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                :IRREDUCIBLE, R.fingerprint, lin, :degree_one_over_field, nothing,
                Dict{Symbol, Any}(:root => rt), "Linear factor over ℚ is irreducible."))
        end

        deg_cur = poly_degree(cur)
        deg_cur <= 0 && continue
        cur = poly_make_monic(cur)

        if deg_cur == 2 || deg_cur == 3
            # A degree 2 or 3 polynomial over ℚ with no rational roots is irreducible!
            push!(all_factors, (cur, mult))
            push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                :IRREDUCIBLE, R.fingerprint, cur, :no_rational_root_deg_2_3, nothing,
                Dict{Symbol, Any}(:degree => deg_cur),
                "Degree-$(deg_cur) polynomial over ℚ has no rational roots, hence is irreducible."))
        elseif deg_cur == 4
            # Check Eisenstein first on primitive integer counterpart
            z_prim = clear_denominators_to_zx(Z_x, cur).primitive_zx
            eis = check_eisenstein_criterion(z_prim)
            if eis.status == :IRREDUCIBLE
                push!(all_factors, (cur, mult))
                push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                    :IRREDUCIBLE, R.fingerprint, cur, :eisenstein_criterion, nothing,
                    eis.details, eis.reason * " (lifted to ℚ[x] by Gauss's Lemma)."))
            else
                # Search for exact quadratic factorization (e.g. x^4 + 4 = (x^2-2x+2)(x^2+2x+2))
                qsplit = _find_quadratic_factor_zx(z_prim)
                if qsplit !== nothing
                    g1 = poly_make_monic(embed_zx_to_qx(R, qsplit[1]))
                    g2 = poly_make_monic(embed_zx_to_qx(R, qsplit[2]))
                    for g in (g1, g2)
                        # g has degree 2 and no rational roots (since cur had none) => irreducible!
                        push!(all_factors, (g, mult))
                        push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                            :IRREDUCIBLE, R.fingerprint, g, :no_rational_root_deg_2_3, nothing,
                            Dict{Symbol, Any}(:degree => 2),
                            "Quadratic factor of root-free quartic over ℚ is irreducible."))
                    end
                else
                    # Exhaustive quadratic search found none — check if search was complete
                    a0 = z_prim.coeffs[1]
                    a4 = z_prim.coeffs[5]
                    f1 = poly_eval(z_prim, BigInt(1))
                    if a0 != 0 && a4 != 0 && f1 != 0 &&
                       length(_int_divisors(a4)) <= 32 && length(_int_divisors(a0)) <= 64 && length(_int_divisors(f1)) <= 128
                        push!(all_factors, (cur, mult))
                        push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                            :IRREDUCIBLE, R.fingerprint, cur, :no_linear_or_quadratic_factor_deg4, nothing,
                            Dict{Symbol, Any}(:degree => 4),
                            "Degree-4 polynomial over ℚ has no rational roots and no quadratic factors in ℤ[x], hence is irreducible."))
                    else
                        all_complete = false
                        push!(all_factors, (cur, mult))
                        push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                            :UNKNOWN, R.fingerprint, cur, :unverified_high_degree, nothing,
                            Dict{Symbol, Any}(:degree => deg_cur),
                            "No rational roots found, but irreducibility of degree-4 factor was not certified."))
                    end
                end
            end
        else
            # Degree >= 5: check Eisenstein; otherwise HONESTLY mark :UNKNOWN (NEVER claim irreducible just because no rational roots!)
            z_prim = clear_denominators_to_zx(Z_x, cur).primitive_zx
            eis = check_eisenstein_criterion(z_prim)
            if eis.status == :IRREDUCIBLE
                push!(all_factors, (cur, mult))
                push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                    :IRREDUCIBLE, R.fingerprint, cur, :eisenstein_criterion, nothing,
                    eis.details, eis.reason * " (lifted to ℚ[x] by Gauss's Lemma)."))
            else
                all_complete = false
                push!(all_factors, (cur, mult))
                push!(irred_evs, IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
                    :UNKNOWN, R.fingerprint, cur, :no_rational_roots_insufficient, nothing,
                    Dict{Symbol, Any}(:degree => deg_cur),
                    "No rational roots found, but absence of rational roots does NOT prove irreducibility for degree $(deg_cur) >= 4."))
            end
        end
    end

    status = all_complete ? :COMPLETE_IRREDUCIBLE : :PARTIAL
    return FactorizationResult{RationalDomain, Rational{BigInt}}(
        status, R.fingerprint, f, sq.unit_factor, all_factors, irred_evs,
        Dict{Symbol, Any}(:num_factors => length(all_factors)),
        all_complete ? "Complete irreducible factorization in ℚ[x]." :
                       "Partial factorization in ℚ[x]: remaining factor irreducibility not fully certified.")
end

function _factor_integer(f::UnivariatePolynomial{IntegerDomain, BigInt})::FactorizationResult{IntegerDomain, BigInt}
    R = f.ring
    if poly_iszero(f)
        return FactorizationResult{IntegerDomain, BigInt}(:ZERO, R.fingerprint, f, BigInt(0),
            Tuple{UnivariatePolynomial{IntegerDomain, BigInt}, Int}[], IrreducibilityEvidence{IntegerDomain, BigInt}[],
            Dict{Symbol, Any}(), "Zero polynomial.")
    end
    if poly_degree(f) == 0
        c = poly_leading_coeff(f)
        st = (c == 1 || c == -1) ? :UNIT : :COMPLETE_IRREDUCIBLE
        return FactorizationResult{IntegerDomain, BigInt}(st, R.fingerprint, f, c,
            Tuple{UnivariatePolynomial{IntegerDomain, BigInt}, Int}[], IrreducibilityEvidence{IntegerDomain, BigInt}[],
            Dict{Symbol, Any}(:content => c), "Constant integer polynomial (content=$(c)).")
    end
    pp_ev = primitive_part(f; positive_leading=true)
    Q_x = univariate_polynomial_ring(RationalDomain(), R.var.id; var_display=R.var.display_name)
    fQ = embed_zx_to_qx(Q_x, pp_ev.primitive_part)
    qres = _factor_rational(fQ)

    z_factors = Tuple{UnivariatePolynomial{IntegerDomain, BigInt}, Int}[]
    z_evs = IrreducibilityEvidence{IntegerDomain, BigInt}[]
    for i in eachindex(qres.factors)
        fp_q, mult = qres.factors[i]
        q_ev = qres.irreducibility_evidences[i]
        fp_z = clear_denominators_to_zx(R, fp_q).primitive_zx
        push!(z_factors, (fp_z, mult))
        push!(z_evs, IrreducibilityEvidence{IntegerDomain, BigInt}(
            q_ev.status, R.fingerprint, fp_z, q_ev.method, nothing,
            merge(q_ev.details, Dict{Symbol, Any}(:via_gauss_lemma => true)),
            q_ev.reason * " (primitive in ℤ[x])."))
    end
    return FactorizationResult{IntegerDomain, BigInt}(
        qres.status, R.fingerprint, f, pp_ev.content, z_factors, z_evs,
        Dict{Symbol, Any}(:content => pp_ev.content, :num_factors => length(z_factors)),
        "Integer polynomial factorization with content=$(pp_ev.content) and primitive factors.")
end

# ---------------------------------------------------------------------------
# 7. Unified Public Factorization & Independent Verifier
# ---------------------------------------------------------------------------

"""
    factor_polynomial(f::UnivariatePolynomial{D, C}) -> FactorizationResult{D, C}

Property-driven polynomial factorization:
- Any finite field (`coeff_is_field(D) && coeff_is_finite(D)`): generic square-free +
  DDF + EDF + Rabin irreducibility certification.
- `RationalDomain` (`ℚ[x]`): square-free + rational roots + Eisenstein + quartic quadratic search.
- `IntegerDomain` (`ℤ[x]`): content + primitive part + Gauss's Lemma bridge to `ℚ[x]`.
- Other domains: returns `:UNSUPPORTED` honestly.
"""
function factor_polynomial(f::UnivariatePolynomial{D, C})::FactorizationResult{D, C} where {D, C}
    R = f.ring
    d = R.domain
    if coeff_is_field(d) && coeff_is_finite(d)
        return _factor_finite_field(f)
    elseif d isa RationalDomain
        return _factor_rational(f)
    elseif d isa IntegerDomain
        return _factor_integer(f)
    else
        return FactorizationResult{D, C}(
            :UNSUPPORTED, R.fingerprint, f, coeff_one(d),
            Tuple{UnivariatePolynomial{D, C}, Int}[], IrreducibilityEvidence{D, C}[],
            Dict{Symbol, Any}(),
            "No factorization algorithm available for coefficient domain '$(coeff_domain_name(d))'.")
    end
end

"""
    check_irreducibility(f::UnivariatePolynomial{D, C}) -> IrreducibilityEvidence{D, C}

Property-driven irreducibility check for `f ∈ R[x]`.
"""
function check_irreducibility(f::UnivariatePolynomial{D, C})::IrreducibilityEvidence{D, C} where {D, C}
    R = f.ring
    d = R.domain
    if coeff_is_field(d) && coeff_is_finite(d)
        return check_irreducibility_finite_field(f)
    elseif d isa IntegerDomain
        eis = check_eisenstein_criterion(f)
        eis.status != :UNKNOWN && return eis
        fres = factor_polynomial(f)
        if fres.status == :COMPLETE_IRREDUCIBLE && length(fres.factors) == 1 && fres.factors[1][2] == 1 && abs(fres.unit_factor) == 1
            return fres.irreducibility_evidences[1]
        elseif length(fres.factors) > 1 || (length(fres.factors) == 1 && fres.factors[1][2] > 1) || abs(fres.unit_factor) > 1
            return IrreducibilityEvidence{D, C}(:REDUCIBLE, R.fingerprint, f, :factorization, nothing,
                Dict{Symbol, Any}(:num_factors => length(fres.factors)), "Reducible in ℤ[x].")
        end
        return eis
    elseif d isa RationalDomain
        poly_iszero(f) && return IrreducibilityEvidence{D, C}(:ZERO, R.fingerprint, f, :definition, nothing, Dict{Symbol, Any}(), "Zero polynomial.")
        poly_degree(f) == 0 && return IrreducibilityEvidence{D, C}(:UNIT, R.fingerprint, f, :definition, nothing, Dict{Symbol, Any}(), "Unit polynomial.")
        fres = factor_polynomial(f)
        if fres.status == :COMPLETE_IRREDUCIBLE && length(fres.factors) == 1 && fres.factors[1][2] == 1
            return fres.irreducibility_evidences[1]
        elseif length(fres.factors) > 1 || (length(fres.factors) == 1 && fres.factors[1][2] > 1)
            g1 = fres.factors[1][1]
            g2, _ = poly_divrem(f, g1)
            return IrreducibilityEvidence{D, C}(:REDUCIBLE, R.fingerprint, f, :factorization, (g1, g2),
                Dict{Symbol, Any}(), "Reducible in ℚ[x]: divisible by $(g1).")
        else
            return fres.irreducibility_evidences[1]
        end
    else
        return IrreducibilityEvidence{D, C}(:UNSUPPORTED, R.fingerprint, f, :unsupported, nothing,
            Dict{Symbol, Any}(), "Irreducibility test not supported for $(coeff_domain_name(d)).")
    end
end

"""
    verify_factorization(res::FactorizationResult) -> NamedTuple

Independently verifies a `FactorizationResult` WITHOUT trusting `res.status`:
1. Reconstructs `unit_factor * ∏ p_i^{e_i} == res.polynomial`.
2. Checks `unit_factor` is a unit (or nonzero content for `ℤ[x]`).
3. Checks every exponent `e_i >= 1` and every factor has `deg(p_i) >= 1` in the same ring.
4. Checks whether every factor has `:IRREDUCIBLE` evidence (`all_factors_certified_irreducible`).
"""
function verify_factorization(res::FactorizationResult{D, C}) where {D, C}
    f = res.polynomial
    R = f.ring
    d = R.domain
    if poly_iszero(f)
        ok = (res.status == :ZERO && coeff_iszero(d, res.unit_factor) && isempty(res.factors))
        return (verified = ok, complete_irreducible = false,
                checks = Dict{Symbol, Bool}(:zero_case => ok), reason = "Zero polynomial case.")
    end
    if poly_degree(f) == 0
        ok = isempty(res.factors) && coeff_equal(d, res.unit_factor, poly_leading_coeff(f))
        return (verified = ok, complete_irreducible = false,
                checks = Dict{Symbol, Bool}(:constant_case => ok), reason = "Constant polynomial case.")
    end

    checks = Dict{Symbol, Bool}()
    checks[:ring_binding] = (R.fingerprint == res.ring_fingerprint &&
                             all(p.ring.fingerprint == res.ring_fingerprint for (p, _) in res.factors))
    checks[:unit_or_content_valid] = (d isa IntegerDomain) ? (res.unit_factor != 0) : coeff_isunit(d, res.unit_factor)
    checks[:positive_exponents] = all(e >= 1 for (_, e) in res.factors)
    checks[:non_trivial_factors] = all(poly_degree(p) >= 1 for (p, _) in res.factors)

    prod_p = poly_const(R, res.unit_factor)
    for (p, e) in res.factors
        prod_p = poly_mul(prod_p, poly_pow(p, e))
    end
    checks[:product_reconstructs_f] = (prod_p == f)

    has_ev = (length(res.irreducibility_evidences) == length(res.factors))
    all_irred = has_ev && all(ev.status == :IRREDUCIBLE && ev.polynomial == res.factors[i][1]
                              for (i, ev) in enumerate(res.irreducibility_evidences))
    checks[:irreducibility_evidence_consistent] = has_ev && (res.status != :COMPLETE_IRREDUCIBLE || all_irred)

    ok = all(values(checks))
    return (verified = ok,
            complete_irreducible = (ok && all_irred),
            checks = checks,
            reason = ok ? (all_irred ? "Independently verified complete irreducible factorization." :
                                       "Independently verified product reconstruction (partial factorization: some factor irreducibility uncertified).") :
                          "Factorization verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 8. Polynomial Quotient Ring K[x]/(f) & Modular Inverse (Phase 3D Bridge)
# ---------------------------------------------------------------------------

"""
    PolynomialQuotientRing{D<:CoefficientDomain, C}

Effective quotient ring `R[x]/(f)` where `lc(f)` is a unit in `R` (so remainders of
degree `< deg(f)` form canonical unique representatives).
Records whether `f` is certified irreducible over a field `K`, in which case `K[x]/(f)`
has verified field qualification.
"""
struct PolynomialQuotientRing{D<:CoefficientDomain, C}
    poly_ring::UnivariatePolynomialRing{D, C}
    modulus::UnivariatePolynomial{D, C}
    is_field_verified::Bool
    irreducibility_evidence::Union{Nothing, IrreducibilityEvidence{D, C}}
    fingerprint::UInt64
    name::String
end

function poly_quotient_ring(f::UnivariatePolynomial{D, C}; check_field::Bool = true)::PolynomialQuotientRing{D, C} where {D, C}
    R = f.ring
    poly_iszero(f) && throw(ArgumentError("Modulus f cannot be zero in R[x]/(f)"))
    coeff_isunit(R.domain, poly_leading_coeff(f)) ||
        throw(ArgumentError("PolynomialQuotientRing requires invertible leading coefficient of modulus f."))
    ev = (check_field && coeff_is_field(R.domain)) ? check_irreducibility(f) : nothing
    is_fld = (ev !== nothing && ev.status == :IRREDUCIBLE)
    fp = hash((:PolynomialQuotientRing, R.fingerprint, f.coeffs))
    return PolynomialQuotientRing{D, C}(R, f, is_fld, ev, fp, "$(R.name)/($(f))")
end

poly_mod_reduce(Q::PolynomialQuotientRing{D, C}, a::UnivariatePolynomial{D, C}) where {D, C} = _poly_mod(a, Q.modulus)
poly_mod_add(Q::PolynomialQuotientRing{D, C}, a::UnivariatePolynomial{D, C}, b::UnivariatePolynomial{D, C}) where {D, C} =
    _poly_mod(poly_add(a, b), Q.modulus)
poly_mod_mul(Q::PolynomialQuotientRing{D, C}, a::UnivariatePolynomial{D, C}, b::UnivariatePolynomial{D, C}) where {D, C} =
    _poly_mod(poly_mul(a, b), Q.modulus)

"""
    poly_mod_inv(Q::PolynomialQuotientRing, a::UnivariatePolynomial) -> NamedTuple

Computes the modular inverse `[a]⁻¹ = [u]` in `K[x]/(f)` via `extended_gcd(a, f)`:
- Succeeds iff `gcd(a, f) == 1`, returning verified `[u]` with `u * a ≡ 1 (mod f)`.
- Rejects zero divisors (when `deg(gcd(a, f)) >= 1`) with the nontrivial GCD witness!
"""
function poly_mod_inv(Q::PolynomialQuotientRing{D, C}, a::UnivariatePolynomial{D, C}) where {D, C}
    _check_same_poly_ring(a, Q.modulus)
    a_red = _poly_mod(a, Q.modulus)
    if poly_iszero(a_red)
        return (invertible = false, inverse = nothing, gcd_evidence = nothing,
                reason = "Zero class [0] is not invertible in $(Q.name).")
    end
    gev = extended_gcd(a_red, Q.modulus)
    if gev.status != :VERIFIED
        return (invertible = false, inverse = nothing, gcd_evidence = gev, reason = gev.reason)
    end
    if poly_degree(gev.gcd_val) > 0
        return (invertible = false, inverse = nothing, gcd_evidence = gev,
                reason = "[$(a_red)] is NOT invertible in $(Q.name): nontrivial gcd(a, f) = $(gev.gcd_val).")
    end
    inv_rep = _poly_mod(gev.bezout_u, Q.modulus)
    prod_check = _poly_mod(poly_mul(a_red, inv_rep), Q.modulus)
    @assert prod_check == poly_one(Q.poly_ring)
    return (invertible = true, inverse = inv_rep, gcd_evidence = gev,
            reason = "Verified [$(a_red)] * [$(inv_rep)] ≡ 1 mod ($(Q.modulus)).")
end
