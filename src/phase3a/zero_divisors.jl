# Algebra Phase 3A — Left/Right Zero Divisors, Nilpotents & Idempotents.
#
# Explicit Product-Direction Convention (mandatory for noncommutative rings):
# - `check_left_zero_divisor(b, a)`:  checks `a ≠ 0` and `∃b ≠ 0, a · b = 0`
#   (i.e. `a` appears on the LEFT of the zero product `a · b = 0`).
# - `check_right_zero_divisor(b, a)`: checks `a ≠ 0` and `∃b ≠ 0, b · a = 0`
#   (i.e. `a` appears on the RIGHT of the zero product `b · a = 0`).

# ---------------------------------------------------------------------------
# 1. Left & Right Zero Divisors
# ---------------------------------------------------------------------------

"""
    ZeroDivisorWitness

Witness record for left or right zero-divisor checking with explicit product direction.
- `direction`: `:left_factor` (`a · witness = 0`) or `:right_factor` (`witness · a = 0`)
- `status`: `:ZERO_DIVISOR`, `:NOT_ZERO_DIVISOR`, `:ZERO_ELEMENT`, `:UNKNOWN`
"""
struct ZeroDivisorWitness
    element::Any
    direction::Symbol
    status::Symbol
    witness::Any
    product_value::Any
    evidence::RingPropertyEvidence
end

function _check_zero_divisor_dir(b::RingRoleBindings, a, direction::Symbol; budget::Int = 100_000)::ZeroDivisorWitness
    b.carrier.is_valid_element(a) ||
        throw(ArgumentError("Element $(repr(a)) is not valid in carrier $(b.carrier.carrier.decl.semantic_key)"))
    eq_a0 = _r_eq(b, a, b.zero_val)
    if eq_a0 == :EQUAL
        ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
            :REFUTED, :computational, "element check in $(b.ring_name)", a,
            "Element is 0; by convention nonzero zero-divisors require a ≠ 0.", b.fingerprint)
        return ZeroDivisorWitness(a, direction, :ZERO_ELEMENT, nothing, nothing, ev)
    elseif eq_a0 == :UNKNOWN
        ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
            :UNKNOWN, :unknown, "element check in $(b.ring_name)", a,
            "Cannot decide whether a = 0.", b.fingerprint)
        return ZeroDivisorWitness(a, direction, :UNKNOWN, nothing, nothing, ev)
    end

    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
            :UNKNOWN, :unknown, "incomplete or undecidable carrier $(b.ring_name)", a,
            "Cannot exhaustively check for zero-divisor witnesses without complete finite enumeration and decidable equality.", b.fingerprint)
        return ZeroDivisorWitness(a, direction, :UNKNOWN, nothing, nothing, ev)
    end

    saw_unknown = false
    steps = 0
    for w in b.carrier.elements
        steps += 1
        if steps > budget
            ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
                :BUDGET_EXHAUSTED, :finite_sample, "budget=$(budget) in $(b.ring_name)", a,
                "Search budget exhausted.", b.fingerprint)
            return ZeroDivisorWitness(a, direction, :UNKNOWN, nothing, nothing, ev)
        end
        eq_w0 = _r_eq(b, w, b.zero_val)
        eq_w0 == :EQUAL && continue
        if eq_w0 == :UNKNOWN
            saw_unknown = true
            continue
        end
        prod = direction == :left_factor ? _r_mul(b, a, w) : _r_mul(b, w, a)
        eq_p0 = _r_eq(b, prod, b.zero_val)
        if eq_p0 == :EQUAL
            dir_str = direction == :left_factor ? "a·b = 0" : "b·a = 0"
            ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
                :VERIFIED, :finite_model_verified,
                "complete finite carrier (n=$(length(b.carrier.elements))) of $(b.ring_name)",
                (a = a, b = w, direction = direction, product = prod),
                "Verified $(dir_str) with nonzero witness b = $(repr(w)).", b.fingerprint)
            return ZeroDivisorWitness(a, direction, :ZERO_DIVISOR, w, prod, ev)
        elseif eq_p0 == :UNKNOWN
            saw_unknown = true
        end
    end

    if saw_unknown
        ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
            :UNKNOWN, :finite_sample, "carrier with undecided equality", a,
            "Equality decider returned :UNKNOWN during witness search.", b.fingerprint)
        return ZeroDivisorWitness(a, direction, :UNKNOWN, nothing, nothing, ev)
    end

    n = length(b.carrier.elements)
    ev = RingPropertyEvidence(direction == :left_factor ? :left_zero_divisor : :right_zero_divisor,
        :REFUTED, :finite_model_verified,
        "complete finite carrier (n=$(n)) of $(b.ring_name)",
        (a = a, direction = direction),
        "Exhaustive check over all $(n) elements proved no nonzero witness exists.", b.fingerprint)
    return ZeroDivisorWitness(a, direction, :NOT_ZERO_DIVISOR, nothing, nothing, ev)
end

"""
    check_left_zero_divisor(b::RingRoleBindings, a; budget=100_000) -> ZeroDivisorWitness

Check whether `a ≠ 0` has a nonzero right annihilator `b ≠ 0` such that `a · b = 0`.
"""
check_left_zero_divisor(b::RingRoleBindings, a; budget::Int = 100_000) =
    _check_zero_divisor_dir(b, a, :left_factor; budget=budget)

"""
    check_right_zero_divisor(b::RingRoleBindings, a; budget=100_000) -> ZeroDivisorWitness

Check whether `a ≠ 0` has a nonzero left annihilator `b ≠ 0` such that `b · a = 0`.
"""
check_right_zero_divisor(b::RingRoleBindings, a; budget::Int = 100_000) =
    _check_zero_divisor_dir(b, a, :right_factor; budget=budget)

"""
    find_zero_divisors(b::RingRoleBindings; budget=100_000)

Enumerate all left zero divisors (`a · w = 0`) and right zero divisors (`w · a = 0`)
in a complete finite ring with decidable equality. Returns `:UNKNOWN` on incomplete carriers.
"""
function find_zero_divisors(b::RingRoleBindings; budget::Int = 100_000)
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:zero_divisors, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Zero-divisor enumeration requires complete finite enumeration and decidable equality.", b.fingerprint)
        return (status = :UNKNOWN, left = ZeroDivisorWitness[], right = ZeroDivisorWitness[], evidence = ev)
    end
    left_zds = ZeroDivisorWitness[]
    right_zds = ZeroDivisorWitness[]
    n = length(b.carrier.elements)
    per_elem = max(1, div(budget, max(1, 2 * n)))
    for a in b.carrier.elements
        lw = check_left_zero_divisor(b, a; budget=per_elem)
        rw = check_right_zero_divisor(b, a; budget=per_elem)
        if lw.status == :UNKNOWN || rw.status == :UNKNOWN
            ev = RingPropertyEvidence(:zero_divisors, :UNKNOWN, :finite_sample,
                "partial search in $(b.ring_name)", nothing,
                "Inconclusive zero-divisor check for $(repr(a)).", b.fingerprint)
            return (status = :UNKNOWN, left = left_zds, right = right_zds, evidence = ev)
        end
        lw.status == :ZERO_DIVISOR && push!(left_zds, lw)
        rw.status == :ZERO_DIVISOR && push!(right_zds, rw)
    end
    ev = RingPropertyEvidence(:zero_divisors, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(n)) of $(b.ring_name)",
        (left_count = length(left_zds), right_count = length(right_zds)),
        "Found $(length(left_zds)) left zero divisors and $(length(right_zds)) right zero divisors.", b.fingerprint)
    return (status = :VERIFIED, left = left_zds, right = right_zds, evidence = ev)
end

# ---------------------------------------------------------------------------
# 2. Nilpotent Elements (a^n = 0 for some n >= 1)
# ---------------------------------------------------------------------------

struct NilpotentResult
    element::Any
    status::Symbol                  # :NILPOTENT, :NOT_NILPOTENT, :UNKNOWN, :BUDGET_EXHAUSTED
    nilpotency_index::Union{Nothing, Int}
    cycle_detected::Bool
    power_trace::Vector{Any}
    evidence::RingPropertyEvidence
end

"""
    check_nilpotent(b::RingRoleBindings, a; max_power::Int=1024) -> NilpotentResult

Determine whether `a` is nilpotent (`∃n ≥ 1, a^n = 0`) via power iteration with
exact setoid cycle detection. On infinite/incomplete rings, failing to hit `0`
within `max_power` steps returns `:UNKNOWN` (NEVER `:NOT_NILPOTENT`).
"""
function check_nilpotent(b::RingRoleBindings, a; max_power::Int = 1024)::NilpotentResult
    b.carrier.is_valid_element(a) ||
        throw(ArgumentError("Element $(repr(a)) is not valid in carrier $(b.carrier.carrier.decl.semantic_key)"))
    if b.carrier.eq_decider === nothing
        ev = RingPropertyEvidence(:nilpotent, :UNKNOWN, :unknown,
            "undecidable equality in $(b.ring_name)", a,
            "Cannot decide whether a^n = 0 without an equality decider.", b.fingerprint)
        return NilpotentResult(a, :UNKNOWN, nothing, false, Any[], ev)
    end

    trace = Any[]
    cur = a
    limit = _r_is_complete_decidable(b) ? min(max_power, length(b.carrier.elements) + 1) : max_power

    for k in 1:limit
        eq0 = _r_eq(b, cur, b.zero_val)
        if eq0 == :EQUAL
            push!(trace, cur)
            ev = RingPropertyEvidence(:nilpotent, :VERIFIED, :computational,
                "power computation in $(b.ring_name)", (element = a, index = k),
                "Verified a^$(k) = 0 (minimal nilpotency index $(k)).", b.fingerprint)
            return NilpotentResult(a, :NILPOTENT, k, false, trace, ev)
        elseif eq0 == :UNKNOWN
            ev = RingPropertyEvidence(:nilpotent, :UNKNOWN, :finite_sample,
                "power computation in $(b.ring_name)", a,
                "Equality with 0 returned :UNKNOWN at power $(k).", b.fingerprint)
            return NilpotentResult(a, :UNKNOWN, nothing, false, trace, ev)
        end

        # Check for cycle in previously visited powers
        for prev in trace
            if _r_eq(b, cur, prev) == :EQUAL
                ev = RingPropertyEvidence(:nilpotent, :REFUTED, :computational,
                    "power cycle detection in $(b.ring_name)", (element = a, cycle_at = k),
                    "Power sequence entered a nonzero cycle at step $(k); element is provably not nilpotent.", b.fingerprint)
                return NilpotentResult(a, :NOT_NILPOTENT, nothing, true, trace, ev)
            end
        end
        push!(trace, cur)
        cur = _r_mul(b, cur, a)
    end

    status = _r_is_complete_decidable(b) ? :BUDGET_EXHAUSTED : :UNKNOWN
    ev = RingPropertyEvidence(:nilpotent, status, :finite_sample,
        "bounded search (max_power=$(limit)) in $(b.ring_name)", a,
        "Did not reach 0 or a cycle within $(limit) powers; cannot conclude non-nilpotency.", b.fingerprint)
    return NilpotentResult(a, status, nothing, false, trace, ev)
end

function find_nilpotents(b::RingRoleBindings; max_power::Int = 1024)
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:nilpotents, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Nilpotent enumeration requires complete finite enumeration and decidable equality.", b.fingerprint)
        return (status = :UNKNOWN, elements = NilpotentResult[], evidence = ev)
    end
    nils = NilpotentResult[]
    for a in b.carrier.elements
        r = check_nilpotent(b, a; max_power=max_power)
        if r.status == :UNKNOWN || r.status == :BUDGET_EXHAUSTED
            ev = RingPropertyEvidence(:nilpotents, r.status, :finite_sample,
                "partial search in $(b.ring_name)", a,
                "Inconclusive nilpotency check for $(repr(a)).", b.fingerprint)
            return (status = r.status, elements = nils, evidence = ev)
        end
        r.status == :NILPOTENT && push!(nils, r)
    end
    ev = RingPropertyEvidence(:nilpotents, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(length(b.carrier.elements))) of $(b.ring_name)",
        (count = length(nils),),
        "Found $(length(nils)) nilpotent elements in $(b.ring_name).", b.fingerprint)
    return (status = :VERIFIED, elements = nils, evidence = ev)
end

# ---------------------------------------------------------------------------
# 3. Idempotent Elements (a^2 = a)
# ---------------------------------------------------------------------------

struct IdempotentResult
    element::Any
    status::Symbol                  # :IDEMPOTENT, :NOT_IDEMPOTENT, :UNKNOWN
    is_trivial::Union{Bool, Nothing}
    complementary::Any              # 1 - a (when unital and idempotent)
    evidence::RingPropertyEvidence
end

"""
    check_idempotent(b::RingRoleBindings, a) -> IdempotentResult

Check whether `a · a = a`. If unital and idempotent, also computes the
complementary idempotent `1 - a` and checks whether `a` is trivial (`0` or `1`).
"""
function check_idempotent(b::RingRoleBindings, a)::IdempotentResult
    b.carrier.is_valid_element(a) ||
        throw(ArgumentError("Element $(repr(a)) is not valid in carrier $(b.carrier.carrier.decl.semantic_key)"))
    a2 = _r_mul(b, a, a)
    eq = _r_eq(b, a2, a)
    if eq == :UNKNOWN
        ev = RingPropertyEvidence(:idempotent, :UNKNOWN, :unknown,
            "element check in $(b.ring_name)", a,
            "Cannot decide whether a·a = a.", b.fingerprint)
        return IdempotentResult(a, :UNKNOWN, nothing, nothing, ev)
    elseif eq == :NOT_EQUAL
        ev = RingPropertyEvidence(:idempotent, :REFUTED, :computational,
            "element check in $(b.ring_name)", (a = a, a2 = a2),
            "Verified a·a ≠ a.", b.fingerprint)
        return IdempotentResult(a, :NOT_IDEMPOTENT, false, nothing, ev)
    else
        is_zero = (_r_eq(b, a, b.zero_val) == :EQUAL)
        is_one = b.has_one && (_r_eq(b, a, b.one_val) == :EQUAL)
        triv = is_zero || is_one
        comp = b.has_one ? _r_sub(b, b.one_val, a) : nothing
        ev = RingPropertyEvidence(:idempotent, :VERIFIED, :computational,
            "element check in $(b.ring_name)", (a = a, complementary = comp, is_trivial = triv),
            "Verified a·a = a.", b.fingerprint)
        return IdempotentResult(a, :IDEMPOTENT, triv, comp, ev)
    end
end

function find_idempotents(b::RingRoleBindings)
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:idempotents, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Idempotent enumeration requires complete finite enumeration and decidable equality.", b.fingerprint)
        return (status = :UNKNOWN, elements = IdempotentResult[], evidence = ev)
    end
    idems = IdempotentResult[]
    for a in b.carrier.elements
        r = check_idempotent(b, a)
        if r.status == :UNKNOWN
            ev = RingPropertyEvidence(:idempotents, :UNKNOWN, :finite_sample,
                "partial search in $(b.ring_name)", a,
                "Inconclusive idempotent check for $(repr(a)).", b.fingerprint)
            return (status = :UNKNOWN, elements = idems, evidence = ev)
        end
        r.status == :IDEMPOTENT && push!(idems, r)
    end
    ev = RingPropertyEvidence(:idempotents, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(length(b.carrier.elements))) of $(b.ring_name)",
        (count = length(idems),),
        "Found $(length(idems)) idempotent elements in $(b.ring_name).", b.fingerprint)
    return (status = :VERIFIED, elements = idems, evidence = ev)
end
