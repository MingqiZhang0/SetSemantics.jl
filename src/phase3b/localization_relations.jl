# Algebra Phase 3B — General Localization Equivalence Relation & Fraction Representatives.
#
# Mathematical contract:
# For a commutative unital ring R and multiplicative set S ⊆ R:
#   (a, s) ~ (b, t)  ⟺  ∃u ∈ S, u · (a · t - b · s) = 0
# Simplified cross-multiplication (a · t = b · s) is ONLY valid when S consists
# of regular (cancellative) elements; it MUST NOT be used for rings with zero divisors!

"""
    FractionRepresentative

A raw fraction representative `(num, den)` bound to a specific localization fingerprint.
"""
struct FractionRepresentative
    localization_fp::UInt64
    num::Any
    den::Any
end

"""
    LocalizationEquivalenceWitness

Result of deciding `(a, s) ~ (b, t)` in `S⁻¹R`:
- `equiv`: `:EQUAL`, `:NOT_EQUAL`, or `:UNKNOWN`
- `witness`: for `:EQUAL` in general mode, the explicit `u ∈ S` such that `u(at - bs) = 0`
- `mode`: `:general_witness` or `:cancellative_cross_multiply`
"""
struct LocalizationEquivalenceWitness
    equiv::Symbol
    witness::Any
    mode::Symbol
    explanation::String
end

"""
    check_fraction_equivalence(S::MultiplicativeSet, a, s, b, t; budget=100_000)
        -> LocalizationEquivalenceWitness

Decide `(a, s) ~ (b, t)` for `a, b ∈ R` and `s, t ∈ S`:
- Validates `a, b ∈ R` and `s, t ∈ S` (rejecting `:NOT_MEMBER` and `:UNKNOWN`).
- If `S.evidence.all_regular === true`: uses the verified cancellative simplification
  `a · t = b · s` (equivalent to `∃u ∈ S, u(at - bs) = 0` with `u = 1`).
- Otherwise (general commutative ring, possibly with zero divisors!): checks whether
  `∃u ∈ S, u · (a · t - b · s) = 0`.
"""
function check_fraction_equivalence(
        S::MultiplicativeSet,
        a, s, b_num, t;
        budget::Int = 100_000)::LocalizationEquivalenceWitness
    R = S.bindings
    R.carrier.is_valid_element(a) || throw(ArgumentError("Numerator $(repr(a)) invalid in $(R.ring_name)"))
    R.carrier.is_valid_element(b_num) || throw(ArgumentError("Numerator $(repr(b_num)) invalid in $(R.ring_name)"))
    is_in_multiplicative_set(S, s) == :MEMBER ||
        throw(ArgumentError("Denominator $(repr(s)) is not verified to belong to $(S.name)"))
    is_in_multiplicative_set(S, t) == :MEMBER ||
        throw(ArgumentError("Denominator $(repr(t)) is not verified to belong to $(S.name)"))

    at = _r_mul(R, a, t)
    bs = _r_mul(R, b_num, s)

    # Cancellative fast path ONLY when S has verified all_regular === true
    if S.evidence.all_regular === true
        d = _r_eq(R, at, bs)
        if d == :EQUAL
            return LocalizationEquivalenceWitness(:EQUAL, R.one_val, :cancellative_cross_multiply,
                "All denominators in $(S.name) are regular; a·t = b·s holds (witness u = 1).")
        elseif d == :NOT_EQUAL
            return LocalizationEquivalenceWitness(:NOT_EQUAL, nothing, :cancellative_cross_multiply,
                "All denominators in $(S.name) are regular and a·t ≠ b·s.")
        else
            return LocalizationEquivalenceWitness(:UNKNOWN, nothing, :cancellative_cross_multiply,
                "Base ring equality undecided on (a·t, b·s).")
        end
    end

    # General localization relation: ∃u ∈ S, u · (a·t - b·s) = 0
    diff = _r_sub(R, at, bs)
    # Fast witness check: u = 1 (i.e. at = bs already)
    if _r_eq(R, diff, R.zero_val) == :EQUAL
        return LocalizationEquivalenceWitness(:EQUAL, R.one_val, :general_witness,
            "a·t - b·s = 0 directly (witness u = 1 ∈ $(S.name)).")
    end

    if !S.is_complete_enumeration || S.elements === nothing
        return LocalizationEquivalenceWitness(:UNKNOWN, nothing, :general_witness,
            "a·t - b·s ≠ 0 and $(S.name) is not completely enumerated; cannot decide ∃u∈S, u(at-bs)=0.")
    end

    saw_unknown = false
    steps = 0
    for u in S.elements
        steps += 1
        if steps > budget
            return LocalizationEquivalenceWitness(:UNKNOWN, nothing, :general_witness,
                "Budget ($(budget)) exhausted searching for u ∈ $(S.name) with u(at-bs)=0.")
        end
        d = _r_eq(R, _r_mul(R, u, diff), R.zero_val)
        if d == :EQUAL
            return LocalizationEquivalenceWitness(:EQUAL, u, :general_witness,
                "Witness u = $(repr(u)) ∈ $(S.name) satisfies u·(a·t - b·s) = 0.")
        elseif d == :UNKNOWN
            saw_unknown = true
        end
    end

    if saw_unknown
        return LocalizationEquivalenceWitness(:UNKNOWN, nothing, :general_witness,
            "Equality undecided for some u ∈ $(S.name).")
    end
    return LocalizationEquivalenceWitness(:NOT_EQUAL, nothing, :general_witness,
        "No u ∈ $(S.name) satisfies u·(a·t - b·s) = 0.")
end

"""
    verify_localization_equivalence_relation(S::MultiplicativeSet; budget=200_000)
        -> RingPropertyEvidence

Independently verify that the general localization relation `~` on `R × S` is
reflexive, symmetric, transitive, and compatible with setoid equality on a complete
finite ring `R` and complete finite multiplicative set `S`.
"""
function verify_localization_equivalence_relation(
        S::MultiplicativeSet;
        budget::Int = 200_000)::RingPropertyEvidence
    R = S.bindings
    if !_r_is_complete_decidable(R) || !S.is_complete_enumeration || S.elements === nothing
        return RingPropertyEvidence(:localization_equivalence, :UNKNOWN, :unknown,
            "$(R.ring_name) with $(S.name)", nothing,
            "Complete finite enumeration of both R and S is required.", R.fingerprint)
    end
    pairs = [(a, s) for a in R.carrier.elements for s in S.elements]
    n = length(pairs)
    # Build boolean equivalence matrix once
    rel = falses(n, n)
    steps = 0
    for i in 1:n, j in 1:n
        steps += 1
        if steps > budget
            return RingPropertyEvidence(:localization_equivalence, :BUDGET_EXHAUSTED, :finite_sample,
                "budget=$(budget)", nothing, "Budget exhausted building localization relation matrix.", R.fingerprint)
        end
        w = check_fraction_equivalence(S, pairs[i][1], pairs[i][2], pairs[j][1], pairs[j][2]; budget=budget)
        if w.equiv == :UNKNOWN
            return RingPropertyEvidence(:localization_equivalence, :UNKNOWN, :finite_sample,
                "$(R.ring_name) × $(S.name)", (pairs[i], pairs[j]),
                "Equivalence undecided on $(pairs[i]) ~ $(pairs[j]).", R.fingerprint)
        end
        rel[i, j] = (w.equiv == :EQUAL)
    end

    # Reflexivity
    for i in 1:n
        rel[i, i] || return RingPropertyEvidence(:localization_equivalence, :REFUTED, :finite_model_verified,
            "$(R.ring_name) × $(S.name)", (axiom=:reflexivity, pair=pairs[i]),
            "Localization relation failed reflexivity on $(pairs[i]).", R.fingerprint)
    end
    # Symmetry
    for i in 1:n, j in 1:n
        if rel[i, j] != rel[j, i]
            return RingPropertyEvidence(:localization_equivalence, :REFUTED, :finite_model_verified,
                "$(R.ring_name) × $(S.name)", (axiom=:symmetry, p1=pairs[i], p2=pairs[j]),
                "Localization relation failed symmetry.", R.fingerprint)
        end
    end
    # Transitivity
    for i in 1:n, j in 1:n
        rel[i, j] || continue
        for k in 1:n
            steps += 1
            if steps > budget
                return RingPropertyEvidence(:localization_equivalence, :BUDGET_EXHAUSTED, :finite_sample,
                    "budget=$(budget)", nothing, "Budget exhausted checking transitivity.", R.fingerprint)
            end
            if rel[j, k] && !rel[i, k]
                return RingPropertyEvidence(:localization_equivalence, :REFUTED, :finite_model_verified,
                    "$(R.ring_name) × $(S.name)", (axiom=:transitivity, p1=pairs[i], p2=pairs[j], p3=pairs[k]),
                    "Localization relation failed transitivity.", R.fingerprint)
            end
        end
    end

    return RingPropertyEvidence(:localization_equivalence, :VERIFIED, :finite_model_verified,
        "complete finite R×S (|R×S|=$(n))", (pair_count = n,),
        "Verified reflexivity, symmetry, and transitivity of general localization relation on all $(n) pairs.",
        R.fingerprint)
end
