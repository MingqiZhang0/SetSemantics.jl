# Algebra Phase 3B — Prime Ideals, Maximal Ideals & Finite Ideal Enumeration.
#
# Constructive logic contracts explicitly respected:
# - Proper ideal in a unital ring: 1 ∉ I (hence in a zero ring where 1 = 0 ∈ I, NO ideal is proper!).
# - Prime ideal: proper ideal P with ∀a, b ∈ R, a·b ∈ P ⇒ (a ∈ P ∨ b ∈ P).
#   On failure, returns an explicit counterexample (a, b) with a ∉ P, b ∉ P, a·b ∈ P.
# - Maximal ideal: explicitly distinguishes:
#     (a) weak/classical maximality: no strictly larger proper ideal J with M ⊊ J ⊊ R
#     (b) constructive/effective maximality witness: ∀a ∈ R \ M, ∃r ∈ R, 1 - r·a ∈ M
#   Weak maximality is NEVER silently upgraded to a constructive inverse witness!

"""
    EffectiveIdeal

An ideal `I ⊆ R` of a commutative unital ring `b::RingRoleBindings`, with verified
ideal closure (`0 ∈ I`, additive closure, negation closure, ring absorption) and
properness (`1 ∉ I`).
"""
struct EffectiveIdeal
    bindings::RingRoleBindings
    elements::Vector{Any}
    generators::Vector{Any}
    is_ideal_verified::Bool
    is_proper::Bool
    name::String
    fingerprint::UInt64
end

is_in_ideal(I::EffectiveIdeal, x)::Symbol = _r_in_list(I.bindings, x, I.elements)

"""
    verify_effective_ideal(b::RingRoleBindings, elements::AbstractVector;
        name="I", budget=100_000) -> RingPropertyEvidence

Exhaustively verify that `elements ⊆ R` is a two-sided ideal of `b`:
- `0 ∈ I`
- ∀x, y ∈ I, x + y ∈ I and -x ∈ I
- ∀r ∈ R, ∀x ∈ I, r·x ∈ I and x·r ∈ I.
"""
function verify_effective_ideal(
        b::RingRoleBindings,
        elements::AbstractVector;
        name::String = "I",
        budget::Int = 100_000)::RingPropertyEvidence
    if !_r_is_complete_decidable(b)
        return RingPropertyEvidence(:ideal, :UNKNOWN, :unknown, b.ring_name, nothing,
            "Cannot exhaustively verify ideal axioms without complete finite ring.", b.fingerprint)
    end
    for x in elements
        b.carrier.is_valid_element(x) ||
            return RingPropertyEvidence(:ideal, :REFUTED, :finite_model_verified, b.ring_name, x,
                "Element $(repr(x)) is not valid in $(b.ring_name).", b.fingerprint)
    end
    elems = _r_dedup(b, elements)
    if _r_in_list(b, b.zero_val, elems) != :MEMBER
        return RingPropertyEvidence(:ideal, :REFUTED, :finite_model_verified, b.ring_name, :missing_zero,
            "Subset '$(name)' does not contain 0.", b.fingerprint)
    end
    steps = 0
    for x in elems
        nx = _r_neg(b, x)
        if _r_in_list(b, nx, elems) != :MEMBER
            return RingPropertyEvidence(:ideal, :REFUTED, :finite_model_verified, b.ring_name, (op=:neg, x=x),
                "Subset '$(name)' is not closed under negation on $(repr(x)).", b.fingerprint)
        end
        for y in elems
            steps += 1
            steps > budget && return RingPropertyEvidence(:ideal, :BUDGET_EXHAUSTED, :finite_sample,
                b.ring_name, nothing, "Budget exhausted.", b.fingerprint)
            if _r_in_list(b, _r_add(b, x, y), elems) != :MEMBER
                return RingPropertyEvidence(:ideal, :REFUTED, :finite_model_verified, b.ring_name, (op=:add, x=x, y=y),
                    "Subset '$(name)' is not closed under addition on ($(repr(x)), $(repr(y))).", b.fingerprint)
            end
        end
        for r in b.carrier.elements
            steps += 1
            steps > budget && return RingPropertyEvidence(:ideal, :BUDGET_EXHAUSTED, :finite_sample,
                b.ring_name, nothing, "Budget exhausted.", b.fingerprint)
            if _r_in_list(b, _r_mul(b, r, x), elems) != :MEMBER ||
               _r_in_list(b, _r_mul(b, x, r), elems) != :MEMBER
                return RingPropertyEvidence(:ideal, :REFUTED, :finite_model_verified, b.ring_name, (op=:absorb, r=r, x=x),
                    "Subset '$(name)' fails ring absorption on r=$(repr(r)), x=$(repr(x)).", b.fingerprint)
            end
        end
    end
    is_prop = b.has_one ? (_r_in_list(b, b.one_val, elems) == :NOT_MEMBER) : (length(elems) < length(b.carrier.elements))
    return RingPropertyEvidence(:ideal, :VERIFIED, :finite_model_verified,
        "complete finite ring $(b.ring_name) (|I|=$(length(elems)), proper=$(is_prop))",
        (size = length(elems), is_proper = is_prop),
        "Verified ideal axioms on '$(name)' (|I|=$(length(elems))).", b.fingerprint)
end

"""
    construct_effective_ideal(b::RingRoleBindings, generators::AbstractVector;
        name=nothing, budget=100_000) -> EffectiveIdeal

Generate the two-sided ideal `(g₁, …, gₖ)` in a complete finite ring `b` directly from
its effective operations (`+`, `-`, `*`), verify all ideal axioms, and determine properness (`1 ∉ I`).
"""
function construct_effective_ideal(
        b::RingRoleBindings,
        generators::AbstractVector;
        name::Union{Nothing, String} = nothing,
        budget::Int = 100_000)::EffectiveIdeal
    _r_is_complete_decidable(b) ||
        throw(ArgumentError("construct_effective_ideal requires a complete finite ring with decidable equality"))
    for g in generators
        b.carrier.is_valid_element(g) ||
            throw(ArgumentError("Generator $(repr(g)) is not valid in $(b.ring_name)"))
    end
    gens = _r_dedup(b, generators)
    iname = name === nothing ? "($(join(string.(gens), ", ")))" : name

    # Closure under {0}, generators, negation, ring absorption (r*x and x*r), and addition
    elems = Any[b.zero_val]
    frontier = Any[]
    for g in gens
        if _r_in_list(b, g, elems) == :NOT_MEMBER
            push!(elems, g)
            push!(frontier, g)
        end
    end

    steps = 0
    while !isempty(frontier)
        next_f = Any[]
        for x in frontier
            # Negation
            nx = _r_neg(b, x)
            if _r_in_list(b, nx, elems) == :NOT_MEMBER
                push!(elems, nx); push!(next_f, nx)
            end
            # Ring absorption
            for r in b.carrier.elements
                steps += 1
                steps > budget && throw(ErrorException("Budget exhausted generating ideal $(iname)"))
                for p in (_r_mul(b, r, x), _r_mul(b, x, r))
                    if _r_in_list(b, p, elems) == :NOT_MEMBER
                        push!(elems, p); push!(next_f, p)
                    end
                end
            end
            # Additive closure with all existing elements
            for y in copy(elems)
                steps += 1
                steps > budget && throw(ErrorException("Budget exhausted generating ideal $(iname)"))
                s = _r_add(b, x, y)
                if _r_in_list(b, s, elems) == :NOT_MEMBER
                    push!(elems, s); push!(next_f, s)
                end
            end
        end
        frontier = next_f
    end

    ev = verify_effective_ideal(b, elems; name=iname, budget=budget)
    ev.status == :VERIFIED ||
        throw(ErrorException("Generated ideal '$(iname)' failed ideal verification: $(ev.explanation)"))
    is_prop = b.has_one ? (_r_in_list(b, b.one_val, elems) == :NOT_MEMBER) : (length(elems) < length(b.carrier.elements))
    fp = hash((:EffectiveIdeal, b.fingerprint, length(elems), iname))
    return EffectiveIdeal(b, elems, gens, true, is_prop, iname, fp)
end

"""
    PrimeIdealEvidence

Structured evidence for primality of an ideal `P ⊆ R`.
On refutation, `counterexample` holds `(a = a, b = b, product = ab)` with `a ∉ P`, `b ∉ P`, `ab ∈ P`
(or `:not_proper` / `:not_an_ideal`).
"""
struct PrimeIdealEvidence
    status::Symbol                  # :VERIFIED, :REFUTED, :UNKNOWN, :BUDGET_EXHAUSTED
    source::Symbol
    scope::String
    is_proper::Bool
    complement_mul_closed::Union{Bool, Nothing}
    counterexample::Any
    explanation::String
    ring_fingerprint::UInt64
    ideal_fingerprint::UInt64
end

"""
    check_prime_ideal(b::RingRoleBindings, I::EffectiveIdeal; budget=200_000) -> PrimeIdealEvidence

Check whether `I` is a prime ideal of commutative unital ring `b`:
1. Verifies `I` is bound to `b` and is a genuine ideal.
2. Verifies properness `1 ∉ I` (rejecting the whole ring and all ideals in a zero ring!).
3. Exhaustively checks `∀a, b ∈ R, a·b ∈ I ⇒ (a ∈ I ∨ b ∈ I)`, returning an explicit
   counterexample `(a, b, product)` if violated.
"""
function check_prime_ideal(
        b::RingRoleBindings,
        I::EffectiveIdeal;
        budget::Int = 200_000)::PrimeIdealEvidence
    I.bindings.fingerprint == b.fingerprint ||
        throw(ArgumentError("Ideal '$(I.name)' is bound to a different ring than '$(b.ring_name)'"))
    b.has_one ||
        return PrimeIdealEvidence(:UNKNOWN, :unknown, b.ring_name, false, nothing, :non_unital,
            "Prime ideal contract requires a unital ring.", b.fingerprint, I.fingerprint)
    # Independently re-verify ideal axioms!
    iev = verify_effective_ideal(b, I.elements; name=I.name, budget=budget)
    if iev.status != :VERIFIED
        return PrimeIdealEvidence(:REFUTED, :finite_model_verified, b.ring_name, false, nothing,
            (reason = :not_an_ideal, witness = iev.witness),
            "Subset '$(I.name)' is not a valid ideal: $(iev.explanation)", b.fingerprint, I.fingerprint)
    end
    # Check properness: 1 ∉ I (note: in zero ring 1 = 0 ∈ I, so NO ideal is proper!)
    if _r_in_list(b, b.one_val, I.elements) == :MEMBER
        return PrimeIdealEvidence(:REFUTED, :finite_model_verified, b.ring_name, false, false,
            (reason = :not_proper, one_val = b.one_val),
            "Ideal '$(I.name)' is not proper (1 ∈ $(I.name)); the whole ring (and any ideal in a zero ring) is never prime.",
            b.fingerprint, I.fingerprint)
    end

    elems = b.carrier.elements
    steps = 0
    for x in elems
        in_x = (_r_in_list(b, x, I.elements) == :MEMBER)
        in_x && continue
        for y in elems
            steps += 1
            if steps > budget
                return PrimeIdealEvidence(:BUDGET_EXHAUSTED, :finite_sample, "budget=$(budget)",
                    true, nothing, nothing, "Budget exhausted checking prime ideal condition.",
                    b.fingerprint, I.fingerprint)
            end
            in_y = (_r_in_list(b, y, I.elements) == :MEMBER)
            in_y && continue
            xy = _r_mul(b, x, y)
            if _r_in_list(b, xy, I.elements) == :MEMBER
                return PrimeIdealEvidence(:REFUTED, :finite_model_verified,
                    "complete finite ring $(b.ring_name)", true, false,
                    (a = x, b = y, product = xy),
                    "Not prime: $(repr(x)) ∉ $(I.name) and $(repr(y)) ∉ $(I.name), yet $(repr(x))·$(repr(y)) = $(repr(xy)) ∈ $(I.name).",
                    b.fingerprint, I.fingerprint)
            end
        end
    end

    return PrimeIdealEvidence(:VERIFIED, :finite_model_verified,
        "complete finite ring $(b.ring_name) (|R|=$(length(elems)), |P|=$(length(I.elements)))",
        true, true, nothing,
        "Verified $(I.name) is a proper prime ideal of $(b.ring_name); complement R\\$(I.name) is multiplicatively closed.",
        b.fingerprint, I.fingerprint)
end

"""
    prime_complement_multiplicative_set(b::RingRoleBindings, P::EffectiveIdeal; budget=200_000)
        -> MultiplicativeSet

Given a verified prime ideal `P ⊆ R`, construct the multiplicative set `S = R \\ P`
for localization at a prime ideal `R_P = (R \\ P)⁻¹R`.
"""
function prime_complement_multiplicative_set(
        b::RingRoleBindings,
        P::EffectiveIdeal;
        budget::Int = 200_000)::MultiplicativeSet
    pev = check_prime_ideal(b, P; budget=budget)
    pev.status == :VERIFIED ||
        throw(ArgumentError("Cannot form prime complement R\\$(P.name): $(pev.explanation)"))
    comp = Any[x for x in b.carrier.elements if _r_in_list(b, x, P.elements) == :NOT_MEMBER]
    return multiplicative_set(b, comp; name="$(b.ring_name)\\$(P.name)",
        origin=:prime_complement, require_zero_free=true, budget=budget)
end

"""
    MaximalIdealEvidence

Structured evidence for maximality of an ideal `M ⊆ R`.
Explicitly separates:
- `constructive_inverse_witnesses`: explicit pairs `(a, r)` for EVERY `a ∈ R \\ M` such
  that `1 - r·a ∈ M` (constructive proof that `R/M` is a field!).
- `has_strictly_larger_proper_ideal`: whether a strictly larger proper ideal `M ⊊ J ⊊ R` exists.
- `counterexample`: either a strictly larger proper ideal `EffectiveIdeal`, or a non-invertible
  element `a ∈ R \\ M`, or `:not_proper` / `:not_an_ideal`.
"""
struct MaximalIdealEvidence
    status::Symbol
    source::Symbol
    scope::String
    is_proper::Bool
    constructive_maximality_verified::Bool
    constructive_inverse_witnesses::Union{Nothing, Vector{Tuple{Any, Any}}}
    counterexample::Any
    explanation::String
    ring_fingerprint::UInt64
    ideal_fingerprint::UInt64
end

"""
    check_maximal_ideal(b::RingRoleBindings, M::EffectiveIdeal; budget=200_000)
        -> MaximalIdealEvidence

Check whether `M` is a maximal ideal of a complete finite commutative unital ring `b`
via the **constructive effective maximality witness**:
  `∀a ∈ R \\ M, ∃r ∈ R, 1 - r·a ∈ M`.
When this fails for some `a ∈ R \\ M`, constructs the strictly larger proper ideal
`J = M + (a)` (`M ⊊ J ⊊ R`) as an explicit refutation witness!
"""
function check_maximal_ideal(
        b::RingRoleBindings,
        M::EffectiveIdeal;
        budget::Int = 200_000)::MaximalIdealEvidence
    M.bindings.fingerprint == b.fingerprint ||
        throw(ArgumentError("Ideal '$(M.name)' is bound to a different ring than '$(b.ring_name)'"))
    b.has_one ||
        return MaximalIdealEvidence(:UNKNOWN, :unknown, b.ring_name, false, false, nothing, :non_unital,
            "Maximal ideal contract requires a unital ring.", b.fingerprint, M.fingerprint)
    iev = verify_effective_ideal(b, M.elements; name=M.name, budget=budget)
    if iev.status != :VERIFIED
        return MaximalIdealEvidence(:REFUTED, :finite_model_verified, b.ring_name, false, false, nothing,
            (reason = :not_an_ideal, witness = iev.witness),
            "Subset '$(M.name)' is not a valid ideal: $(iev.explanation)", b.fingerprint, M.fingerprint)
    end
    if _r_in_list(b, b.one_val, M.elements) == :MEMBER
        return MaximalIdealEvidence(:REFUTED, :finite_model_verified, b.ring_name, false, false, nothing,
            (reason = :not_proper, one_val = b.one_val),
            "Ideal '$(M.name)' is not proper (1 ∈ $(M.name)); the whole ring (and any ideal in a zero ring) is never maximal.",
            b.fingerprint, M.fingerprint)
    end

    elems = b.carrier.elements
    witnesses = Tuple{Any, Any}[]
    steps = 0
    for a in elems
        _r_in_list(b, a, M.elements) == :MEMBER && continue
        found_r = nothing
        for r in elems
            steps += 1
            if steps > budget
                return MaximalIdealEvidence(:BUDGET_EXHAUSTED, :finite_sample, "budget=$(budget)",
                    true, false, nothing, nothing, "Budget exhausted searching for constructive inverse witness.",
                    b.fingerprint, M.fingerprint)
            end
            diff = _r_sub(b, b.one_val, _r_mul(b, r, a))
            if _r_in_list(b, diff, M.elements) == :MEMBER
                found_r = r
                break
            end
        end
        if found_r === nothing
            # Construct strictly larger proper ideal J = M + (a) as explicit witness!
            J = construct_effective_ideal(b, vcat(M.generators, Any[a]);
                name="$(M.name)+($(repr(a)))", budget=budget)
            return MaximalIdealEvidence(:REFUTED, :finite_model_verified,
                "complete finite ring $(b.ring_name)", true, false, nothing,
                (non_invertible_element = a, strictly_larger_proper_ideal = J),
                "Not maximal: for a = $(repr(a)) ∉ $(M.name), no r ∈ R satisfies 1 - r·a ∈ $(M.name); $(J.name) (|J|=$(length(J.elements))) is a strictly larger proper ideal.",
                b.fingerprint, M.fingerprint)
        end
        push!(witnesses, (a, found_r))
    end

    return MaximalIdealEvidence(:VERIFIED, :finite_model_verified,
        "complete finite ring $(b.ring_name) (|R|=$(length(elems)), |M|=$(length(M.elements)))",
        true, true, witnesses, nothing,
        "Verified constructive maximality of $(M.name): found explicit r ∈ R with 1 - r·a ∈ $(M.name) for all $(length(witnesses)) elements outside $(M.name).",
        b.fingerprint, M.fingerprint)
end

"""
    enumerate_finite_ideals(b::RingRoleBindings; max_ideals=256, budget=200_000)
        -> Vector{EffectiveIdeal}

Budgeted enumeration of all ideals of a small complete finite commutative ring `b`,
built by closing principal ideals and pairwise sums of ideals.
"""
function enumerate_finite_ideals(
        b::RingRoleBindings;
        max_ideals::Int = 256,
        budget::Int = 200_000)::Vector{EffectiveIdeal}
    _r_is_complete_decidable(b) ||
        throw(ArgumentError("enumerate_finite_ideals requires a complete finite ring"))
    ideals = EffectiveIdeal[]
    function _same_ideal(I1::EffectiveIdeal, I2::EffectiveIdeal)::Bool
        length(I1.elements) == length(I2.elements) || return false
        return all(x -> _r_in_list(b, x, I2.elements) == :MEMBER, I1.elements)
    end
    function _add_ideal!(I::EffectiveIdeal)::Bool
        any(J -> _same_ideal(I, J), ideals) && return false
        length(ideals) >= max_ideals && throw(ErrorException("max_ideals ($(max_ideals)) budget reached"))
        push!(ideals, I)
        return true
    end

    # Start with principal ideals (a) for all a ∈ R
    for a in b.carrier.elements
        _add_ideal!(construct_effective_ideal(b, Any[a]; budget=budget))
    end
    # Close under ideal sums I + J
    idx = 1
    while idx <= length(ideals)
        I = ideals[idx]
        for j in 1:length(ideals)
            J = ideals[j]
            combined = construct_effective_ideal(b, vcat(I.generators, J.generators); budget=budget)
            _add_ideal!(combined)
        end
        idx += 1
    end
    return ideals
end
