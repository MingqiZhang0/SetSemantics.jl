# Algebra Phase 3B — Multiplicative Sets (Multiplicatively Closed Subsets of Commutative Unital Rings).
#
# Mathematical contract:
# Given a commutative unital ring R, a subset S ⊆ R is a multiplicative set iff:
#   1. 1 ∈ S
#   2. ∀s, t ∈ S, s · t ∈ S
# We explicitly distinguish:
#   - general multiplicative sets (may contain 0, yielding the zero ring localization)
#   - zero-free multiplicative sets (0 ∉ S)
#   - regular multiplicative sets (every s ∈ S is a non-zero-divisor: ∀a∈R, sa = 0 ⇒ a = 0)
#   - unit multiplicative sets (S ⊆ R×)
#   - nonzero element sets R\{0} (only multiplicatively closed when R has no zero divisors!)

const VALID_MSET_MEMBERSHIP = (:MEMBER, :NOT_MEMBER, :UNKNOWN)

"""
    MultiplicativeSetEvidence

Structured mathematical evidence for a multiplicative set `S ⊆ R`, bound to the
base ring's fingerprint and explicitly distinguishing complete finite verification
from infinite/assumed or refuted membership.
"""
struct MultiplicativeSetEvidence
    status::Symbol                  # :VERIFIED, :REFUTED, :UNKNOWN, :INCONCLUSIVE, :UNSUPPORTED, :BUDGET_EXHAUSTED
    source::Symbol                  # :kernel_checked, :theory_axiom, :finite_model_verified, :finite_sample, :computational, :unknown
    scope::String
    contains_one::Union{Bool, Nothing}
    closed_under_mul::Union{Bool, Nothing}
    contains_zero::Union{Bool, Nothing}
    all_regular::Union{Bool, Nothing}
    all_units::Union{Bool, Nothing}
    is_complete_enumeration::Bool
    origin::Symbol                  # :explicit_elements, :generated, :units, :nonzero, :prime_complement, :predicate
    witness::Any
    explanation::String
    ring_fingerprint::UInt64

    function MultiplicativeSetEvidence(
            status::Symbol,
            source::Symbol,
            scope::String,
            contains_one::Union{Bool, Nothing},
            closed_under_mul::Union{Bool, Nothing},
            contains_zero::Union{Bool, Nothing},
            all_regular::Union{Bool, Nothing},
            all_units::Union{Bool, Nothing},
            is_complete_enumeration::Bool,
            origin::Symbol,
            witness::Any,
            explanation::String,
            ring_fingerprint::UInt64)
        status in VALID_RING_PROPERTY_STATUSES ||
            throw(ArgumentError("Invalid multiplicative set evidence status: $(status)"))
        source in VALID_RING_EVIDENCE_SOURCES ||
            throw(ArgumentError("Invalid multiplicative set evidence source: $(source)"))
        return new(status, source, scope, contains_one, closed_under_mul, contains_zero,
            all_regular, all_units, is_complete_enumeration, origin, witness, explanation, ring_fingerprint)
    end
end

"""
    MultiplicativeSet

Effective representation of a multiplicatively closed subset `S ⊆ R` of a commutative
unital ring `R`, bound to `bindings::RingRoleBindings` via `ring_fingerprint`.
Plain Julia callbacks do not automatically qualify as multiplicative sets without
explicit verification or declared mathematical evidence.
"""
struct MultiplicativeSet
    bindings::RingRoleBindings
    membership_fn::Function              # x -> :MEMBER | :NOT_MEMBER | :UNKNOWN
    elements::Union{Nothing, Vector{Any}}
    is_complete_enumeration::Bool
    generators::Vector{Any}
    name::String
    evidence::MultiplicativeSetEvidence
    fingerprint::UInt64
end

function _normalize_mset_decision(d)::Symbol
    if d === true || d == :MEMBER || d == :EQUAL
        return :MEMBER
    elseif d === false || d == :NOT_MEMBER || d == :NOT_EQUAL
        return :NOT_MEMBER
    elseif d == :UNKNOWN
        return :UNKNOWN
    else
        throw(ArgumentError("Multiplicative set membership predicate must return Bool or :MEMBER/:NOT_MEMBER/:UNKNOWN, got $(repr(d))"))
    end
end

"""
    is_in_multiplicative_set(S::MultiplicativeSet, x) -> Symbol

Decide whether `x ∈ S`, returning `:MEMBER`, `:NOT_MEMBER`, or `:UNKNOWN`.
Validates that `x` belongs to the base ring carrier first.
"""
function is_in_multiplicative_set(S::MultiplicativeSet, x)::Symbol
    S.bindings.carrier.is_valid_element(x) ||
        throw(ArgumentError("Element $(repr(x)) is not valid in base ring $(S.bindings.ring_name)"))
    return _normalize_mset_decision(S.membership_fn(x))
end

function _mset_fingerprint(b::RingRoleBindings, elems, is_complete::Bool, gens::Vector{Any}, name::String)::UInt64
    return hash((:MultiplicativeSet, b.fingerprint, is_complete, elems, gens, name))
end

# Deduplicate elements up to base ring equality
function _r_dedup(b::RingRoleBindings, xs::AbstractVector)
    out = Any[]
    for x in xs
        if !any(y -> _r_eq(b, x, y) == :EQUAL, out)
            push!(out, x)
        end
    end
    return out
end

function _r_in_list(b::RingRoleBindings, x, xs::AbstractVector)::Symbol
    saw_unknown = false
    for y in xs
        d = _r_eq(b, x, y)
        if d == :EQUAL
            return :MEMBER
        elseif d == :UNKNOWN
            saw_unknown = true
        end
    end
    return saw_unknown ? :UNKNOWN : :NOT_MEMBER
end

"""
    verify_multiplicative_set(b::RingRoleBindings, elements::AbstractVector;
        origin=:explicit_elements, budget=100_000) -> MultiplicativeSetEvidence

Exhaustively verify whether a finite subset `elements ⊆ R` is a multiplicative set
in a commutative unital ring `b`:
- `b.has_one` must be true
- all elements must be valid in `b.carrier`
- `1 ∈ S`
- `∀s, t ∈ S, s · t ∈ S`
Also computes `contains_zero`, `all_regular` (whether every `s ∈ S` is a non-zero-divisor),
and `all_units` (whether every `s ∈ S` is a unit in `R`) when `b` is a complete finite ring.
"""
function verify_multiplicative_set(
        b::RingRoleBindings,
        elements::AbstractVector;
        origin::Symbol = :explicit_elements,
        budget::Int = 100_000)::MultiplicativeSetEvidence
    if !b.has_one
        return MultiplicativeSetEvidence(:UNSUPPORTED, :unknown, b.ring_name,
            false, nothing, nothing, nothing, nothing, false, origin, nothing,
            "Multiplicative sets require a unital ring (has_one=true).", b.fingerprint)
    end
    for x in elements
        if !b.carrier.is_valid_element(x)
            return MultiplicativeSetEvidence(:REFUTED, :finite_model_verified, b.ring_name,
                nothing, nothing, nothing, nothing, nothing, false, origin, x,
                "Element $(repr(x)) is not a valid element of $(b.ring_name).", b.fingerprint)
        end
    end

    elems = _r_dedup(b, elements)
    m = length(elems)

    # Check 1 ∈ S
    has_one_mem = _r_in_list(b, b.one_val, elems)
    if has_one_mem == :UNKNOWN
        return MultiplicativeSetEvidence(:UNKNOWN, :finite_sample, b.ring_name,
            nothing, nothing, nothing, nothing, nothing, false, origin, b.one_val,
            "Equality undecided when checking 1 ∈ S.", b.fingerprint)
    elseif has_one_mem == :NOT_MEMBER
        return MultiplicativeSetEvidence(:REFUTED, :finite_model_verified, "subset of $(b.ring_name) (|S|=$(m))",
            false, nothing, _r_in_list(b, b.zero_val, elems) == :MEMBER, nothing, nothing,
            true, origin, (missing = :one, one_val = b.one_val),
            "Subset does not contain multiplicative identity 1 = $(repr(b.one_val)).", b.fingerprint)
    end

    # Check 0 ∈ S
    has_zero_mem = _r_in_list(b, b.zero_val, elems)
    contains_zero = has_zero_mem == :MEMBER ? true : (has_zero_mem == :NOT_MEMBER ? false : nothing)

    # Check multiplicative closure ∀s, t ∈ S, s·t ∈ S
    steps = 0
    for s in elems, t in elems
        steps += 1
        if steps > budget
            return MultiplicativeSetEvidence(:BUDGET_EXHAUSTED, :finite_sample, "budget=$(budget)",
                true, nothing, contains_zero, nothing, nothing, false, origin, nothing,
                "Budget exhausted while checking multiplicative closure.", b.fingerprint)
        end
        prod = _r_mul(b, s, t)
        mem = _r_in_list(b, prod, elems)
        if mem == :UNKNOWN
            return MultiplicativeSetEvidence(:UNKNOWN, :finite_sample, b.ring_name,
                true, nothing, contains_zero, nothing, nothing, false, origin, (s = s, t = t, prod = prod),
                "Equality undecided when checking s·t ∈ S.", b.fingerprint)
        elseif mem == :NOT_MEMBER
            return MultiplicativeSetEvidence(:REFUTED, :finite_model_verified, "subset of $(b.ring_name) (|S|=$(m))",
                true, false, contains_zero, nothing, nothing, true, origin,
                (s = s, t = t, product = prod),
                "Not closed under multiplication: $(repr(s)) · $(repr(t)) = $(repr(prod)) ∉ S.", b.fingerprint)
        end
    end

    # Check regularity and unit status if R is complete finite with decidable equality
    all_regular = nothing
    all_units = nothing
    if _r_is_complete_decidable(b)
        is_reg = true
        is_un = true
        for s in elems
            # Regular iff ∀a∈R, s·a = 0 ⇒ a = 0
            if is_reg
                for a in b.carrier.elements
                    if _r_eq(b, a, b.zero_val) != :EQUAL && _r_eq(b, _r_mul(b, s, a), b.zero_val) == :EQUAL
                        is_reg = false
                        break
                    end
                end
            end
            if is_un
                uw = check_unit(b, s; budget=budget)
                if uw.status != :UNIT
                    is_un = false
                end
            end
        end
        all_regular = is_reg
        all_units = is_un
    end

    return MultiplicativeSetEvidence(:VERIFIED, :finite_model_verified,
        "complete finite subset (|S|=$(m)) of $(b.ring_name)",
        true, true, contains_zero, all_regular, all_units, true, origin,
        (size = m, contains_zero = contains_zero, all_regular = all_regular, all_units = all_units),
        "Verified 1 ∈ S and multiplicative closure on all $(m) elements of S.", b.fingerprint)
end

"""
    multiplicative_set(b::RingRoleBindings, elements::AbstractVector;
        name="S", origin=:explicit_elements, require_zero_free=false, budget=100_000)
        -> MultiplicativeSet

Construct a verified finite `MultiplicativeSet` from an explicit list of elements.
Throws `ArgumentError` if `1 ∉ S`, if `S` is not closed under multiplication, or if
`require_zero_free=true` and `0 ∈ S`.
"""
function multiplicative_set(
        b::RingRoleBindings,
        elements::AbstractVector;
        name::String = "S",
        origin::Symbol = :explicit_elements,
        require_zero_free::Bool = false,
        budget::Int = 100_000)::MultiplicativeSet
    ev = verify_multiplicative_set(b, elements; origin=origin, budget=budget)
    ev.status == :VERIFIED ||
        throw(ArgumentError("Invalid multiplicative set '$(name)' in $(b.ring_name): $(ev.explanation)"))
    if require_zero_free && ev.contains_zero === true
        throw(ArgumentError("Multiplicative set '$(name)' contains 0, which is disallowed when require_zero_free=true"))
    end
    elems = _r_dedup(b, elements)
    mem_fn = x -> _r_in_list(b, x, elems)
    fp = _mset_fingerprint(b, elems, true, elems, name)
    return MultiplicativeSet(b, mem_fn, elems, true, copy(elems), name, ev, fp)
end

"""
    multiplicative_set(b::RingRoleBindings, membership_fn::Function;
        name="S", generators=Any[], evidence::MultiplicativeSetEvidence) -> MultiplicativeSet

Construct a general (possibly infinite) `MultiplicativeSet` from a membership predicate
and explicit `MultiplicativeSetEvidence` bound to `b.fingerprint`.
Never silently promotes an unverified Julia callback to `:VERIFIED`.
"""
function multiplicative_set(
        b::RingRoleBindings,
        membership_fn::Function;
        name::String = "S",
        generators::AbstractVector = Any[],
        elements::Union{Nothing, Vector{Any}} = nothing,
        is_complete_enumeration::Bool = false,
        evidence::MultiplicativeSetEvidence)::MultiplicativeSet
    evidence.ring_fingerprint == b.fingerprint ||
        throw(ArgumentError("MultiplicativeSetEvidence fingerprint does not match base ring $(b.ring_name)"))
    if is_complete_enumeration && elements === nothing
        throw(ArgumentError("is_complete_enumeration=true requires explicit elements"))
    end
    gens = Any[g for g in generators]
    fp = _mset_fingerprint(b, elements, is_complete_enumeration, gens, name)
    return MultiplicativeSet(b, x -> _normalize_mset_decision(membership_fn(x)),
        elements, is_complete_enumeration, gens, name, evidence, fp)
end

"""
    generate_multiplicative_set(b::RingRoleBindings, generators::AbstractVector;
        name=nothing, budget=100_000) -> MultiplicativeSet

Generate the multiplicative set `S = ⟨generators⟩ = {1} ∪ {products of generators}` in `b`.
- On a complete finite ring with decidable equality: exhaustively computes the full
  multiplicative closure and returns a `:VERIFIED` complete finite `MultiplicativeSet`.
- On an infinite/incomplete ring: computes finite sample powers up to `budget` WITHOUT
  pretending the sample is the complete set (`is_complete_enumeration=false`, `status=:UNKNOWN`
  unless a specialized predicate is provided).
"""
function generate_multiplicative_set(
        b::RingRoleBindings,
        generators::AbstractVector;
        name::Union{Nothing, String} = nothing,
        budget::Int = 100_000)::MultiplicativeSet
    b.has_one || throw(ArgumentError("Cannot generate multiplicative set in non-unital ring $(b.ring_name)"))
    for g in generators
        b.carrier.is_valid_element(g) ||
            throw(ArgumentError("Generator $(repr(g)) is not a valid element of $(b.ring_name)"))
    end
    gens = _r_dedup(b, generators)
    sname = name === nothing ? "⟨$(join(string.(gens), ", "))⟩" : name

    if !_r_is_complete_decidable(b)
        # Honest infinite/incomplete handling: do NOT claim a finite power sample is complete!
        mem_fn = x -> begin
            if _r_eq(b, x, b.one_val) == :EQUAL
                return :MEMBER
            end
            for g in gens
                if _r_eq(b, x, g) == :EQUAL
                    return :MEMBER
                end
            end
            return :UNKNOWN
        end
        ev = MultiplicativeSetEvidence(:UNKNOWN, :unknown,
            "incomplete/infinite ring $(b.ring_name)",
            true, true, nothing, nothing, nothing, false, :generated,
            (generators = gens,),
            "Generated multiplicative set over non-finite/incomplete ring; full enumeration is not available.",
            b.fingerprint)
        fp = _mset_fingerprint(b, nothing, false, gens, sname)
        return MultiplicativeSet(b, mem_fn, nothing, false, gens, sname, ev, fp)
    end

    # Complete finite ring: BFS multiplicative closure starting from {1}
    closure = Any[b.one_val]
    frontier = Any[b.one_val]
    # Add generators directly into closure/frontier
    for g in gens
        if _r_in_list(b, g, closure) == :NOT_MEMBER
            push!(closure, g)
            push!(frontier, g)
        end
    end

    steps = 0
    while !isempty(frontier)
        next_frontier = Any[]
        for x in frontier
            for g in gens
                steps += 1
                if steps > budget
                    throw(ErrorException("Budget ($(budget)) exhausted while generating multiplicative set $(sname)"))
                end
                p1 = _r_mul(b, x, g)
                if _r_in_list(b, p1, closure) == :NOT_MEMBER
                    push!(closure, p1)
                    push!(next_frontier, p1)
                end
                p2 = _r_mul(b, g, x)
                if _r_in_list(b, p2, closure) == :NOT_MEMBER
                    push!(closure, p2)
                    push!(next_frontier, p2)
                end
            end
        end
        frontier = next_frontier
    end

    ev = verify_multiplicative_set(b, closure; origin=:generated, budget=budget)
    ev.status == :VERIFIED ||
        throw(ErrorException("Internal verification failed for generated multiplicative set $(sname): $(ev.explanation)"))
    mem_fn = x -> _r_in_list(b, x, closure)
    fp = _mset_fingerprint(b, closure, true, gens, sname)
    return MultiplicativeSet(b, mem_fn, closure, true, gens, sname, ev, fp)
end

"""
    unit_multiplicative_set(b::RingRoleBindings; budget=100_000) -> MultiplicativeSet

Construct the multiplicative set `S = R×` of all two-sided units of a complete finite
unital ring `b`, reusing Phase 3A `construct_unit_group`.
"""
function unit_multiplicative_set(b::RingRoleBindings; budget::Int = 100_000)::MultiplicativeSet
    ug = construct_unit_group(b; budget=budget)
    ug.status == :VERIFIED ||
        throw(ArgumentError("Cannot construct unit multiplicative set: unit group status is $(ug.status)"))
    return multiplicative_set(b, ug.elements; name="$(b.ring_name)×", origin=:units, budget=budget)
end

"""
    nonzero_multiplicative_set(b::RingRoleBindings; budget=100_000) -> MultiplicativeSet

Construct the multiplicative set `S = R \\ {0}` of all nonzero elements of `b`.
Strictly verifies `1 ∈ S` (hence rejects the zero ring) and multiplicative closure
(hence rejects rings with zero divisors such as ℤ/6ℤ with an explicit counterexample!).
"""
function nonzero_multiplicative_set(b::RingRoleBindings; budget::Int = 100_000)::MultiplicativeSet
    _r_is_complete_decidable(b) ||
        throw(ArgumentError("nonzero_multiplicative_set requires a complete finite ring with decidable equality"))
    nz = Any[x for x in b.carrier.elements if _r_eq(b, x, b.zero_val) != :EQUAL]
    return multiplicative_set(b, nz; name="$(b.ring_name)\\{0}", origin=:nonzero,
        require_zero_free=true, budget=budget)
end
