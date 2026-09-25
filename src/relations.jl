"""A binary relation with explicit left and right mathematical endpoints."""
struct Relation{L,R,F}
    left::L
    right::R
    rule::F
end

"""The left and right endpoint protocols for a binary relation provider."""
left_endpoint(R::Relation) = R.left
right_endpoint(R::Relation) = R.right

"""Evaluate a reference relation after checking both declared endpoints."""
function relates(R::Relation, x, y)
    left_membership = membership(x, left_endpoint(R))
    right_membership = membership(y, right_endpoint(R))

    if is_denied(left_membership) || is_denied(right_membership)
        return Judgment(NotApplicable; provenance="an argument is outside a relation endpoint")
    elseif is_not_applicable(left_membership) || is_not_applicable(right_membership)
        return Judgment(NotApplicable; provenance="relation endpoint membership is not applicable")
    elseif is_unknown(left_membership) || is_unknown(right_membership)
        return Judgment(Unknown; provenance="relation endpoint membership is unknown")
    end

    result = _lift_judgment(R.rule(x, y); provenance="relation rule")
    return _under_assumptions(result, left_membership, right_membership)
end

"""
    EquivalenceRelation(relation; reflexive, symmetric, transitive)

Attach explicit evidence for all equivalence properties to any provider that
implements `left_endpoint`, `right_endpoint`, and `relates`. The wrapper's type
does not prove any of those laws.
"""
const _EquivalenceProperties = NamedTuple{(:reflexive, :symmetric, :transitive),
    Tuple{Judgment,Judgment,Judgment}}

struct EquivalenceRelation{R}
    relation::R
    properties::_EquivalenceProperties
    endpoint_evidence::Judgment

    function EquivalenceRelation{R}(relation::R,
            properties::_EquivalenceProperties) where {R}
        endpoint_evidence = same_context(left_endpoint(relation), right_endpoint(relation))
        evidence = (; properties..., endpoints=endpoint_evidence)
        if !all(_acceptable_evidence, values(properties)) || !_acceptable_evidence(endpoint_evidence)
            throw(InvalidEquivalenceError(evidence))
        end
        return new{R}(relation, properties, endpoint_evidence)
    end
end

function EquivalenceRelation(R; reflexive::Judgment, symmetric::Judgment, transitive::Judgment)
    evidence = (; reflexive, symmetric, transitive)
    return EquivalenceRelation{typeof(R)}(R, evidence)
end

underlying_relation(R::EquivalenceRelation) = R.relation
left_endpoint(R::EquivalenceRelation) = left_endpoint(underlying_relation(R))
right_endpoint(R::EquivalenceRelation) = right_endpoint(underlying_relation(R))

equivalence_evidence(R::EquivalenceRelation) = (; R.properties..., endpoints=R.endpoint_evidence)

"""Evidence that the relation may be used as an equivalence relation."""
function equivalence_validity(R::EquivalenceRelation)
    evidence = equivalence_evidence(R)
    return _conjoin_requirements(
        _conjoin_requirements(
            _conjoin_requirements(evidence.endpoints, evidence.reflexive), evidence.symmetric),
        evidence.transitive)
end

# Equivalence-law evidence governs quotient use, not evaluation of the raw
# relation proposition itself.
relates(R::EquivalenceRelation, x, y) = relates(underlying_relation(R), x, y)
