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
struct EquivalenceRelation{R}
    relation::R
    properties::NamedTuple{(:reflexive, :symmetric, :transitive),Tuple{Judgment,Judgment,Judgment}}
    endpoint_evidence::Judgment
end

function EquivalenceRelation(R; reflexive::Judgment, symmetric::Judgment, transitive::Judgment)
    evidence = (; reflexive, symmetric, transitive)
    endpoint_evidence = object_compatibility(left_endpoint(R), right_endpoint(R))
    if !all(_acceptable_evidence, values(evidence)) || !_acceptable_evidence(endpoint_evidence)
        throw(InvalidEquivalenceError((; evidence..., endpoints=endpoint_evidence)))
    end
    return EquivalenceRelation{typeof(R)}(R, evidence, endpoint_evidence)
end

underlying_relation(R::EquivalenceRelation) = R.relation
left_endpoint(R::EquivalenceRelation) = left_endpoint(underlying_relation(R))
right_endpoint(R::EquivalenceRelation) = right_endpoint(underlying_relation(R))

equivalence_evidence(R::EquivalenceRelation) = (; R.properties..., endpoints=R.endpoint_evidence)

function relates(R::EquivalenceRelation, x, y)
    result = relates(underlying_relation(R), x, y)
    return _under_assumptions(result, values(equivalence_evidence(R))...)
end
