"""A binary relation with explicit left and right mathematical endpoints."""
struct Relation{L,R,F}
    left::L
    right::R
    rule::F
end

"""Evaluate a relation after checking membership in both declared endpoints."""
function relates(R::Relation, x, y)
    left_membership = membership(x, R.left)
    right_membership = membership(y, R.right)

    if is_refuted(left_membership) || is_refuted(right_membership)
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

Attach explicit evidence for all equivalence properties. Unknown or refuted
properties are rejected; no property is inferred by inspecting the relation rule.
"""
struct EquivalenceRelation{R}
    relation::R
    properties::NamedTuple{(:reflexive, :symmetric, :transitive),Tuple{Judgment,Judgment,Judgment}}
    endpoint_evidence::Judgment

    function EquivalenceRelation{R}(relation::Relation,
            properties::NamedTuple{(:reflexive, :symmetric, :transitive),Tuple{Judgment,Judgment,Judgment}},
            endpoint_evidence::Judgment) where {R}
        if R !== typeof(relation)
            throw(InvalidEquivalenceError("equivalence parameter must match its relation descriptor"))
        end
        if !all(_acceptable_evidence, values(properties)) || !_acceptable_evidence(endpoint_evidence)
            throw(InvalidEquivalenceError((; properties..., endpoints=endpoint_evidence)))
        end
        return new{R}(relation, properties, endpoint_evidence)
    end
end

function EquivalenceRelation(R::Relation; reflexive::Judgment, symmetric::Judgment, transitive::Judgment)
    evidence = (; reflexive, symmetric, transitive)
    endpoint_evidence = object_compatibility(R.left, R.right)
    if !all(_acceptable_evidence, values(evidence)) || !_acceptable_evidence(endpoint_evidence)
        throw(InvalidEquivalenceError((; evidence..., endpoints=endpoint_evidence)))
    end
    return EquivalenceRelation{typeof(R)}(R, evidence, endpoint_evidence)
end

equivalence_evidence(R::EquivalenceRelation) = (; R.properties..., endpoints=R.endpoint_evidence)
relates(R::EquivalenceRelation, x, y) = relates(R.relation, x, y)
