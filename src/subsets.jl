"""Ask whether mathematical context `A` is a subset of context `B`."""
function subseteq(A, B)
    identity = same_context(A, B)
    if _acceptable_evidence(identity)
        return _under_assumptions(
            Judgment(Affirmed; provenance="subsethood by direct context reflexivity"),
            identity)
    end
    # Failure to identify contexts is not evidence that either subset direction
    # is false. Specialized providers may implement stronger subset rules.
    return Judgment(Unknown; provenance="no subset rule applies to these contexts")
end

"""Proposition-bound evidence for the specific inclusion `included ⊆ ambient`."""
struct SubsetInclusion{A,B}
    included::A
    ambient::B
    judgment::Judgment

    function SubsetInclusion{A,B}(included::A, ambient::B,
            judgment::Judgment) where {A,B}
        if !_acceptable_evidence(judgment)
            throw(InvalidSubsetInclusionError(included, ambient, judgment))
        end
        return new{A,B}(included, ambient, judgment)
    end
end

SubsetInclusion(included, ambient, judgment::Judgment) =
    SubsetInclusion{typeof(included),typeof(ambient)}(included, ambient, judgment)

included_set(inclusion::SubsetInclusion) = inclusion.included
ambient_set(inclusion::SubsetInclusion) = inclusion.ambient
inclusion_evidence(inclusion::SubsetInclusion) = inclusion.judgment

"""Explicitly assume the proposition `A ⊆ B`."""
function assume_subset(A, B; provenance::Union{Nothing,AbstractString}=nothing)
    return SubsetInclusion(A, B,
        assume(Affirmed; provenance=provenance === nothing ?
            "subset inclusion explicitly assumed" : provenance))
end

"""Construct accepted inclusion evidence from the `subseteq(A, B)` provider."""
function subset_inclusion(A, B)
    result = subseteq(A, B)
    result isa Judgment || throw(ArgumentError(
        "subseteq providers must return Judgment, got $(typeof(result))"))
    return SubsetInclusion(A, B, result)
end

function _validate_inclusion_endpoint(actual, expected)
    identity = same_context(actual, expected)
    if is_denied(identity)
        throw(SubsetEndpointMismatchError(expected, actual))
    elseif !_acceptable_evidence(identity)
        throw(SubsetEndpointIdentityUnknownError(expected, actual, identity))
    end
    return identity
end

"""Check that an inclusion concerns the requested pair of contexts."""
function _validated_inclusion(inclusion::SubsetInclusion, included, ambient)
    included_identity = _validate_inclusion_endpoint(included_set(inclusion), included)
    ambient_identity = _validate_inclusion_endpoint(ambient_set(inclusion), ambient)
    evidence = _under_assumptions(inclusion_evidence(inclusion),
        included_identity, ambient_identity)
    return SubsetInclusion(included_set(inclusion), ambient_set(inclusion), evidence)
end

"""Compose accepted inclusions `A ⊆ B` and `B' ⊆ C` when `B = B'` is known."""
function _compose_inclusions(first::SubsetInclusion, second::SubsetInclusion)
    middle_identity = same_context(ambient_set(first), included_set(second))
    if is_denied(middle_identity)
        throw(IncompatibleSubsetContextsError(
            ambient_set(first), included_set(second), middle_identity))
    elseif !_acceptable_evidence(middle_identity)
        throw(SubsetContextIdentityUnknownError(
            ambient_set(first), included_set(second), middle_identity))
    end
    conclusion = _under_assumptions(
        Judgment(Affirmed; provenance="subset inclusion by transitivity"),
        inclusion_evidence(first), inclusion_evidence(second), middle_identity)
    return SubsetInclusion(included_set(first), ambient_set(second), conclusion)
end
