"""A lazy mathematical descriptor for the image `f(A)`."""
struct ImageSet{F,A,I}
    map::F
    source_set::A
    source_inclusion::I
    context_token::_ContextToken

    function ImageSet{F,A,I}(map::F, source_set::A,
            inclusion::J) where {F,A,I<:SubsetInclusion,J<:SubsetInclusion}
        checked = _validated_inclusion(inclusion, source_set, domain(map))
        return new{F,A,typeof(checked)}(map, source_set, checked, _ContextToken())
    end
end

function image(map, A, inclusion::SubsetInclusion)
    return ImageSet{typeof(map),typeof(A),typeof(inclusion)}(map, A, inclusion)
end

defining_map(set::ImageSet) = set.map
image_source_set(set::ImageSet) = set.source_set
image_domain_inclusion(set::ImageSet) = set.source_inclusion

same_context(a::ImageSet, b::ImageSet) = a.context_token === b.context_token ?
    Judgment(Affirmed; provenance="same image-set context") :
    Judgment(Unknown; provenance="separate image-set contexts are not identified")

function membership(y, ::ImageSet)
    return Judgment(Unknown; provenance=
        "image membership requires existential information not provided by the generic image descriptor")
end

"""A lazy mathematical descriptor for the preimage `f⁻¹(B)`."""
struct PreimageSet{F,B,I}
    map::F
    target_set::B
    target_inclusion::I
    context_token::_ContextToken

    function PreimageSet{F,B,I}(map::F, target_set::B,
            inclusion::J) where {F,B,I<:SubsetInclusion,J<:SubsetInclusion}
        checked = _validated_inclusion(inclusion, target_set, target(map))
        return new{F,B,typeof(checked)}(map, target_set, checked, _ContextToken())
    end
end

function preimage(map, B, inclusion::SubsetInclusion)
    return PreimageSet{typeof(map),typeof(B),typeof(inclusion)}(map, B, inclusion)
end

preimage_target_set(set::PreimageSet) = set.target_set
preimage_target_inclusion(set::PreimageSet) = set.target_inclusion

same_context(a::PreimageSet, b::PreimageSet) = a.context_token === b.context_token ?
    Judgment(Affirmed; provenance="same preimage-set context") :
    Judgment(Unknown; provenance="separate preimage-set contexts are not identified")

function preimage_domain_inclusion(set::PreimageSet)
    return SubsetInclusion(set, domain(set.map),
        Judgment(Affirmed; provenance="preimage membership requires actual-domain membership"))
end

function preimage_source_inclusion(set::PreimageSet)
    return _compose_inclusions(preimage_domain_inclusion(set),
        domain_inclusion(set.map))
end

function membership(x, set::PreimageSet)
    map = set.map
    actual_domain = domain(map)
    construction_evidence = inclusion_evidence(set.target_inclusion)

    if !applicable(membership, x, actual_domain)
        return Judgment(Unknown; provenance=
            "preimage membership cannot be decided because domain membership is unavailable")
    end

    domain_judgment = _lift_judgment(membership(x, actual_domain))
    if is_denied(domain_judgment) || is_unknown(domain_judgment) ||
            is_not_applicable(domain_judgment)
        return _under_assumptions(domain_judgment, construction_evidence)
    end

    value = apply(map, x)
    if !applicable(membership, value, set.target_set)
        return Judgment(Unknown; provenance=
            "preimage membership cannot be decided because target-set membership is unavailable")
    end
    target_judgment = _lift_judgment(membership(value, set.target_set))
    result = _conjoin_requirements(domain_judgment, target_judgment)
    return _under_assumptions(result, construction_evidence)
end

"""Restrict a map's actual domain to `D`, preserving its ambient source and target."""
function restrict(map, D, inclusion::SubsetInclusion)
    requested = _validated_inclusion(inclusion, D, domain(map))
    restricted_domain_inclusion = _compose_inclusions(requested,
        domain_inclusion(map))
    return PartialMap(source(map), target(map), D, x -> apply(map, x);
        domain_inclusion=restricted_domain_inclusion)
end
