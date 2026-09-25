"""A total mathematical map descriptor; the callable is only its action rule."""
struct Map{S,T,F}
    source_set::S
    target_set::T
    rule::F
end

"""A partial map with an actual domain and proposition-bound inclusion evidence."""
struct PartialMap{S,T,D,F,I}
    source_set::S
    target_set::T
    actual_domain::D
    rule::F
    domain_witness::I

    function PartialMap{S,T,D,F,I}(source_set::S, target_set::T, actual_domain::D,
            rule::F, inclusion::J) where {S,T,D,F,I<:SubsetInclusion,J<:SubsetInclusion}
        checked = _validated_inclusion(inclusion, actual_domain, source_set)
        return new{S,T,D,F,typeof(checked)}(
            source_set, target_set, actual_domain, rule, checked)
    end
end

function PartialMap(source_set, target_set, actual_domain, rule;
        domain_inclusion::SubsetInclusion)
    S, T, D, F, I = typeof(source_set), typeof(target_set),
        typeof(actual_domain), typeof(rule), typeof(domain_inclusion)
    return PartialMap{S,T,D,F,I}(source_set, target_set, actual_domain, rule,
        domain_inclusion)
end

struct _CompositeMap{G,F}
    after::G
    before::F
    context_evidence::Judgment
    domain_context_token::_ContextToken

    function _CompositeMap(after::G, before::F) where {G,F}
        evidence = same_context(target(before), source(after))
        if is_denied(evidence)
            throw(IncompatibleEndpointsError(target(before), source(after), evidence))
        elseif !_acceptable_evidence(evidence)
            throw(EndpointContextUnknownError(target(before), source(after), evidence))
        end
        return new{G,F}(after, before, evidence, _ContextToken())
    end
end

struct _CompositionDomain{C}
    composition::C
    context_token::_ContextToken

    function _CompositionDomain(composition::C) where {C}
        return new{C}(composition, composition.domain_context_token)
    end
end

# These methods define the reference map protocol. Foreign map types may extend
# the same accessors and `apply` without inheriting a SetSemantics supertype.
source(f::Map) = f.source_set
target(f::Map) = f.target_set
domain(f::Map) = source(f)
function domain_inclusion(f::Map)
    D = domain(f)
    X = source(f)
    return SubsetInclusion(D, X, Judgment(Affirmed; basis=Established,
        provenance="total map domain equals source by construction"))
end
source(f::PartialMap) = f.source_set
target(f::PartialMap) = f.target_set
domain(f::PartialMap) = f.actual_domain
domain_inclusion(f::PartialMap) = f.domain_witness

source(f::_CompositeMap) = source(f.before)
target(f::_CompositeMap) = target(f.after)
domain(f::_CompositeMap) = _CompositionDomain(f)
"""Return evidence for the direct same-context identification of a composite's intermediate endpoint.

This evidence does not summarize every assumption on which the composite map
or its domain depends.
"""
composition_context_evidence(f::_CompositeMap) = f.context_evidence

function domain_inclusion(f::_CompositeMap)
    composite_domain_subset_first_domain = SubsetInclusion(
        domain(f), domain(f.before),
        Judgment(Affirmed; provenance="composition domain requires first map applicability"))
    return _compose_inclusions(composite_domain_subset_first_domain,
        domain_inclusion(f.before))
end

same_context(a::_CompositionDomain, b::_CompositionDomain) =
    a.context_token === b.context_token ?
        Judgment(Affirmed; provenance="same composed-map domain context") :
        Judgment(Unknown; provenance="separate composed-map domain contexts are not identified")

function _check_source(f, x)
    j = membership(x, source(f))
    if is_denied(j)
        throw(OutsideSourceError(x, source(f), j))
    elseif is_unknown(j)
        throw(SourceMembershipUnknownError(x, source(f), j))
    elseif is_not_applicable(j)
        throw(MapMembershipNotApplicableError(x, source(f), :source, j))
    end
    return j
end

function _check_domain(f, x)
    j = membership(x, domain(f))
    if is_denied(j)
        throw(OutsideDomainError(x, domain(f), j))
    elseif is_unknown(j)
        throw(DomainMembershipUnknownError(x, domain(f), j))
    elseif is_not_applicable(j)
        throw(MapMembershipNotApplicableError(x, domain(f), :domain, j))
    end
    return j
end

function _validate_target(f, y)
    applicable(membership, y, target(f)) || return y
    j = membership(y, target(f))
    if is_denied(j)
        throw(TargetViolationError(y, target(f), j))
    elseif is_not_applicable(j)
        throw(MapMembershipNotApplicableError(y, target(f), :target, j))
    end
    # Unknown target membership is not a failed application. The descriptor
    # records the declared target but does not prove arbitrary user code respects it.
    return y
end

function apply(f::Map, x)
    _check_source(f, x)
    return _validate_target(f, f.rule(x))
end

function apply(f::PartialMap, x)
    domain_membership = _check_domain(f, x)
    if applicable(membership, x, source(f))
        source_membership = membership(x, source(f))
        if is_denied(source_membership) || is_not_applicable(source_membership)
            throw(InconsistentEvidenceError(x, source(f), domain(f), source_membership,
                domain_membership, inclusion_evidence(domain_inclusion(f))))
        end
    end
    # An Unknown ambient-source query cannot overrule accepted domain-membership
    # plus D ⊆ X evidence. Applicability is determined by the actual domain.
    return _validate_target(f, f.rule(x))
end

# A composite's action validates each constituent through its public apply method.
function apply(f::_CompositeMap, x)
    return apply(f.after, apply(f.before, x))
end

function compose(g, f)
    return _CompositeMap(g, f)
end

_map_assumptions(::Any) = ()
_map_assumptions(::Map) = ()
_map_assumptions(f::PartialMap) = (inclusion_evidence(domain_inclusion(f)),)
_map_assumptions(f::_CompositeMap) =
    (f.context_evidence, _map_assumptions(f.after)..., _map_assumptions(f.before)...)

_application_evidence(f::Map, x) = membership(x, source(f))

function _application_evidence(f::PartialMap, x)
    actual_domain = membership(x, domain(f))
    if !_acceptable_evidence(actual_domain)
        return actual_domain
    end
    if applicable(membership, x, source(f))
        ambient_source = membership(x, source(f))
        if is_denied(ambient_source) || is_not_applicable(ambient_source)
            throw(InconsistentEvidenceError(x, source(f), domain(f), ambient_source,
                actual_domain, inclusion_evidence(domain_inclusion(f))))
        end
    end
    return actual_domain
end

_application_evidence(f::_CompositeMap, x) = membership(x, domain(f))

function _application_evidence(f, x)
    source_judgment = membership(x, source(f))
    domain_judgment = membership(x, domain(f))
    return _conjoin_requirements(source_judgment, domain_judgment)
end

function _composition_domain_membership(x, D::_CompositionDomain)
    c = D.composition
    first_status = _application_evidence(c.before, x)
    if !_acceptable_evidence(first_status)
        return first_status
    end

    y = apply(c.before, x)
    second_status = _application_evidence(c.after, y)
    result = _conjoin_requirements(first_status, second_status)
    return _under_assumptions(result, _map_assumptions(c)...)
end

membership(x, D::_CompositionDomain) = _composition_domain_membership(x, D)
