"""A total mathematical map descriptor; the callable is only its action rule."""
struct Map{S,T,F}
    source_set::S
    target_set::T
    rule::F
end

"""A partial map with an actual domain and explicit subset evidence."""
struct PartialMap{S,T,D,F}
    source_set::S
    target_set::T
    actual_domain::D
    rule::F
    subset_evidence::Judgment

    function PartialMap{S,T,D,F}(source_set::S, target_set::T, actual_domain::D,
            rule::F, subset_evidence::Judgment) where {S,T,D,F}
        if !_acceptable_evidence(subset_evidence)
            throw(ArgumentError("actual-domain inclusion in the source needs affirmed Established or AssumptionDependent evidence"))
        end
        return new{S,T,D,F}(source_set, target_set, actual_domain, rule, subset_evidence)
    end
end

function PartialMap(source_set, target_set, actual_domain, rule; subset_evidence::Judgment)
    if !_acceptable_evidence(subset_evidence)
        throw(ArgumentError("actual-domain inclusion in the source needs affirmed Established or AssumptionDependent evidence"))
    end
    return PartialMap{typeof(source_set),typeof(target_set),typeof(actual_domain),typeof(rule)}(
        source_set, target_set, actual_domain, rule, subset_evidence)
end

struct _CompositeMap{G,F}
    after::G
    before::F
    compatibility_evidence::Judgment
end

struct _CompositionDomain{C}
    composition::C
end

# These methods define the reference map protocol. Foreign map types may extend
# the same accessors and `apply` without inheriting a SetSemantics supertype.
source(f::Map) = f.source_set
target(f::Map) = f.target_set
domain(f::Map) = source(f)
source(f::PartialMap) = f.source_set
target(f::PartialMap) = f.target_set
domain(f::PartialMap) = f.actual_domain
domain_subset_evidence(f::PartialMap) = f.subset_evidence

source(f::_CompositeMap) = source(f.before)
target(f::_CompositeMap) = target(f.after)
domain(f::_CompositeMap) = _CompositionDomain(f)
composition_evidence(f::_CompositeMap) = f.compatibility_evidence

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
    j = membership(y, target(f))
    if is_denied(j)
        throw(TargetViolationError(y, target(f), j))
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
    source_membership = membership(x, source(f))
    if is_denied(source_membership) || is_not_applicable(source_membership)
        throw(InconsistentEvidenceError(x, source(f), domain(f), source_membership,
            domain_membership, f.subset_evidence))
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
    compatibility = object_compatibility(target(f), source(g))
    if is_denied(compatibility)
        throw(IncompatibleEndpointsError(target(f), source(g), compatibility))
    elseif !_acceptable_evidence(compatibility)
        throw(EndpointCompatibilityUnknownError(target(f), source(g), compatibility))
    end
    return _CompositeMap(g, f, compatibility)
end

_map_assumptions(::Any) = ()
_map_assumptions(::Map) = ()
_map_assumptions(f::PartialMap) = (f.subset_evidence,)
_map_assumptions(f::_CompositeMap) =
    (f.compatibility_evidence, _map_assumptions(f.after)..., _map_assumptions(f.before)...)

_application_evidence(f::Map, x) = membership(x, source(f))

function _application_evidence(f::PartialMap, x)
    actual_domain = membership(x, domain(f))
    if !_acceptable_evidence(actual_domain)
        return actual_domain
    end
    ambient_source = membership(x, source(f))
    if is_denied(ambient_source) || is_not_applicable(ambient_source)
        throw(InconsistentEvidenceError(x, source(f), domain(f), ambient_source,
            actual_domain, f.subset_evidence))
    end
    return actual_domain
end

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
