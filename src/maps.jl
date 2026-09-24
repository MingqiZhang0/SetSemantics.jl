abstract type _AbstractMap end

"""A total mathematical map descriptor; the callable is only its action rule."""
struct Map{S,T,F} <: _AbstractMap
    source_set::S
    target_set::T
    rule::F
end

"""A partial map with a separate actual domain and explicit subset evidence."""
struct PartialMap{S,T,D,F} <: _AbstractMap
    source_set::S
    target_set::T
    actual_domain::D
    rule::F
    subset_evidence::Judgment

    function PartialMap{S,T,D,F}(source_set::S, target_set::T, actual_domain::D,
            rule::F, subset_evidence::Judgment) where {S,T,D,F}
        if !_acceptable_evidence(subset_evidence)
            throw(ArgumentError("actual-domain inclusion in the source needs Established or Assumed evidence"))
        end
        return new{S,T,D,F}(source_set, target_set, actual_domain, rule, subset_evidence)
    end
end

function PartialMap(source_set, target_set, actual_domain, rule; subset_evidence::Judgment)
    if !_acceptable_evidence(subset_evidence)
        throw(ArgumentError("actual-domain inclusion in the source needs Established or Assumed evidence"))
    end
    return PartialMap{typeof(source_set),typeof(target_set),typeof(actual_domain),typeof(rule)}(
        source_set, target_set, actual_domain, rule, subset_evidence)
end

struct _CompositeMap{G,F} <: _AbstractMap
    after::G
    before::F
    compatibility_evidence::Judgment
end

struct _CompositionDomain{C}
    composition::C
end

source(f::_AbstractMap) = f.source_set
target(f::_AbstractMap) = f.target_set
domain(f::Map) = source(f)
domain(f::PartialMap) = f.actual_domain
domain_subset_evidence(f::PartialMap) = f.subset_evidence
source(f::_CompositeMap) = source(f.before)
target(f::_CompositeMap) = target(f.after)
domain(f::_CompositeMap) = _CompositionDomain(f)
composition_evidence(f::_CompositeMap) = f.compatibility_evidence

function _check_source(f::_AbstractMap, x)
    j = membership(x, source(f))
    if is_refuted(j)
        throw(OutsideSourceError(x, source(f), j))
    elseif is_unknown(j)
        throw(SourceMembershipUnknownError(x, source(f), j))
    elseif is_not_applicable(j)
        throw(MapMembershipNotApplicableError(x, source(f), :source, j))
    end
    return j
end

function _check_domain(f::_AbstractMap, x)
    j = membership(x, domain(f))
    if is_refuted(j)
        throw(OutsideDomainError(x, domain(f), j))
    elseif is_unknown(j)
        throw(DomainMembershipUnknownError(x, domain(f), j))
    elseif is_not_applicable(j)
        throw(MapMembershipNotApplicableError(x, domain(f), :domain, j))
    end
    return j
end

function _raw_action(f::Map, x)
    return f.rule(x)
end

function _raw_action(f::PartialMap, x)
    return f.rule(x)
end

function _raw_action(f::_CompositeMap, x)
    return _raw_action(f.after, _raw_action(f.before, x))
end

function _validate_target(f::_AbstractMap, y)
    j = membership(y, target(f))
    if is_refuted(j)
        throw(TargetViolationError(y, target(f), j))
    end
    # Unknown target membership is not a failed map application. The descriptor
    # records the declared target but does not prove arbitrary user code respects it.
    return y
end

function apply(f::_AbstractMap, x)
    _check_source(f, x)
    _check_domain(f, x)
    return _validate_target(f, _raw_action(f, x))
end

# Composition application validates each constituent once and therefore handles
# partial intermediate maps without converting unknown domain membership to false.
function apply(f::_CompositeMap, x)
    y = apply(f.before, x)
    return apply(f.after, y)
end

function compose(g::_AbstractMap, f::_AbstractMap)
    compatibility = object_compatibility(target(f), source(g))
    if is_refuted(compatibility)
        throw(IncompatibleEndpointsError(target(f), source(g), compatibility))
    elseif !_acceptable_evidence(compatibility)
        throw(EndpointCompatibilityUnknownError(target(f), source(g), compatibility))
    end
    return _CompositeMap(g, f, compatibility)
end

_map_assumptions(::Map) = ()
_map_assumptions(f::PartialMap) = (f.subset_evidence,)
_map_assumptions(f::_CompositeMap) =
    (f.compatibility_evidence, _map_assumptions(f.after)..., _map_assumptions(f.before)...)

function _composition_domain_membership(x, D::_CompositionDomain)
    c = D.composition
    source_status = membership(x, source(c.before))
    first_domain = membership(x, domain(c.before))
    first_status = _conjoin_requirements(source_status, first_domain)
    if !_acceptable_evidence(first_status)
        return first_status
    end

    y = _validate_target(c.before, _raw_action(c.before, x))
    middle_source = membership(y, source(c.after))
    second_domain = membership(y, domain(c.after))
    second_status = _conjoin_requirements(middle_source, second_domain)
    result = _conjoin_requirements(first_status, second_status)
    return _under_assumptions(result, _map_assumptions(c)...)
end

membership(x, D::_CompositionDomain) = _composition_domain_membership(x, D)
