# Private immutable source syntax. These types deliberately sit outside canonical
# Phase-F dispatch: portable, kernel, digest and realization code cannot opt in.
abstract type _ScopedRecipeSet <: FormalTerm end

"""An actual lexical frame owned by the current canonical traversal."""
struct _ReductionFrame
    identity::Union{Nothing,_SurfaceVariableIdentity}
    kind::FormalKind
end

"""Short-lived lexical and formation evidence for one lowering operation."""
struct _ReductionEnvironment
    frames::Tuple
    context::Union{Nothing,FormationContext}
end

_ReductionEnvironment(context=nothing) = _ReductionEnvironment((), context)

_reduction_environment_context(environment::_ReductionEnvironment, context) =
    _ReductionEnvironment(environment.frames, context)

_reduction_binder_identities(environment::_ReductionEnvironment) =
    Tuple(frame.identity for frame in environment.frames)

function _reduction_environment_under(environment::_ReductionEnvironment,
        identity::Union{Nothing,_SurfaceVariableIdentity}, kind::FormalKind,
        context=environment.context)
    return _ReductionEnvironment((_ReductionFrame(identity, kind),
        environment.frames...), context)
end

struct _ScopedComprehension <: _ScopedRecipeSet
    ambient::FormalTerm
    element_kind::FormalKind
    variable::_SurfaceVariableTerm
    body::FormalFormula
end

struct _ScopedSetFamily
    index_set::FormalTerm
    index_kind::FormalKind
    ambient::FormalTerm
    element_kind::FormalKind
    variable::_SurfaceVariableTerm
    body::FormalTerm
end

struct _ScopedIndexedSet <: _ScopedRecipeSet
    family::_ScopedSetFamily
    universal::Bool
end

struct _ScopedFamilyValue{F} <: _ScopedRecipeSet
    family::F
    index::FormalTerm
end

struct _ScopedMembershipFormula <: FormalFormula
    element::FormalTerm
    set::FormalTerm
    qualification::MembershipFormula
end

"""A source-retaining map application awaiting contextual source validation."""
struct _ScopedMapApplication <: FormalTerm
    producer::FormalTerm
    argument::FormalTerm
    requirement::MembershipFormula
    result_kind::FormalKind

    function _ScopedMapApplication(producer::FormalTerm, argument::FormalTerm,
            requirement::MembershipFormula, result_kind::FormalKind)
        signature = _formal_map_signature(producer)
        _require_object_term(argument, "map argument")
        formal_kind(argument) === signature.argument_kind || throw(ArgumentError(
            "map argument has the wrong formal kind"))
        result_kind === signature.result_kind || throw(ArgumentError(
            "scoped map application result kind does not match its producer"))
        _ir_equal(requirement.element, argument) || throw(ArgumentError(
            "scoped map application requirement concerns a different argument"))
        _ir_equal(requirement.set, signature.domain) || throw(ArgumentError(
            "scoped map application requirement must use the actual domain"))
        return new(producer, argument, requirement, result_kind)
    end
end

"""A full-target preimage retaining the producer until its shortcut is licensed."""
struct _ScopedFullTargetPreimage <: _ScopedRecipeSet
    producer::FormalTerm
    subset::FormalTerm
end

formal_kind(term::_ScopedMapApplication) = term.result_kind

formal_kind(::_ScopedRecipeSet) = SetKind
portability(::_ScopedSetFamily) = SessionLocal
is_portable(::_ScopedSetFamily) = false

Base.:(==)(a::_ScopedSetFamily, b::_ScopedSetFamily) =
    all(_ir_field_equal(getfield(a, i), getfield(b, i))
        for i in 1:fieldcount(_ScopedSetFamily))
Base.isequal(a::_ScopedSetFamily, b::_ScopedSetFamily) = a == b
Base.hash(f::_ScopedSetFamily, h::UInt) = hash(
    (f.index_set, f.index_kind, f.ambient, f.element_kind, f.variable, f.body), h)

# Copying immutable source syntax must not freshen opaque nominal identities.
const _ScopedRecipe = Union{_ScopedSetFamily,_ScopedRecipeSet,
    _ScopedMembershipFormula,_ScopedMapApplication}
Base.copy(recipe::_ScopedRecipe) = recipe
Base.deepcopy_internal(recipe::_ScopedRecipe, ::IdDict) = recipe
