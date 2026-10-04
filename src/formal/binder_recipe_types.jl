# Private immutable source syntax. These types deliberately sit outside canonical
# Phase-F dispatch: portable, kernel, digest and realization code cannot opt in.
abstract type _ScopedRecipeSet <: FormalTerm end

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
const _ScopedRecipe = Union{_ScopedSetFamily,_ScopedRecipeSet,_ScopedMembershipFormula}
Base.copy(recipe::_ScopedRecipe) = recipe
Base.deepcopy_internal(recipe::_ScopedRecipe, ::IdDict) = recipe