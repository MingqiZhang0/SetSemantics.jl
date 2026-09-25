"""A canonical bound variable using a zero-based de Bruijn index."""
struct BoundVariableTerm <: FormalTerm
    index::Int
    kind::FormalKind

    function BoundVariableTerm(index::Integer, kind::FormalKind)
        index >= 0 || throw(ArgumentError("a de Bruijn index must be nonnegative"))
        _require_term_kind(kind)
        return new(Int(index), kind)
    end
end

"""A stable, explicitly named formal parameter (not a Julia runtime value)."""
struct ParameterTerm <: FormalTerm
    semantic_id::String
    kind::FormalKind

    function ParameterTerm(semantic_id::AbstractString, kind::FormalKind)
        isempty(semantic_id) && throw(ArgumentError("a parameter needs a nonempty semantic id"))
        _require_term_kind(kind)
        return new(String(semantic_id), kind)
    end
end

"""A theory-declared constant identified by a stable semantic id."""
struct DeclaredConstantTerm <: FormalTerm
    semantic_id::String
    kind::FormalKind

    function DeclaredConstantTerm(semantic_id::AbstractString, kind::FormalKind)
        isempty(semantic_id) && throw(ArgumentError("a declaration needs a nonempty semantic id"))
        _require_term_kind(kind)
        return new(String(semantic_id), kind)
    end
end

mutable struct _SessionLocalIdentity end

"""An opaque term wrapping a Julia value; it is always session-local."""
struct RuntimeConstantTerm{T} <: FormalTerm
    value::T
    kind::FormalKind
    identity::_SessionLocalIdentity

    function RuntimeConstantTerm(value::T, kind::FormalKind=ObjectKind) where {T}
        _require_term_kind(kind)
        return new{T}(value, kind, _SessionLocalIdentity())
    end
end

portability(::RuntimeConstantTerm) = SessionLocal

mutable struct _SurfaceVariableIdentity end

# Surface variables are nominal tokens used only while a binder builder runs.
# `name` is display metadata; canonicalization removes both it and the token.
struct _SurfaceVariableTerm <: FormalTerm
    identity::_SurfaceVariableIdentity
    name::Symbol
    kind::FormalKind

    function _SurfaceVariableTerm(name::Symbol, kind::FormalKind)
        _require_term_kind(kind)
        return new(_SurfaceVariableIdentity(), name, kind)
    end
end

formal_kind(term::BoundVariableTerm) = term.kind
formal_kind(term::ParameterTerm) = term.kind
formal_kind(term::DeclaredConstantTerm) = term.kind
formal_kind(term::RuntimeConstantTerm) = term.kind
formal_kind(term::_SurfaceVariableTerm) = term.kind

"""Formal application of a map term to an argument term.

This phase records the application syntax. Formation against a partial map's
actual domain is handled by the scoped formation layer.
"""
struct MapApplicationTerm <: FormalTerm
    map::FormalTerm
    argument::FormalTerm
    kind::FormalKind

    function MapApplicationTerm(map::FormalTerm, argument::FormalTerm)
        _require_kind(map, MapKind, "map")
        _require_kind(argument, ObjectKind, "map argument")
        return new(map, argument, ObjectKind)
    end
end

"""A pair formed in a specific formal product context."""
struct PairTerm <: FormalTerm
    product::FormalTerm
    first::FormalTerm
    second::FormalTerm
    kind::FormalKind

    function PairTerm(product::FormalTerm, first::FormalTerm, second::FormalTerm)
        _require_kind(product, SetKind, "product context")
        _require_kind(first, ObjectKind, "first pair component")
        _require_kind(second, ObjectKind, "second pair component")
        return new(product, first, second, ObjectKind)
    end
end

portability(::BoundVariableTerm) = Portable
portability(::ParameterTerm) = Portable
portability(::DeclaredConstantTerm) = Portable
portability(term::MapApplicationTerm) = _combine_portability(term.map, term.argument)
portability(term::PairTerm) = _combine_portability(term.product, term.first, term.second)
portability(::_SurfaceVariableTerm) = SessionLocal

_combine_portability(nodes::_FormalIRNode...) =
    any(node -> portability(node) === SessionLocal, nodes) ? SessionLocal : Portable

"""Construct formal map-application syntax."""
apply_term(map::FormalTerm, argument::FormalTerm) = MapApplicationTerm(map, argument)

"""Construct pair syntax tied to a particular product context."""
pair_term(product::FormalTerm, first::FormalTerm, second::FormalTerm) =
    PairTerm(product, first, second)
