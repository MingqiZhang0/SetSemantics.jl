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
    binder_domain::FormalTerm

    function _SurfaceVariableTerm(name::Symbol, kind::FormalKind, binder_domain::FormalTerm)
        _require_term_kind(kind)
        _require_kind(binder_domain, SetKind, "surface binder domain")
        return new(_SurfaceVariableIdentity(), name, kind, binder_domain)
    end

    function _SurfaceVariableTerm(identity::_SurfaceVariableIdentity,
            name::Symbol, kind::FormalKind, binder_domain::FormalTerm)
        _require_term_kind(kind)
        _require_kind(binder_domain, SetKind, "surface binder domain")
        return new(identity, name, kind, binder_domain)
    end
end

_surface_variable_with_domain(variable::_SurfaceVariableTerm, domain::FormalTerm) =
    _SurfaceVariableTerm(variable.identity, variable.name, variable.kind, domain)

formal_kind(term::BoundVariableTerm) = term.kind
formal_kind(term::ParameterTerm) = term.kind
formal_kind(term::DeclaredConstantTerm) = term.kind
formal_kind(term::RuntimeConstantTerm) = term.kind
formal_kind(term::_SurfaceVariableTerm) = term.kind

portability(::BoundVariableTerm) = Portable
portability(::ParameterTerm) = Portable
portability(::DeclaredConstantTerm) = Portable
portability(::_SurfaceVariableTerm) = SessionLocal

_combine_portability(nodes::_FormalIRNode...) =
    any(node -> _known_portability(node) === SessionLocal, nodes) ?
        SessionLocal : Portable

"""A portable formal map symbol with explicit set endpoints and term kinds."""
struct FormalMapSymbol <: FormalTerm
    semantic_id::String
    source_set::FormalTerm
    actual_domain::FormalTerm
    target_set::FormalTerm
    argument_kind::FormalKind
    result_kind::FormalKind
    kind::FormalKind

    function FormalMapSymbol(semantic_id::AbstractString, source_set::FormalTerm,
            actual_domain::FormalTerm, target_set::FormalTerm,
            argument_kind::FormalKind=ObjectKind, result_kind::FormalKind=ObjectKind)
        isempty(semantic_id) && throw(ArgumentError("a formal map needs a semantic id"))
        _require_formation_domain(source_set)
        _require_formation_domain(actual_domain)
        _require_formation_domain(target_set)
        _require_term_kind(argument_kind)
        _require_term_kind(result_kind)
        return new(String(semantic_id), source_set, actual_domain, target_set,
            argument_kind, result_kind, MapKind)
    end
end

"""A portable formal relation symbol with explicit endpoint contexts."""
struct FormalRelationSymbol <: FormalTerm
    semantic_id::String
    left_set::FormalTerm
    right_set::FormalTerm
    left_kind::FormalKind
    right_kind::FormalKind
    kind::FormalKind

    function FormalRelationSymbol(semantic_id::AbstractString, left_set::FormalTerm,
            right_set::FormalTerm, left_kind::FormalKind=ObjectKind,
            right_kind::FormalKind=ObjectKind)
        isempty(semantic_id) && throw(ArgumentError("a formal relation needs a semantic id"))
        _require_formation_domain(left_set)
        _require_formation_domain(right_set)
        _require_term_kind(left_kind)
        _require_term_kind(right_kind)
        return new(String(semantic_id), left_set, right_set,
            left_kind, right_kind, RelationKind)
    end
end

"""The formal product constructor `left × right`."""
struct ProductSetTerm <: FormalTerm
    left_set::FormalTerm
    right_set::FormalTerm
    kind::FormalKind

    function ProductSetTerm(left_set::FormalTerm, right_set::FormalTerm)
        _require_kind(left_set, SetKind, "left product factor")
        _require_kind(right_set, SetKind, "right product factor")
        return new(left_set, right_set, SetKind)
    end
end

formal_map(semantic_id::AbstractString, source_set::FormalTerm,
    actual_domain::FormalTerm, target_set::FormalTerm;
    argument_kind::FormalKind=ObjectKind, result_kind::FormalKind=ObjectKind) =
    FormalMapSymbol(semantic_id, source_set, actual_domain, target_set,
        argument_kind, result_kind)

formal_total_map(semantic_id::AbstractString, source_set::FormalTerm,
    target_set::FormalTerm; argument_kind::FormalKind=ObjectKind,
    result_kind::FormalKind=ObjectKind) = FormalMapSymbol(semantic_id, source_set,
        source_set, target_set, argument_kind, result_kind)

formal_relation(semantic_id::AbstractString, left_set::FormalTerm,
    right_set::FormalTerm; left_kind::FormalKind=ObjectKind,
    right_kind::FormalKind=ObjectKind) = FormalRelationSymbol(semantic_id,
        left_set, right_set, left_kind, right_kind)

product_set(left_set::FormalTerm, right_set::FormalTerm) =
    ProductSetTerm(left_set, right_set)

portability(term::FormalMapSymbol) =
    _combine_portability(term.source_set, term.actual_domain, term.target_set)
portability(term::FormalRelationSymbol) =
    _combine_portability(term.left_set, term.right_set)
portability(term::ProductSetTerm) = _combine_portability(term.left_set, term.right_set)
