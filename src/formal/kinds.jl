"""Syntactic categories for the portable formal language.

Kinds describe how a term may be formed. They are not mathematical membership
claims and do not assign a unique parent set to any term.
"""
@enum FormalKind::UInt8 begin
    ObjectKind
    SetKind
    MapKind
    RelationKind
    FormulaKind
end

@enum Portability::UInt8 begin
    Portable
    SessionLocal
end

abstract type _FormalIRNode end
abstract type FormalTerm <: _FormalIRNode end
abstract type FormalFormula <: _FormalIRNode end

@inline _is_term_kind(kind::FormalKind) = kind !== FormulaKind

function _require_term_kind(kind::FormalKind)
    _is_term_kind(kind) || throw(ArgumentError("FormulaKind is not a term kind"))
    return kind
end

"Return the syntactic kind of a formal term."
formal_kind(term::FormalTerm) = getfield(term, :kind)

@inline function _require_kind(term::FormalTerm, expected::FormalKind, role::AbstractString)
    actual = formal_kind(term)
    actual === expected || throw(ArgumentError(
        "$role must have kind $expected, got $actual"))
    return term
end

@inline function _require_object_term(term::FormalTerm, role::AbstractString)
    _require_term_kind(formal_kind(term))
    return term
end

"Return whether a formal node is portable or confined to the current Julia session."
# Portability is closed by default. Package-owned canonical nodes opt in below;
# an external subtype cannot inherit portability merely by extending the IR.
portability(::FormalTerm) = SessionLocal
portability(::FormalFormula) = SessionLocal

# Keep the semantic check closed even if downstream code adds methods to the
# public `portability` function for its own IR types.
function _known_portability(node::_FormalIRNode)
    if node isa BoundVariableTerm || node isa ParameterTerm ||
            node isa DeclaredConstantTerm || node isa BottomFormula
        return Portable
    elseif node isa RuntimeConstantTerm || node isa _SurfaceVariableTerm ||
            node isa _SurfaceForAllInFormula || node isa _SurfaceExistsInFormula
        return SessionLocal
    elseif node isa FormalMapSymbol
        return _combine_portability(node.source_set, node.actual_domain, node.target_set)
    elseif node isa FormalRelationSymbol
        return _combine_portability(node.left_set, node.right_set)
    elseif node isa ProductSetTerm
        return _combine_portability(node.left_set, node.right_set)
    elseif _is_phase_g_expression(node)
        return _combine_portability(_phase_g_children(node)...)
    elseif node isa _PhaseFSetTerm
        return _combine_portability(_phase_f_children(node)...)
    elseif node isa MapApplicationTerm
        return _combine_portability(node.map, node.argument, node.qualification)
    elseif node isa PairTerm
        return _combine_portability(node.product, node.first, node.second,
            node.first_qualification, node.second_qualification)
    elseif node isa MembershipFormula
        return _combine_portability(node.element, node.set)
    elseif node isa SubsetFormula
        return _combine_portability(node.subset, node.ambient)
    elseif node isa ElementEqualityFormula
        return _combine_portability(node.context, node.left, node.right,
            node.left_qualification, node.right_qualification)
    elseif node isa RelationFormula
        return _combine_portability(node.relation, node.left, node.right,
            node.left_qualification, node.right_qualification)
    elseif node isa AndFormula || node isa OrFormula
        return _combine_portability(node.left, node.right)
    elseif node isa ImpliesFormula
        return _combine_portability(node.antecedent, node.consequent)
    elseif node isa ForAllInFormula || node isa ExistsInFormula
        return _combine_portability(node.domain, node.body)
    end
    return SessionLocal
end

is_portable(node::_FormalIRNode) = _known_portability(node) === Portable

function _ir_equal(a::_FormalIRNode, b::_FormalIRNode)
    typeof(a) === typeof(b) || return false
    if a isa RuntimeConstantTerm
        return getfield(a, :identity) === getfield(b, :identity)
    elseif a isa _SurfaceVariableTerm
        return getfield(a, :identity) === getfield(b, :identity)
    end
    return all(_ir_field_equal(getfield(a, i), getfield(b, i))
        for i in 1:fieldcount(typeof(a)))
end

_ir_field_equal(a::_FormalIRNode, b::_FormalIRNode) = _ir_equal(a, b)
_ir_field_equal(a, b) = isequal(a, b)

Base.:(==)(a::_FormalIRNode, b::_FormalIRNode) = _ir_equal(a, b)
Base.isequal(a::_FormalIRNode, b::_FormalIRNode) = _ir_equal(a, b)

function _ir_hash(node::_FormalIRNode, h::UInt)
    fields_hash = hash(typeof(node), h)
    if node isa RuntimeConstantTerm || node isa _SurfaceVariableTerm
        return hash(getfield(node, :identity), fields_hash)
    end
    for i in 1:fieldcount(typeof(node))
        value = getfield(node, i)
        fields_hash = value isa _FormalIRNode ? _ir_hash(value, fields_hash) :
            hash(value, fields_hash)
    end
    return fields_hash
end

Base.hash(node::_FormalIRNode, h::UInt) = _ir_hash(node, h)
