# Phase E runtime realization of formal terms under an explicit interpretation.

"""A bridge-owned runtime product of two realized sets, with nominal identity."""
struct _RealizedProductSet{L,R}
    left::L
    right::R
    context_token::_ContextToken

    function _RealizedProductSet(left::L, right::R) where {L,R}
        return new{L,R}(left, right, _ContextToken())
    end
end

function membership(pair, product::_RealizedProductSet)
    (pair isa Tuple && length(pair) == 2) || return Judgment(NotApplicable;
        provenance="a realized product-set element must be a Julia pair")
    return _conjoin_requirements(membership(pair[1], product.left),
        membership(pair[2], product.right))
end

same_context(a::_RealizedProductSet, b::_RealizedProductSet) =
    a.context_token === b.context_token ?
        Judgment(Affirmed; provenance="same realized product-set context") :
        Judgment(Unknown; provenance="separate realized product-set contexts are not identified")

function _parameter_env(parameters::Union{AbstractDict,NamedTuple})
    env = Dict{String,Any}()
    for (key, value) in pairs(parameters)
        env[string(key)] = value
    end
    return env
end

function _parameter_env(parameters)
    env = Dict{String,Any}()
    for pair in parameters
        env[string(first(pair))] = last(pair)
    end
    return env
end

function _realize(interpretation::RuntimeInterpretation, term::RuntimeConstantTerm,
        env, bound, used)
    # A runtime constant already denotes its session-local value directly.
    return term.value
end

function _realize(interpretation::RuntimeInterpretation, term::DeclaredConstantTerm,
        env, bound, used)
    return runtime_value(runtime_handle(_binding_for_symbol(interpretation, term, used)))
end

function _realize(interpretation::RuntimeInterpretation, term::FormalMapSymbol,
        env, bound, used)
    return runtime_value(runtime_handle(_binding_for_symbol(interpretation, term, used)))
end

function _realize(interpretation::RuntimeInterpretation, term::FormalRelationSymbol,
        env, bound, used)
    return runtime_value(runtime_handle(_binding_for_symbol(interpretation, term, used)))
end

function _validate_exact_runtime_symbol(interpretation::RuntimeInterpretation,
        symbol::Union{DeclaredConstantTerm,FormalMapSymbol,FormalRelationSymbol})
    symbol isa FormalMapSymbol && _formal_map_signature(symbol)
    symbol isa FormalRelationSymbol && _formal_relation_signature(symbol)
    declaration = _resolve_denotation(interpretation, symbol.semantic_id)
    category, canonical = if symbol isa DeclaredConstantTerm
        if declaration isa SetDeclaration
            SetBinding, formal_symbol(declaration)
        elseif declaration isa Union{ObjectDeclaration,Definition}
            ObjectBinding, formal_symbol(declaration)
        else
            throw(RuntimeBindingTheoryError(symbol.semantic_id,
                theory_digest(interpretation.theory)))
        end
    elseif symbol isa FormalMapSymbol && declaration isa MapDeclaration
        MapBinding, formal_symbol(interpretation.theory, declaration)
    elseif symbol isa FormalRelationSymbol && declaration isa RelationDeclaration
        RelationBinding, formal_symbol(interpretation.theory, declaration)
    else
        throw(RuntimeBindingTheoryError(symbol.semantic_id,
            theory_digest(interpretation.theory)))
    end
    semantic_digest(symbol) == semantic_digest(canonical) ||
        throw(RuntimeBindingTheoryError(symbol.semantic_id,
            theory_digest(interpretation.theory)))
    return declaration, category
end

function _binding_for_symbol(interpretation::RuntimeInterpretation,
        symbol::Union{DeclaredConstantTerm,FormalMapSymbol,FormalRelationSymbol}, used)
    declaration, category = _validate_exact_runtime_symbol(interpretation, symbol)
    binding = _find_binding(interpretation, declaration_ref(declaration))
    binding === nothing && throw(MissingRuntimeBindingError(symbol.semantic_id))
    binding.category === category || throw(RuntimeBindingKindError(
        category, symbol.semantic_id, declaration))
    used !== nothing && push!(used, binding)
    return binding
end

# This closed walk checks formal syntax without looking up runtime bindings or
# invoking semantic providers. Context and qualification fields matter even
# when realization does not need them to compute a Julia value.
const _RuntimeFormalNode = Union{FormalTerm,FormalFormula}
_validate_runtime_tree!(interpretation, node::_RuntimeFormalNode, env, bound_kinds) =
    throw(RuntimeEvaluationError("unsupported formal node $(typeof(node))"))

_validate_runtime_tree!(interpretation, ::RuntimeConstantTerm, env, bound_kinds) = nothing
_validate_runtime_tree!(interpretation,
    node::Union{DeclaredConstantTerm,FormalMapSymbol,FormalRelationSymbol}, env, bound_kinds) =
    _validate_exact_runtime_symbol(interpretation, node)

function _validate_runtime_tree!(interpretation, node::ParameterTerm, env, bound_kinds)
    haskey(env, node.semantic_id) || throw(RuntimeEvaluationError(
        "no runtime realization was supplied for parameter $(node.semantic_id)"))
    return nothing
end

function _validate_runtime_tree!(interpretation, node::BoundVariableTerm, env, bound_kinds)
    position = node.index + 1
    position <= length(bound_kinds) || throw(RuntimeEvaluationError(
        "bound variable $(node.index) is not ground in the supplied environment"))
    expected = bound_kinds[position]
    (expected === nothing || expected === node.kind) || throw(RuntimeEvaluationError(
        "bound variable $(node.index) has the wrong formal kind"))
    return nothing
end

function _validate_runtime_children!(interpretation, env, bound_kinds, children...)
    for child in children
        _validate_runtime_tree!(interpretation, child, env, bound_kinds)
    end
    return nothing
end

function _validate_runtime_tree!(interpretation, node::FormalMapSymbol, env, bound_kinds)
    _validate_exact_runtime_symbol(interpretation, node)
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.source_set, node.actual_domain, node.target_set)
end

function _validate_runtime_tree!(interpretation, node::FormalRelationSymbol, env, bound_kinds)
    _validate_exact_runtime_symbol(interpretation, node)
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.left_set, node.right_set)
end

_validate_runtime_tree!(interpretation, node::ProductSetTerm, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds, node.left_set, node.right_set)
function _validate_runtime_tree!(interpretation, node::Union{IdentityMapTerm,
        CompositeMapTerm}, env, bound_kinds)
    _formal_map_signature(node)
    _validate_runtime_children!(interpretation, env, bound_kinds,
        _phase_g_children(node)...)
end
function _validate_runtime_tree!(interpretation, node::Union{IdentityRelationTerm,
        ConverseRelationTerm,CompositeRelationTerm,RestrictedRelationTerm,
        MapGraphRelationTerm}, env, bound_kinds)
    _formal_relation_signature(node)
    _validate_runtime_children!(interpretation, env, bound_kinds,
        _phase_g_children(node)...)
end
function _validate_runtime_tree!(interpretation, node::_PhaseFSetTerm, env, bound_kinds)
    if node isa ComprehensionSetTerm
        _validate_runtime_tree!(interpretation, node.ambient, env, bound_kinds)
        _validate_runtime_tree!(interpretation, node.body, env,
            (node.element_kind, bound_kinds...))
    elseif node isa IndexedUnionSetTerm || node isa IndexedIntersectionSetTerm
        family = node.family
        _validate_runtime_tree!(interpretation, family.index_set, env, bound_kinds)
        _validate_runtime_tree!(interpretation, family.ambient, env, bound_kinds)
        _validate_runtime_tree!(interpretation, family.body, env,
            (family.index_kind, bound_kinds...))
    else
        _validate_runtime_children!(interpretation, env, bound_kinds,
            _phase_f_children(node)...)
    end
    return nothing
end
_validate_runtime_tree!(interpretation, node::MapApplicationTerm, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.map, node.argument, node.qualification)
_validate_runtime_tree!(interpretation, node::PairTerm, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.product, node.first, node.second,
        node.first_qualification, node.second_qualification)
_validate_runtime_tree!(interpretation, ::BottomFormula, env, bound_kinds) = nothing
_validate_runtime_tree!(interpretation, node::MembershipFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds, node.element, node.set)
_validate_runtime_tree!(interpretation, node::SubsetFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds, node.subset, node.ambient)
_validate_runtime_tree!(interpretation, node::ElementEqualityFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.context, node.left, node.right,
        node.left_qualification, node.right_qualification)
_validate_runtime_tree!(interpretation, node::RelationFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.relation, node.left, node.right,
        node.left_qualification, node.right_qualification)
_validate_runtime_tree!(interpretation, node::AndFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds, node.left, node.right)
_validate_runtime_tree!(interpretation, node::OrFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds, node.left, node.right)
_validate_runtime_tree!(interpretation, node::ImpliesFormula, env, bound_kinds) =
    _validate_runtime_children!(interpretation, env, bound_kinds,
        node.antecedent, node.consequent)

function _validate_runtime_tree!(interpretation,
        node::Union{ForAllInFormula,ExistsInFormula}, env, bound_kinds)
    _validate_runtime_tree!(interpretation, node.domain, env, bound_kinds)
    _validate_runtime_tree!(interpretation, node.body, env,
        (node.binder_kind, bound_kinds...))
    return nothing
end

function _realize(interpretation::RuntimeInterpretation, term::MapApplicationTerm,
        env, bound, used)
    map_value = _realize(interpretation, term.map, env, bound, used)
    argument = _realize(interpretation, term.argument, env, bound, used)
    return apply(map_value, argument)
end

function _realize(interpretation::RuntimeInterpretation, term::PairTerm,
        env, bound, used)
    first_value = _realize(interpretation, term.first, env, bound, used)
    second_value = _realize(interpretation, term.second, env, bound, used)
    return (first_value, second_value)
end

function _realize(interpretation::RuntimeInterpretation, term::ProductSetTerm,
        env, bound, used)
    left = _realize(interpretation, term.left_set, env, bound, used)
    right = _realize(interpretation, term.right_set, env, bound, used)
    return _RealizedProductSet(left, right)
end

function _realize(interpretation::RuntimeInterpretation, term::ParameterTerm,
        env, bound, used)
    haskey(env, term.semantic_id) || throw(RuntimeEvaluationError(
        "no runtime realization was supplied for parameter $(term.semantic_id)"))
    return env[term.semantic_id]
end

function _realize(interpretation::RuntimeInterpretation, term::BoundVariableTerm,
        env, bound, used)
    position = term.index + 1
    position <= length(bound) || throw(RuntimeEvaluationError(
        "bound variable $(term.index) is not ground in the supplied environment"))
    return bound[position]
end

_realize(interpretation::RuntimeInterpretation, term::FormalTerm, env, bound, used) =
    throw(RuntimeEvaluationError(
        "runtime realization is not available for $(typeof(term))"))

"""
    realize_term(interpretation, term; parameters=(), bound=())

Realize a formal term as a runtime value under an explicit interpretation.
Declared constants, formal map symbols, and formal relation symbols resolve
through their explicit runtime bindings (`MissingRuntimeBindingError` when
absent); `RuntimeConstantTerm` recovers its own session-local value; map
applications invoke the existing `apply` protocol; pairs realize componentwise
into a Julia pair. Parameters realize only from an explicit `parameters`
environment and bound variables only from an explicit `bound` environment
(innermost first); there is no hidden global environment.
"""
function realize_term(interpretation::RuntimeInterpretation, term::FormalTerm;
        parameters=(), bound=())
    used = RuntimeBinding[]
    env = _parameter_env(parameters)
    bound_values = Tuple(bound)
    _validate_runtime_tree!(interpretation, term, env,
        ntuple(_ -> nothing, length(bound_values)))
    return _realize(interpretation, term, env, bound_values, used)
end
