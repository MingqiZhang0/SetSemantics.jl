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

function _binding_for_symbol(interpretation::RuntimeInterpretation,
        symbol::Union{DeclaredConstantTerm,FormalMapSymbol,FormalRelationSymbol}, used)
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
    binding = _find_binding(interpretation, declaration_ref(declaration))
    binding === nothing && throw(MissingRuntimeBindingError(symbol.semantic_id))
    binding.category === category || throw(RuntimeBindingKindError(
        category, symbol.semantic_id, declaration))
    used !== nothing && push!(used, binding)
    return binding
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
    return _realize(interpretation, term, _parameter_env(parameters),
        Tuple(bound), used)
end
