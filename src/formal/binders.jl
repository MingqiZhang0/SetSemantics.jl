struct _CanonicalBinderSeal end
const _CANONICAL_BINDER_SEAL = _CanonicalBinderSeal()

"""A bounded universal formula in canonical de Bruijn form."""
struct ForAllInFormula <: FormalFormula
    domain::FormalTerm
    binder_kind::FormalKind
    body::FormalFormula

    function ForAllInFormula(domain::FormalTerm, binder_kind::FormalKind,
            body::FormalFormula, ::_CanonicalBinderSeal)
        _require_kind(domain, SetKind, "universal binder domain")
        _require_term_kind(binder_kind)
        _check_bound_kinds(body, (binder_kind,))
        return new(domain, binder_kind, body)
    end
end

"""A bounded existential formula in canonical de Bruijn form."""
struct ExistsInFormula <: FormalFormula
    domain::FormalTerm
    binder_kind::FormalKind
    body::FormalFormula

    function ExistsInFormula(domain::FormalTerm, binder_kind::FormalKind,
            body::FormalFormula, ::_CanonicalBinderSeal)
        _require_kind(domain, SetKind, "existential binder domain")
        _require_term_kind(binder_kind)
        _check_bound_kinds(body, (binder_kind,))
        return new(domain, binder_kind, body)
    end
end

_make_forall_in(domain::FormalTerm, kind::FormalKind, body::FormalFormula) =
    ForAllInFormula(domain, kind, body, _CANONICAL_BINDER_SEAL)
_make_exists_in(domain::FormalTerm, kind::FormalKind, body::FormalFormula) =
    ExistsInFormula(domain, kind, body, _CANONICAL_BINDER_SEAL)

struct _SurfaceForAllInFormula <: FormalFormula
    domain::FormalTerm
    variable::_SurfaceVariableTerm
    body::FormalFormula
end

struct _SurfaceExistsInFormula <: FormalFormula
    domain::FormalTerm
    variable::_SurfaceVariableTerm
    body::FormalFormula
end

"""Build a bounded universal formula with a fresh nominal surface variable."""
function forall_in(body_builder::Function, domain::FormalTerm;
        name::Symbol=:x, kind::FormalKind=ObjectKind, context=nothing)
    _require_kind(domain, SetKind, "universal binder domain")
    parent_context = context === nothing ? FormationContext() : context
    parent_context isa FormationContext || throw(ArgumentError(
        "context must be a FormationContext"))
    variable = _SurfaceVariableTerm(name, kind, domain)
    local_context = extend_formation_context(parent_context,
        membership_formula(variable, domain))
    body = applicable(body_builder, variable, local_context) ?
        body_builder(variable, local_context) : body_builder(variable)
    body isa FormalFormula || throw(ArgumentError(
        "a forall_in body builder must return a FormalFormula"))
    surface = _SurfaceForAllInFormula(domain, variable, body)
    has_free_context_variables = any(_has_free_surface_variables(fact)
        for fact in parent_context.facts)
    return _has_free_surface_variables(surface) || has_free_context_variables ? surface :
        canonicalize(surface; context=parent_context)
end

forall_in(domain::FormalTerm, body_builder::Function; kwargs...) =
    forall_in(body_builder, domain; kwargs...)

"""Build a bounded existential formula with a fresh nominal surface variable."""
function exists_in(body_builder::Function, domain::FormalTerm;
        name::Symbol=:x, kind::FormalKind=ObjectKind, context=nothing)
    _require_kind(domain, SetKind, "existential binder domain")
    parent_context = context === nothing ? FormationContext() : context
    parent_context isa FormationContext || throw(ArgumentError(
        "context must be a FormationContext"))
    variable = _SurfaceVariableTerm(name, kind, domain)
    local_context = extend_formation_context(parent_context,
        membership_formula(variable, domain))
    body = applicable(body_builder, variable, local_context) ?
        body_builder(variable, local_context) : body_builder(variable)
    body isa FormalFormula || throw(ArgumentError(
        "an exists_in body builder must return a FormalFormula"))
    surface = _SurfaceExistsInFormula(domain, variable, body)
    has_free_context_variables = any(_has_free_surface_variables(fact)
        for fact in parent_context.facts)
    return _has_free_surface_variables(surface) || has_free_context_variables ? surface :
        canonicalize(surface; context=parent_context)
end

exists_in(domain::FormalTerm, body_builder::Function; kwargs...) =
    exists_in(body_builder, domain; kwargs...)

function _has_free_surface_variables(node::_FormalIRNode, bound=())
    if node isa Union{_ScopedRecipeSet,_ScopedMembershipFormula}
        return any(v -> _nominal_binder_index(v.identity, bound) === nothing, _recipe_captures(node))
    elseif node isa _SurfaceVariableTerm
        return _nominal_binder_index(node.identity, bound) === nothing
    elseif node isa _SurfaceForAllInFormula || node isa _SurfaceExistsInFormula
        _has_free_surface_variables(node.domain, bound) && return true
        return _has_free_surface_variables(node.body, (node.variable.identity, bound...))
    elseif node isa _PhaseFSetTerm
        return any(child -> _has_free_surface_variables(child, bound),
            _phase_f_children(node))
    end
    for i in 1:fieldcount(typeof(node))
        value = getfield(node, i)
        value isa _FormalIRNode && _has_free_surface_variables(value, bound) && return true
        value isa Tuple && any(v -> v isa _FormalIRNode &&
            _has_free_surface_variables(v, bound), value) && return true
    end
    return false
end

function _nominal_binder_index(identity, binders)
    return findfirst(id -> id === identity, binders)
end

function _canonicalize_term(term::FormalTerm, binders)
    if term isa _ScopedRecipeSet
        return _lower_recipe(term, binders)
    elseif term isa _SurfaceVariableTerm
        index = _nominal_binder_index(term.identity, binders)
        index === nothing && throw(ArgumentError(
            "surface variable $(term.name) is not enclosed by its binder"))
        return BoundVariableTerm(index - 1, term.kind)
    elseif term isa MapApplicationTerm
        return _make_map_application(_canonicalize_term(term.map, binders),
            _canonicalize_term(term.argument, binders),
            _canonicalize_formula(term.qualification, binders))
    elseif term isa PairTerm
        return _make_pair(_canonicalize_term(term.product, binders),
            _canonicalize_term(term.first, binders),
            _canonicalize_term(term.second, binders),
            _canonicalize_formula(term.first_qualification, binders),
            _canonicalize_formula(term.second_qualification, binders))
    elseif term isa FormalMapSymbol
        return FormalMapSymbol(term.semantic_id,
            _canonicalize_term(term.source_set, binders),
            _canonicalize_term(term.actual_domain, binders),
            _canonicalize_term(term.target_set, binders),
            term.argument_kind, term.result_kind)
    elseif term isa FormalRelationSymbol
        return FormalRelationSymbol(term.semantic_id,
            _canonicalize_term(term.left_set, binders),
            _canonicalize_term(term.right_set, binders),
            term.left_kind, term.right_kind)
    elseif term isa ProductSetTerm
        return ProductSetTerm(_canonicalize_term(term.left_set, binders),
            _canonicalize_term(term.right_set, binders))
    elseif _is_phase_g_expression(term)
        return _phase_g_rebuild(term,
            child -> _canonicalize_term(child, binders))
    elseif term isa _PhaseFSetTerm
        return _phase_f_rebuild(term,
            (child, depth) -> _canonicalize_term(child,
                (ntuple(_ -> nothing, depth)..., binders...)),
            (child, depth) -> _canonicalize_formula(child,
                (ntuple(_ -> nothing, depth)..., binders...)), 0)
    end
    return term
end

function _canonicalize_formula(formula::FormalFormula, binders)
    if formula isa _ScopedMembershipFormula
        return _lower_recipe(formula, binders)
    elseif formula isa MembershipFormula
        return MembershipFormula(_canonicalize_term(formula.element, binders),
            _canonicalize_term(formula.set, binders))
    elseif formula isa SubsetFormula
        return SubsetFormula(_canonicalize_term(formula.subset, binders),
            _canonicalize_term(formula.ambient, binders))
    elseif formula isa ElementEqualityFormula
        return _make_element_equality(_canonicalize_term(formula.context, binders),
            _canonicalize_term(formula.left, binders),
            _canonicalize_term(formula.right, binders),
            _canonicalize_formula(formula.left_qualification, binders),
            _canonicalize_formula(formula.right_qualification, binders))
    elseif formula isa RelationFormula
        return _make_relation_formula(_canonicalize_term(formula.relation, binders),
            _canonicalize_term(formula.left, binders),
            _canonicalize_term(formula.right, binders),
            _canonicalize_formula(formula.left_qualification, binders),
            _canonicalize_formula(formula.right_qualification, binders))
    elseif formula isa AndFormula
        return AndFormula(_canonicalize_formula(formula.left, binders),
            _canonicalize_formula(formula.right, binders))
    elseif formula isa OrFormula
        return OrFormula(_canonicalize_formula(formula.left, binders),
            _canonicalize_formula(formula.right, binders))
    elseif formula isa ImpliesFormula
        return ImpliesFormula(_canonicalize_formula(formula.antecedent, binders),
            _canonicalize_formula(formula.consequent, binders))
    elseif formula isa _SurfaceForAllInFormula
        domain = _canonicalize_term(formula.domain, binders)
        body = _canonicalize_formula(formula.body,
            (formula.variable.identity, binders...))
        return _make_forall_in(domain, formula.variable.kind, body)
    elseif formula isa _SurfaceExistsInFormula
        domain = _canonicalize_term(formula.domain, binders)
        body = _canonicalize_formula(formula.body,
            (formula.variable.identity, binders...))
        return _make_exists_in(domain, formula.variable.kind, body)
    elseif formula isa ForAllInFormula
        return _make_forall_in(_canonicalize_term(formula.domain, binders),
            formula.binder_kind,
            _canonicalize_formula(formula.body, (nothing, binders...)))
    elseif formula isa ExistsInFormula
        return _make_exists_in(_canonicalize_term(formula.domain, binders),
            formula.binder_kind,
            _canonicalize_formula(formula.body, (nothing, binders...)))
    end
    return formula
end

"""Elaborate surface binders into canonical, name-independent de Bruijn IR."""
function canonicalize(formula::FormalFormula; context=nothing)
    _has_free_surface_variables(formula) && throw(ArgumentError(
        "cannot canonicalize a formula with an unbound surface variable"))
    core = _canonicalize_formula(formula, ())
    return _validate_canonical_formations(core, context)
end

function canonicalize(term::FormalTerm; context=nothing)
    core = _canonicalize_term(term, ())
    return _validate_canonical_formations(core, context)
end

function portability(formula::ForAllInFormula)
    return _combine_portability(formula.domain, formula.body)
end
function portability(formula::ExistsInFormula)
    return _combine_portability(formula.domain, formula.body)
end
portability(::_SurfaceForAllInFormula) = SessionLocal
portability(::_SurfaceExistsInFormula) = SessionLocal
