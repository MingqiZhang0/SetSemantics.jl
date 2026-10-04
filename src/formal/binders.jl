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

function _canonicalization_context_under_binder(context, local_fact::MembershipFormula)
    facts = if context === nothing
        ()
    elseif context isa FormationContext
        context.facts
    else
        throw(ArgumentError("context must be a FormationContext"))
    end
    shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
    return FormationContext((shifted..., local_fact))
end

function _canonicalization_context_for_phase_f_child(context,
        term, depth::Int)
    depth == 0 && return context
    facts = context === nothing ? () : context.facts
    for _ in 1:depth
        facts = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
    end
    local_fact = if term isa ComprehensionSetTerm
        membership_formula(BoundVariableTerm(0, term.element_kind),
            _shift_term(term.ambient, depth, 0))
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        domain = _semantic_domain(term.family.index_set,
            term.family.index_kind).formation_domain
        membership_formula(BoundVariableTerm(0, term.family.index_kind),
            _shift_term(domain, depth, 0))
    else
        return FormationContext(facts)
    end
    return FormationContext((facts..., local_fact))
end

_canonicalize_term(term::FormalTerm, binders) =
    _canonicalize_term(term, binders, nothing)

function _canonicalize_term(term::FormalTerm, binders, context)
    canonicalize_term(node, scope=binders, local_context=context) =
        _canonicalize_term(node, scope, local_context)
    canonicalize_formula(node, scope=binders, local_context=context) =
        _canonicalize_formula(node, scope, local_context)
    if term isa _ScopedRecipeSet
        return _lower_recipe(term, binders; context)
    elseif term isa _SurfaceVariableTerm
        index = _nominal_binder_index(term.identity, binders)
        index === nothing && throw(ArgumentError(
            "surface variable $(term.name) is not enclosed by its binder"))
        return BoundVariableTerm(index - 1, term.kind)
    elseif term isa MapApplicationTerm
        return _make_map_application(canonicalize_term(term.map),
            canonicalize_term(term.argument),
            canonicalize_formula(term.qualification))
    elseif term isa PairTerm
        return _make_pair(canonicalize_term(term.product),
            canonicalize_term(term.first), canonicalize_term(term.second),
            canonicalize_formula(term.first_qualification),
            canonicalize_formula(term.second_qualification))
    elseif term isa FormalMapSymbol
        return FormalMapSymbol(term.semantic_id,
            canonicalize_term(term.source_set),
            canonicalize_term(term.actual_domain),
            canonicalize_term(term.target_set),
            term.argument_kind, term.result_kind)
    elseif term isa FormalRelationSymbol
        return FormalRelationSymbol(term.semantic_id,
            canonicalize_term(term.left_set),
            canonicalize_term(term.right_set),
            term.left_kind, term.right_kind)
    elseif term isa ProductSetTerm
        return ProductSetTerm(canonicalize_term(term.left_set),
            canonicalize_term(term.right_set))
    elseif _is_phase_g_expression(term)
        return _phase_g_rebuild(term,
            child -> canonicalize_term(child))
    elseif term isa _PhaseFSetTerm
        return _phase_f_rebuild(term,
            (child, depth) -> canonicalize_term(child,
                (ntuple(_ -> nothing, depth)..., binders...),
                _canonicalization_context_for_phase_f_child(context, term, depth)),
            (child, depth) -> canonicalize_formula(child,
                (ntuple(_ -> nothing, depth)..., binders...),
                _canonicalization_context_for_phase_f_child(context, term, depth)), 0)
    end
    return term
end

_canonicalize_formula(formula::FormalFormula, binders) =
    _canonicalize_formula(formula, binders, nothing)

function _canonicalize_formula(formula::FormalFormula, binders, context)
    canonicalize_term(node, scope=binders, local_context=context) =
        _canonicalize_term(node, scope, local_context)
    canonicalize_formula(node, scope=binders, local_context=context) =
        _canonicalize_formula(node, scope, local_context)
    if formula isa _ScopedMembershipFormula
        return _lower_recipe(formula, binders; context)
    elseif formula isa MembershipFormula
        return MembershipFormula(canonicalize_term(formula.element),
            canonicalize_term(formula.set))
    elseif formula isa SubsetFormula
        return SubsetFormula(canonicalize_term(formula.subset),
            canonicalize_term(formula.ambient))
    elseif formula isa ElementEqualityFormula
        return _make_element_equality(canonicalize_term(formula.context),
            canonicalize_term(formula.left), canonicalize_term(formula.right),
            canonicalize_formula(formula.left_qualification),
            canonicalize_formula(formula.right_qualification))
    elseif formula isa RelationFormula
        return _make_relation_formula(canonicalize_term(formula.relation),
            canonicalize_term(formula.left), canonicalize_term(formula.right),
            canonicalize_formula(formula.left_qualification),
            canonicalize_formula(formula.right_qualification))
    elseif formula isa AndFormula
        return AndFormula(canonicalize_formula(formula.left),
            canonicalize_formula(formula.right))
    elseif formula isa OrFormula
        return OrFormula(canonicalize_formula(formula.left),
            canonicalize_formula(formula.right))
    elseif formula isa ImpliesFormula
        return ImpliesFormula(canonicalize_formula(formula.antecedent),
            canonicalize_formula(formula.consequent))
    elseif formula isa _SurfaceForAllInFormula
        domain = canonicalize_term(formula.domain)
        local_fact = membership_formula(formula.variable,
            formula.variable.binder_domain)
        body_context = _canonicalization_context_under_binder(context, local_fact)
        body = canonicalize_formula(formula.body,
            (formula.variable.identity, binders...), body_context)
        return _make_forall_in(domain, formula.variable.kind, body)
    elseif formula isa _SurfaceExistsInFormula
        domain = canonicalize_term(formula.domain)
        local_fact = membership_formula(formula.variable,
            formula.variable.binder_domain)
        body_context = _canonicalization_context_under_binder(context, local_fact)
        body = canonicalize_formula(formula.body,
            (formula.variable.identity, binders...), body_context)
        return _make_exists_in(domain, formula.variable.kind, body)
    elseif formula isa ForAllInFormula
        domain = canonicalize_term(formula.domain)
        local_fact = membership_formula(BoundVariableTerm(0, formula.binder_kind),
            _shift_term(domain, 1, 0))
        body_context = _canonicalization_context_under_binder(context, local_fact)
        return _make_forall_in(domain, formula.binder_kind,
            canonicalize_formula(formula.body, (nothing, binders...), body_context))
    elseif formula isa ExistsInFormula
        domain = canonicalize_term(formula.domain)
        local_fact = membership_formula(BoundVariableTerm(0, formula.binder_kind),
            _shift_term(domain, 1, 0))
        body_context = _canonicalization_context_under_binder(context, local_fact)
        return _make_exists_in(domain, formula.binder_kind,
            canonicalize_formula(formula.body, (nothing, binders...), body_context))
    end
    return formula
end

"""Elaborate surface binders into canonical, name-independent de Bruijn IR."""
function canonicalize(formula::FormalFormula; context=nothing)
    _has_free_surface_variables(formula) && throw(ArgumentError(
        "cannot canonicalize a formula with an unbound surface variable"))
    core = _canonicalize_formula(formula, (), context)
    return _validate_canonical_formations(core, context)
end

function canonicalize(term::FormalTerm; context=nothing)
    core = _canonicalize_term(term, (), context)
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
