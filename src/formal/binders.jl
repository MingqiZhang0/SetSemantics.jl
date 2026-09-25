"""A bounded universal formula in canonical de Bruijn form."""
struct ForAllInFormula <: FormalFormula
    domain::FormalTerm
    binder_kind::FormalKind
    body::FormalFormula

    function ForAllInFormula(domain::FormalTerm, binder_kind::FormalKind,
            body::FormalFormula)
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
            body::FormalFormula)
        _require_kind(domain, SetKind, "existential binder domain")
        _require_term_kind(binder_kind)
        _check_bound_kinds(body, (binder_kind,))
        return new(domain, binder_kind, body)
    end
end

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
        name::Symbol=:x, kind::FormalKind=ObjectKind)
    _require_kind(domain, SetKind, "universal binder domain")
    variable = _SurfaceVariableTerm(name, kind)
    body = body_builder(variable)
    body isa FormalFormula || throw(ArgumentError(
        "a forall_in body builder must return a FormalFormula"))
    surface = _SurfaceForAllInFormula(domain, variable, body)
    return _has_free_surface_variables(surface) ? surface : canonicalize(surface)
end

forall_in(domain::FormalTerm, body_builder::Function; kwargs...) =
    forall_in(body_builder, domain; kwargs...)

"""Build a bounded existential formula with a fresh nominal surface variable."""
function exists_in(body_builder::Function, domain::FormalTerm;
        name::Symbol=:x, kind::FormalKind=ObjectKind)
    _require_kind(domain, SetKind, "existential binder domain")
    variable = _SurfaceVariableTerm(name, kind)
    body = body_builder(variable)
    body isa FormalFormula || throw(ArgumentError(
        "an exists_in body builder must return a FormalFormula"))
    surface = _SurfaceExistsInFormula(domain, variable, body)
    return _has_free_surface_variables(surface) ? surface : canonicalize(surface)
end

exists_in(domain::FormalTerm, body_builder::Function; kwargs...) =
    exists_in(body_builder, domain; kwargs...)

function _has_free_surface_variables(node::_FormalIRNode, bound=())
    if node isa _SurfaceVariableTerm
        return !any(identity -> identity === node.identity, bound)
    elseif node isa _SurfaceForAllInFormula || node isa _SurfaceExistsInFormula
        _has_free_surface_variables(node.domain, bound) && return true
        return _has_free_surface_variables(node.body, (node.variable.identity, bound...))
    end
    for i in 1:fieldcount(typeof(node))
        value = getfield(node, i)
        value isa _FormalIRNode && _has_free_surface_variables(value, bound) && return true
    end
    return false
end

function _canonicalize_term(term::FormalTerm, binders)
    if term isa _SurfaceVariableTerm
        index = findfirst(identity -> identity === term.identity, binders)
        index === nothing && throw(ArgumentError(
            "surface variable $(term.name) is not enclosed by its binder"))
        return BoundVariableTerm(index - 1, term.kind)
    elseif term isa MapApplicationTerm
        return MapApplicationTerm(_canonicalize_term(term.map, binders),
            _canonicalize_term(term.argument, binders))
    elseif term isa PairTerm
        return PairTerm(_canonicalize_term(term.product, binders),
            _canonicalize_term(term.first, binders),
            _canonicalize_term(term.second, binders))
    end
    return term
end

function _canonicalize_formula(formula::FormalFormula, binders)
    if formula isa MembershipFormula
        return MembershipFormula(_canonicalize_term(formula.element, binders),
            _canonicalize_term(formula.set, binders))
    elseif formula isa SubsetFormula
        return SubsetFormula(_canonicalize_term(formula.subset, binders),
            _canonicalize_term(formula.ambient, binders))
    elseif formula isa ElementEqualityFormula
        return ElementEqualityFormula(_canonicalize_term(formula.context, binders),
            _canonicalize_term(formula.left, binders),
            _canonicalize_term(formula.right, binders))
    elseif formula isa RelationFormula
        return RelationFormula(_canonicalize_term(formula.relation, binders),
            _canonicalize_term(formula.left, binders),
            _canonicalize_term(formula.right, binders))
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
        return ForAllInFormula(domain, formula.variable.kind, body)
    elseif formula isa _SurfaceExistsInFormula
        domain = _canonicalize_term(formula.domain, binders)
        body = _canonicalize_formula(formula.body,
            (formula.variable.identity, binders...))
        return ExistsInFormula(domain, formula.variable.kind, body)
    end
    return formula
end

"""Elaborate surface binders into canonical, name-independent de Bruijn IR."""
function canonicalize(formula::FormalFormula)
    _has_free_surface_variables(formula) && throw(ArgumentError(
        "cannot canonicalize a formula with an unbound surface variable"))
    return _canonicalize_formula(formula, ())
end

canonicalize(term::FormalTerm) = _canonicalize_term(term, ())

function portability(formula::ForAllInFormula)
    return _combine_portability(formula.domain, formula.body)
end
function portability(formula::ExistsInFormula)
    return _combine_portability(formula.domain, formula.body)
end
portability(::_SurfaceForAllInFormula) = SessionLocal
portability(::_SurfaceExistsInFormula) = SessionLocal
