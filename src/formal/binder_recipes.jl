# Exact dependency discovery walks source syntax, subtracting only structurally
# owned nominal binders. FormationContext is qualification, never liveness.
Base.@nospecializeinfer function _recipe_collect_free!(result, recipe, depth, binders)
    Base.@nospecialize recipe binders
    t(node, d=depth, b=binders) = _collect_free_term!(result, node, d, b)
    f(node, d=depth, b=binders) = _collect_free_formula!(result, node, d, b)
    if recipe isa _ScopedComprehension
        t(recipe.ambient)
        f(recipe.body, depth + 1, (recipe.variable.identity, binders...))
    elseif recipe isa FormalSetFamily
        t(recipe.index_set); t(recipe.ambient); t(recipe.body, depth + 1)
    elseif recipe isa _ScopedSetFamily
        t(recipe.index_set); t(recipe.ambient)
        t(recipe.body, depth + 1, (recipe.variable.identity, binders...))
    elseif recipe isa _ScopedIndexedSet
        _recipe_collect_free!(result, recipe.family, depth, binders)
    elseif recipe isa _ScopedFamilyValue
        _recipe_collect_free!(result, recipe.family, depth, binders)
        t(recipe.index)
    elseif recipe isa _ScopedMembershipFormula
        t(recipe.element); t(recipe.set); f(recipe.qualification)
    end
    return result
end

function _recipe_captures(recipe)
    Base.@nospecialize recipe
    result = Any[]
    _recipe_collect_free!(result, recipe, 0, ())
    return Tuple(v for v in result if v isa _SurfaceVariableTerm)
end

"""Normalize a capture-free scoped recipe through the canonical validation path.

Recipes with live nominal dependencies remain session-local source syntax. A
capture-free recipe is lowered only when canonical formation validation can
complete with the facts currently available; otherwise it stays recipe-aware
for a later semantic consumer that can supply those facts.
"""
function _scoped_recipe_normalization(recipe; context=nothing)
    recipe isa Union{_ScopedRecipeSet,_ScopedMembershipFormula} ||
        return (state=:canonical, value=recipe)
    isempty(_recipe_captures(recipe)) ||
        return (state=:captured, value=recipe)
    normalization_context = context
    if normalization_context === nothing && recipe isa _ScopedMembershipFormula
        normalization_context = FormationContext(recipe.qualification)
    end
    try
        return (state=:normalized,
            value=canonicalize(recipe; context=normalization_context))
    catch error
        if error isa ArgumentError &&
                occursin("requires the scoped fact", sprint(showerror, error))
            return (state=:deferred, value=recipe)
        end
        rethrow()
    end
end

_normalize_scoped_recipe(recipe; context=nothing) =
    _scoped_recipe_normalization(recipe; context).value

_phase_f_ambient(s::_ScopedComprehension) = s.ambient
_phase_f_ambient(s::Union{_ScopedIndexedSet,_ScopedFamilyValue}) = s.family.ambient
_phase_f_element_kind(s::_ScopedComprehension) = s.element_kind
_phase_f_element_kind(s::Union{_ScopedIndexedSet,_ScopedFamilyValue}) = s.family.element_kind

indexed_union(f::_ScopedSetFamily) = _ScopedIndexedSet(f, false)
indexed_intersection(f::_ScopedSetFamily) = _ScopedIndexedSet(f, true)

function family_value(f::_ScopedSetFamily, index::FormalTerm;
        context::FormationContext=FormationContext())
    formal_kind(index) === f.index_kind || throw(ArgumentError("family index kind mismatch"))
    domain = _semantic_domain(f.index_set, f.index_kind).formation_domain
    _check_qualification(_available_formation_facts(context, index),
        membership_formula(index, domain), "family index")
    return _ScopedFamilyValue(f, index)
end

function _scoped_membership(element, set, context)
    # Check source qualification without erasing nominal identity. Store only the
    # actual required fact, not a mutable context or unrelated context dependencies.
    if set isa Union{_BoundedSetTerm,_ScopedRecipeSet}
        formal_kind(element) === _phase_f_element_kind(set) ||
            throw(ArgumentError("set element kind mismatch"))
        required = membership_formula(element, _phase_f_ambient(set))
        _check_qualification(_available_formation_facts(context, element), required,
            "bounded set membership")
        return _ScopedMembershipFormula(element, set, required)
    elseif set isa PowerSetTerm
        return formal_subset_formula(element, set.base; element_kind=set.element_kind,
            context)
    end
    return membership_formula(element, set)
end

function _validate_recipe_captures(recipe, binders)
    for capture in _recipe_captures(recipe)
        _nominal_binder_index(capture.identity, binders) !== nothing || throw(ArgumentError(
            "scoped object capture is no longer active in its enclosing binder"))
    end
    return nothing
end

Base.@nospecializeinfer function _lower_recipe(recipe, binders)
    Base.@nospecialize recipe binders
    # PROV-14: validate the entire source before semantic expansion can erase a
    # dependency (e.g. membership in an empty family reduces to Bottom).
    _validate_recipe_captures(recipe, binders)
    if recipe isa FormalSetFamily
        return recipe
    elseif recipe isa _ScopedComprehension
        return ComprehensionSetTerm(_canonicalize_term(recipe.ambient, binders),
            recipe.element_kind, _canonicalize_formula(recipe.body,
                (recipe.variable.identity, binders...)), _SET_CALCULUS_SEAL)
    elseif recipe isa _ScopedSetFamily
        return FormalSetFamily(_canonicalize_term(recipe.index_set, binders),
            recipe.index_kind, _canonicalize_term(recipe.ambient, binders),
            recipe.element_kind, _canonicalize_term(recipe.body,
                (recipe.variable.identity, binders...)), _SET_CALCULUS_SEAL)
    elseif recipe isa _ScopedIndexedSet
        family = _lower_recipe(recipe.family, binders)
        return recipe.universal ? indexed_intersection(family) : indexed_union(family)
    elseif recipe isa _ScopedFamilyValue
        family = _lower_recipe(recipe.family, binders)
        index = _canonicalize_term(recipe.index, binders)
        domain = _semantic_domain(family.index_set, family.index_kind).formation_domain
        return family_value(family, index;
            context=FormationContext(membership_formula(index, domain)))
    elseif recipe isa _ScopedMembershipFormula
        element = _lower_substitution_replacement(recipe.element, binders)
        set = _canonicalize_term(recipe.set, binders)
        qualification = _canonicalize_formula(recipe.qualification, binders)
        return set_membership_formula(element, set;
            context=FormationContext(qualification))
    end
    throw(ArgumentError("unknown scoped recipe"))
end

_is_recipe_formula(f) = f isa Union{_ScopedMembershipFormula,
    _SurfaceForAllInFormula,_SurfaceExistsInFormula}

# Rebuild only immutable source. Depth protects explicit expert BVs underneath
# owned binders; nominal captures keep their identity and are never shifted.
Base.@nospecializeinfer function _recipe_rebuild(recipe, mt, mf, depth)
    Base.@nospecialize recipe mt mf
    rebuilt = if recipe isa FormalSetFamily
        _phase_f_rebuild(indexed_union(recipe), mt, mf, depth).family
    elseif recipe isa _ScopedComprehension
        _ScopedComprehension(mt(recipe.ambient, depth), recipe.element_kind,
            recipe.variable, mf(recipe.body, depth + 1))
    elseif recipe isa _ScopedSetFamily
        _ScopedSetFamily(mt(recipe.index_set, depth), recipe.index_kind,
            mt(recipe.ambient, depth), recipe.element_kind, recipe.variable,
            mt(recipe.body, depth + 1))
    elseif recipe isa _ScopedIndexedSet
        _ScopedIndexedSet(_recipe_rebuild(recipe.family, mt, mf, depth),
            recipe.universal)
    elseif recipe isa _ScopedFamilyValue
        _ScopedFamilyValue(_recipe_rebuild(recipe.family, mt, mf, depth),
            mt(recipe.index, depth))
    elseif recipe isa _ScopedMembershipFormula
        _ScopedMembershipFormula(mt(recipe.element, depth), mt(recipe.set, depth),
            mf(recipe.qualification, depth))
    elseif recipe isa Union{_SurfaceForAllInFormula,_SurfaceExistsInFormula}
        typeof(recipe)(mt(recipe.domain, depth), recipe.variable,
            mf(recipe.body, depth + 1))
    else
        throw(ArgumentError("unknown scoped recipe"))
    end
    return _normalize_scoped_recipe(rebuilt)
end
