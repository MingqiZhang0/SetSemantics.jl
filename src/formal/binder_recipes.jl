# Exact dependency discovery walks source syntax, subtracting only structurally
# owned nominal binders. FormationContext is qualification, never liveness.
Base.@nospecializeinfer function _recipe_collect_free!(result, recipe, depth, binders)
    Base.@nospecialize recipe binders
    t(node, d=depth, b=binders) = _collect_free_term!(result, node, d, b)
    f(node, d=depth, b=binders) = _collect_free_formula!(result, node, d, b)
    if recipe isa _ScopedComprehension
        t(recipe.ambient); t(recipe.variable.binder_domain)
        f(recipe.body, depth + 1, (recipe.variable.identity, binders...))
    elseif recipe isa FormalSetFamily
        t(recipe.index_set); t(recipe.ambient); t(recipe.body, depth + 1)
    elseif recipe isa _ScopedSetFamily
        t(recipe.index_set); t(recipe.ambient); t(recipe.variable.binder_domain)
        t(recipe.body, depth + 1, (recipe.variable.identity, binders...))
    elseif recipe isa _ScopedIndexedSet
        _recipe_collect_free!(result, recipe.family, depth, binders)
    elseif recipe isa _ScopedFamilyValue
        _recipe_collect_free!(result, recipe.family, depth, binders)
        t(recipe.index)
    elseif recipe isa _ScopedMapApplication
        t(recipe.producer); t(recipe.argument); f(recipe.requirement)
    elseif recipe isa _ScopedFullTargetPreimage
        t(recipe.producer); t(recipe.subset)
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

"""Collect open de Bruijn coordinates using the existing binder-depth walker."""
function _collect_open_bound_dependencies!(result, source,
        depth::Int=0, binders=())
    free = Any[]
    if source isa Union{_ScopedSetFamily,FormalSetFamily}
        _recipe_collect_free!(free, source, depth, binders)
    elseif source isa FormalTerm
        _collect_free_term!(free, source, depth, binders)
    else
        _collect_free_formula!(free, source, depth, binders)
    end
    for dependency in free
        if dependency isa Tuple && length(dependency) == 3 &&
                dependency[1] === :bound &&
                !any(existing -> isequal(existing, dependency), result)
            push!(result, dependency)
        end
    end
    return result
end

function _open_bound_dependencies(source)
    result = Any[]
    _collect_open_bound_dependencies!(result, source)
    return Tuple(result)
end

_has_open_bound_dependencies(source) =
    !isempty(_open_bound_dependencies(source))

function _has_contextual_source_dependencies(source)
    if source isa Union{_ScopedRecipeSet,_ScopedMembershipFormula,
            _ScopedMapApplication,_ScopedSetFamily}
        return !isempty(_recipe_captures(source)) ||
            _has_open_bound_dependencies(source)
    end
    captures = Any[]
    if source isa FormalTerm
        _collect_free_term!(captures, source, 0, ())
    else
        _collect_free_formula!(captures, source, 0, ())
    end
    return any(item -> item isa _SurfaceVariableTerm, captures) ||
        any(item -> item isa Tuple && length(item) == 3 &&
            item[1] === :bound, captures)
end

function _contains_deferred_reduction_source(source::_FormalIRNode)
    source isa Union{_ScopedRecipeSet,_ScopedMembershipFormula,
        _ScopedMapApplication} && return true
    for index in 1:fieldcount(typeof(source))
        child = getfield(source, index)
        if child isa _FormalIRNode
            _contains_deferred_reduction_source(child) && return true
        elseif child isa Tuple
            any(item -> item isa _FormalIRNode &&
                _contains_deferred_reduction_source(item), child) && return true
        end
    end
    return false
end

function _validate_reduction_source_lexically(source,
        environment::_ReductionEnvironment)
    for capture in _recipe_captures(source)
        any(frame -> frame.identity === capture.identity, environment.frames) ||
            throw(ArgumentError(
                "nominal source dependency has no exact owner in the current binder frames"))
    end
    for dependency in _open_bound_dependencies(source)
        index, kind = dependency[2], dependency[3]
        index + 1 <= length(environment.frames) || throw(ArgumentError(
            "open bound variable index $index is outside the current binder frames"))
        environment.frames[index + 1].kind === kind || throw(ArgumentError(
            "open bound variable kind does not match its current binder frame"))
    end
    return nothing
end

"""Normalize a capture-free scoped recipe through the canonical validation path.

Recipes with live nominal dependencies remain session-local source syntax. A
capture-free recipe is lowered only when canonical formation validation can
complete with the facts currently available; otherwise it stays recipe-aware
for a later semantic consumer that can supply those facts.
"""
function _scoped_recipe_normalization(recipe; context=nothing)
    recipe isa Union{_ScopedRecipeSet,_ScopedMembershipFormula,
        _ScopedMapApplication} ||
        return (state=:canonical, value=recipe)
    isempty(_recipe_captures(recipe)) ||
        return (state=:captured, value=recipe)
    _has_open_bound_dependencies(recipe) &&
        return (state=:deferred, value=recipe)
    try
        return (state=:normalized,
            value=canonicalize(recipe; context))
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
    _requires_family_value_retention(f, index) &&
        return _ScopedFamilyValue(f, index)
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
        retained = _ScopedMembershipFormula(element, set, required)
        if _has_contextual_source_dependencies(retained)
            if !_contains_deferred_reduction_source(element) &&
                    !_contains_deferred_reduction_source(set)
                _check_qualification(_available_formation_facts(context, element),
                    required, "bounded set membership")
            end
            return retained
        end
        _check_qualification(_available_formation_facts(context, element), required,
            "bounded set membership")
        return retained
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


function _reduction_formation_context(context, binders,
        environment::_ReductionEnvironment)
    facts = context === nothing ? () : context isa FormationContext ?
        context.facts : throw(ArgumentError("context must be a FormationContext"))
    actual_binders = _reduction_binder_identities(environment)
    return FormationContext(Tuple(_canonicalize_formula(fact, actual_binders, context,
        _reduction_environment_context(environment, context)) for fact in facts))
end

Base.@nospecializeinfer function _lower_recipe(recipe, binders; context=nothing,
        environment=_ReductionEnvironment(context))
    Base.@nospecialize recipe binders
    # PROV-14: validate the entire source before semantic expansion can erase a
    # dependency (e.g. membership in an empty family reduces to Bottom).
    _validate_reduction_source_lexically(recipe, environment)
    if recipe isa FormalSetFamily
        return recipe
    elseif recipe isa _ScopedComprehension
        ambient = _canonicalize_term(recipe.ambient, binders, context, environment)
        local_fact = _binder_local_membership_fact(recipe.variable, ambient)
        body_context = _canonicalization_context_under_binder(context, local_fact)
        body_environment = _reduction_environment_under(
            _reduction_environment_context(environment, body_context),
            recipe.variable.identity, recipe.variable.kind, body_context)
        return ComprehensionSetTerm(ambient, recipe.element_kind,
            _canonicalize_formula(recipe.body,
                (recipe.variable.identity, binders...), body_context,
                body_environment), _SET_CALCULUS_SEAL)
    elseif recipe isa _ScopedSetFamily
        index_set = _canonicalize_term(recipe.index_set, binders, context, environment)
        ambient = _canonicalize_term(recipe.ambient, binders, context, environment)
        index_domain = _semantic_domain(index_set, recipe.index_kind)
        local_fact = _binder_local_membership_fact(recipe.variable,
            index_domain.formation_domain)
        body_context = _canonicalization_context_under_binder(context, local_fact)
        body_environment = _reduction_environment_under(
            _reduction_environment_context(environment, body_context),
            recipe.variable.identity, recipe.variable.kind, body_context)
        return FormalSetFamily(index_set, recipe.index_kind, ambient,
            recipe.element_kind, _canonicalize_term(recipe.body,
                (recipe.variable.identity, binders...), body_context,
                body_environment), _SET_CALCULUS_SEAL)
    elseif recipe isa _ScopedIndexedSet
        family = _lower_recipe(recipe.family, binders; context, environment)
        return recipe.universal ? indexed_intersection(family) : indexed_union(family)
    elseif recipe isa _ScopedFamilyValue
        family = _lower_recipe(recipe.family, binders; context, environment)
        index = _canonicalize_term(recipe.index, binders, context, environment)
        # The index has crossed the actual lexical traversal above. Rebuild the
        # current formation context in that frame, then let family_value derive
        # index membership from the lowered child rather than deferred metadata.
        current = _reduction_formation_context(context, binders, environment)
        return family_value(family, index; context=current)
    elseif recipe isa _ScopedMembershipFormula
        _validate_reduction_source_lexically(recipe, environment)
        return _lower_scoped_membership(recipe, binders, context, environment)
    elseif recipe isa _ScopedMapApplication
        _validate_reduction_source_lexically(recipe, environment)
        return _lower_scoped_map_application(recipe, binders, context, environment)
    elseif recipe isa _ScopedFullTargetPreimage
        _validate_reduction_source_lexically(recipe, environment)
        return _lower_scoped_full_target_preimage(recipe, binders, context,
            environment)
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
        ambient = mt(recipe.ambient, depth)
        variable = _surface_variable_with_domain(recipe.variable,
            mt(recipe.variable.binder_domain, depth))
        _ScopedComprehension(ambient, recipe.element_kind, variable,
            mf(recipe.body, depth + 1))
    elseif recipe isa _ScopedSetFamily
        index_set = mt(recipe.index_set, depth)
        ambient = mt(recipe.ambient, depth)
        variable = _surface_variable_with_domain(recipe.variable,
            mt(recipe.variable.binder_domain, depth))
        _ScopedSetFamily(index_set, recipe.index_kind, ambient,
            recipe.element_kind, variable, mt(recipe.body, depth + 1))
    elseif recipe isa _ScopedIndexedSet
        _ScopedIndexedSet(_recipe_rebuild(recipe.family, mt, mf, depth),
            recipe.universal)
    elseif recipe isa _ScopedFamilyValue
        _ScopedFamilyValue(_recipe_rebuild(recipe.family, mt, mf, depth),
            mt(recipe.index, depth))
    elseif recipe isa _ScopedMembershipFormula
        _ScopedMembershipFormula(mt(recipe.element, depth), mt(recipe.set, depth),
            mf(recipe.qualification, depth))
    elseif recipe isa _ScopedMapApplication
        producer = mt(recipe.producer, depth)
        argument = mt(recipe.argument, depth)
        signature = _formal_map_signature(producer)
        _ScopedMapApplication(producer, argument,
            membership_formula(argument, signature.domain), signature.result_kind)
    elseif recipe isa _ScopedFullTargetPreimage
        _ScopedFullTargetPreimage(mt(recipe.producer, depth),
            mt(recipe.subset, depth))
    elseif recipe isa Union{_SurfaceForAllInFormula,_SurfaceExistsInFormula}
        domain = mt(recipe.domain, depth)
        variable = _surface_variable_with_domain(recipe.variable,
            mt(recipe.variable.binder_domain, depth))
        typeof(recipe)(domain, variable, mf(recipe.body, depth + 1))
    else
        throw(ArgumentError("unknown scoped recipe"))
    end
    # BIND-14 recipes are source syntax. A transformation changes that syntax,
    # but does not itself authorize contextual reduction.
    rebuilt isa Union{_ScopedMapApplication,_ScopedFullTargetPreimage,
            _ScopedMembershipFormula} && return rebuilt
    return _normalize_scoped_recipe(rebuilt)
end
