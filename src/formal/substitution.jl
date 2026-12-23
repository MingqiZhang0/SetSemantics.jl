function _map_term(term::FormalTerm, mapper)
    replacement = mapper(term)
    replacement === nothing || return replacement
    if term isa MapApplicationTerm
        return _make_map_application(_map_term(term.map, mapper),
            _map_term(term.argument, mapper),
            _map_formula(term.qualification, mapper))
    elseif term isa PairTerm
        return _make_pair(_map_term(term.product, mapper),
            _map_term(term.first, mapper), _map_term(term.second, mapper),
            _map_formula(term.first_qualification, mapper),
            _map_formula(term.second_qualification, mapper))
    elseif term isa FormalMapSymbol
        return FormalMapSymbol(term.semantic_id, _map_term(term.source_set, mapper),
            _map_term(term.actual_domain, mapper), _map_term(term.target_set, mapper),
            term.argument_kind, term.result_kind)
    elseif term isa FormalRelationSymbol
        return FormalRelationSymbol(term.semantic_id, _map_term(term.left_set, mapper),
            _map_term(term.right_set, mapper), term.left_kind, term.right_kind)
    elseif term isa ProductSetTerm
        return ProductSetTerm(_map_term(term.left_set, mapper),
            _map_term(term.right_set, mapper))
    elseif _is_phase_g_expression(term)
        return _phase_g_rebuild(term, child -> _map_term(child, mapper))
    elseif term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
        return _recipe_rebuild(term, (child, _) -> _map_term(child, mapper),
            (child, _) -> _map_formula(child, mapper), 0)
    elseif term isa _PhaseFSetTerm
        return _phase_f_rebuild(term,
            (child, _) -> _map_term(child, mapper),
            (child, _) -> _map_formula(child, mapper), 0)
    end
    return term
end

_no_formula_replacement(::FormalFormula) = nothing

function _map_formula(formula::FormalFormula, term_mapper,
        formula_mapper=_no_formula_replacement)
    replacement = formula_mapper(formula)
    replacement === nothing || return replacement
    if _is_recipe_formula(formula)
        return _recipe_rebuild(formula, (child, _) -> _map_term(child, term_mapper),
            (child, _) -> _map_formula(child, term_mapper, formula_mapper), 0)
    end
    if formula isa MembershipFormula
        return MembershipFormula(_map_term(formula.element, term_mapper),
            _map_term(formula.set, term_mapper))
    elseif formula isa SubsetFormula
        return SubsetFormula(_map_term(formula.subset, term_mapper),
            _map_term(formula.ambient, term_mapper))
    elseif formula isa ElementEqualityFormula
        return _make_element_equality(_map_term(formula.context, term_mapper),
            _map_term(formula.left, term_mapper),
            _map_term(formula.right, term_mapper),
            _map_formula(formula.left_qualification, term_mapper),
            _map_formula(formula.right_qualification, term_mapper))
    elseif formula isa RelationFormula
        return _make_relation_formula(_map_term(formula.relation, term_mapper),
            _map_term(formula.left, term_mapper),
            _map_term(formula.right, term_mapper),
            _map_formula(formula.left_qualification, term_mapper),
            _map_formula(formula.right_qualification, term_mapper))
    elseif formula isa AndFormula
        return AndFormula(_map_formula(formula.left, term_mapper, formula_mapper),
            _map_formula(formula.right, term_mapper, formula_mapper))
    elseif formula isa OrFormula
        return OrFormula(_map_formula(formula.left, term_mapper, formula_mapper),
            _map_formula(formula.right, term_mapper, formula_mapper))
    elseif formula isa ImpliesFormula
        return ImpliesFormula(_map_formula(formula.antecedent, term_mapper, formula_mapper),
            _map_formula(formula.consequent, term_mapper, formula_mapper))
    elseif formula isa ForAllInFormula
        return _make_forall_in(_map_term(formula.domain, term_mapper),
            formula.binder_kind, _map_formula(formula.body, term_mapper, formula_mapper))
    elseif formula isa ExistsInFormula
        return _make_exists_in(_map_term(formula.domain, term_mapper),
            formula.binder_kind, _map_formula(formula.body, term_mapper, formula_mapper))
    end
    return formula
end

function _check_bound_term_kinds(term::FormalTerm, kinds)
    if term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
        throw(ArgumentError("scoped recipes must be closed before core construction"))
    elseif term isa _SurfaceVariableTerm
        throw(ArgumentError("surface variables must be canonicalized before core construction"))
    elseif term isa BoundVariableTerm
        if term.index < length(kinds) && kinds[term.index + 1] !== term.kind
            throw(ArgumentError("bound variable kind does not match its binder"))
        end
    elseif term isa MapApplicationTerm
        _check_bound_term_kinds(term.map, kinds)
        _check_bound_term_kinds(term.argument, kinds)
        _check_bound_kinds(term.qualification, kinds)
    elseif term isa PairTerm
        _check_bound_term_kinds(term.product, kinds)
        _check_bound_term_kinds(term.first, kinds)
        _check_bound_term_kinds(term.second, kinds)
        _check_bound_kinds(term.first_qualification, kinds)
        _check_bound_kinds(term.second_qualification, kinds)
    elseif term isa FormalMapSymbol
        _check_bound_term_kinds(term.source_set, kinds)
        _check_bound_term_kinds(term.actual_domain, kinds)
        _check_bound_term_kinds(term.target_set, kinds)
    elseif term isa FormalRelationSymbol
        _check_bound_term_kinds(term.left_set, kinds)
        _check_bound_term_kinds(term.right_set, kinds)
    elseif term isa ProductSetTerm
        _check_bound_term_kinds(term.left_set, kinds)
        _check_bound_term_kinds(term.right_set, kinds)
    elseif _is_phase_g_expression(term)
        foreach(child -> _check_bound_term_kinds(child, kinds),
            _phase_g_children(term))
    elseif term isa _PhaseFSetTerm
        _phase_f_check_bound_kinds(term, kinds)
    end
    return nothing
end

function _check_bound_kinds(formula::FormalFormula, kinds)
    formula isa _ScopedMembershipFormula && throw(ArgumentError(
        "scoped recipes must be closed before core construction"))
    check(term) = _check_bound_term_kinds(term, kinds)
    if formula isa MembershipFormula
        check(formula.element); check(formula.set)
    elseif formula isa SubsetFormula
        check(formula.subset); check(formula.ambient)
    elseif formula isa ElementEqualityFormula
        check(formula.context); check(formula.left); check(formula.right)
        _check_bound_kinds(formula.left_qualification, kinds)
        _check_bound_kinds(formula.right_qualification, kinds)
    elseif formula isa RelationFormula
        check(formula.relation); check(formula.left); check(formula.right)
        _check_bound_kinds(formula.left_qualification, kinds)
        _check_bound_kinds(formula.right_qualification, kinds)
    elseif formula isa AndFormula || formula isa OrFormula
        _check_bound_kinds(formula.left, kinds)
        _check_bound_kinds(formula.right, kinds)
    elseif formula isa ImpliesFormula
        _check_bound_kinds(formula.antecedent, kinds)
        _check_bound_kinds(formula.consequent, kinds)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        check(formula.domain)
        _check_bound_kinds(formula.body, (formula.binder_kind, kinds...))
    elseif formula isa _SurfaceForAllInFormula || formula isa _SurfaceExistsInFormula
        throw(ArgumentError("surface binders must be canonicalized before core construction"))
    end
    return nothing
end

function _shift_term(term::FormalTerm, amount::Int, cutoff::Int)
    amount == 0 && return term
    if term isa BoundVariableTerm
        if term.index >= cutoff
            shifted = term.index + amount
            shifted >= 0 || throw(ArgumentError("variable shift would create a negative index"))
            return BoundVariableTerm(shifted, term.kind)
        end
        return term
    elseif term isa MapApplicationTerm
        return _make_map_application(_shift_term(term.map, amount, cutoff),
            _shift_term(term.argument, amount, cutoff),
            _shift_formula(term.qualification, amount, cutoff))
    elseif term isa PairTerm
        return _make_pair(_shift_term(term.product, amount, cutoff),
            _shift_term(term.first, amount, cutoff),
            _shift_term(term.second, amount, cutoff),
            _shift_formula(term.first_qualification, amount, cutoff),
            _shift_formula(term.second_qualification, amount, cutoff))
    elseif term isa FormalMapSymbol
        return FormalMapSymbol(term.semantic_id,
            _shift_term(term.source_set, amount, cutoff),
            _shift_term(term.actual_domain, amount, cutoff),
            _shift_term(term.target_set, amount, cutoff),
            term.argument_kind, term.result_kind)
    elseif term isa FormalRelationSymbol
        return FormalRelationSymbol(term.semantic_id,
            _shift_term(term.left_set, amount, cutoff),
            _shift_term(term.right_set, amount, cutoff),
            term.left_kind, term.right_kind)
    elseif term isa ProductSetTerm
        return ProductSetTerm(_shift_term(term.left_set, amount, cutoff),
            _shift_term(term.right_set, amount, cutoff))
    elseif _is_phase_g_expression(term)
        return _phase_g_rebuild(term,
            child -> _shift_term(child, amount, cutoff))
    elseif term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
        return _recipe_rebuild(term,
            (child, depth) -> _shift_term(child, amount, cutoff + depth),
            (child, depth) -> _shift_formula(child, amount, cutoff + depth), 0)
    elseif term isa _PhaseFSetTerm
        return _phase_f_rebuild(term,
            (child, depth) -> _shift_term(child, amount, cutoff + depth),
            (child, depth) -> _shift_formula(child, amount, cutoff + depth), 0)
    end
    return term
end

function _shift_formula(formula::FormalFormula, amount::Int, cutoff::Int)
    if _is_recipe_formula(formula)
        return _recipe_rebuild(formula, (child, extra) -> _shift_term(child, amount, cutoff + extra),
            (child, extra) -> _shift_formula(child, amount, cutoff + extra), 0)
    end
    if formula isa MembershipFormula
        return MembershipFormula(_shift_term(formula.element, amount, cutoff),
            _shift_term(formula.set, amount, cutoff))
    elseif formula isa SubsetFormula
        return SubsetFormula(_shift_term(formula.subset, amount, cutoff),
            _shift_term(formula.ambient, amount, cutoff))
    elseif formula isa ElementEqualityFormula
        return _make_element_equality(_shift_term(formula.context, amount, cutoff),
            _shift_term(formula.left, amount, cutoff),
            _shift_term(formula.right, amount, cutoff),
            _shift_formula(formula.left_qualification, amount, cutoff),
            _shift_formula(formula.right_qualification, amount, cutoff))
    elseif formula isa RelationFormula
        return _make_relation_formula(_shift_term(formula.relation, amount, cutoff),
            _shift_term(formula.left, amount, cutoff),
            _shift_term(formula.right, amount, cutoff),
            _shift_formula(formula.left_qualification, amount, cutoff),
            _shift_formula(formula.right_qualification, amount, cutoff))
    elseif formula isa AndFormula
        return AndFormula(_shift_formula(formula.left, amount, cutoff),
            _shift_formula(formula.right, amount, cutoff))
    elseif formula isa OrFormula
        return OrFormula(_shift_formula(formula.left, amount, cutoff),
            _shift_formula(formula.right, amount, cutoff))
    elseif formula isa ImpliesFormula
        return ImpliesFormula(_shift_formula(formula.antecedent, amount, cutoff),
            _shift_formula(formula.consequent, amount, cutoff))
    elseif formula isa ForAllInFormula
        return _make_forall_in(_shift_term(formula.domain, amount, cutoff),
            formula.binder_kind,
            _shift_formula(formula.body, amount, cutoff + 1))
    elseif formula isa ExistsInFormula
        return _make_exists_in(_shift_term(formula.domain, amount, cutoff),
            formula.binder_kind,
            _shift_formula(formula.body, amount, cutoff + 1))
    end
    return formula
end

"""Shift free de Bruijn references by `amount`, respecting nested binders."""
shift_bound_variables(node::_FormalIRNode, amount::Integer; cutoff::Integer=0) =
    amount == 0 ? node : node isa FormalTerm ?
        _shift_term(node, Int(amount), Int(cutoff)) :
        _shift_formula(node, Int(amount), Int(cutoff))

function _substitute_bound_term(term::FormalTerm, replacement::FormalTerm,
        index::Int, depth::Int)
    if term isa BoundVariableTerm
        target = index + depth
        if term.index == target
            term.kind === formal_kind(replacement) || throw(ArgumentError(
                "bound-variable substitution has a mismatched formal kind"))
            return shift_bound_variables(replacement, depth)
        elseif term.index > target
            return BoundVariableTerm(term.index - 1, term.kind)
        end
        return term
    elseif term isa MapApplicationTerm
        return _make_map_application(_substitute_bound_term(term.map, replacement, index, depth),
            _substitute_bound_term(term.argument, replacement, index, depth),
            _substitute_bound_formula(term.qualification, replacement, index, depth))
    elseif term isa PairTerm
        return _make_pair(_substitute_bound_term(term.product, replacement, index, depth),
            _substitute_bound_term(term.first, replacement, index, depth),
            _substitute_bound_term(term.second, replacement, index, depth),
            _substitute_bound_formula(term.first_qualification, replacement, index, depth),
            _substitute_bound_formula(term.second_qualification, replacement, index, depth))
    elseif term isa FormalMapSymbol
        return FormalMapSymbol(term.semantic_id,
            _substitute_bound_term(term.source_set, replacement, index, depth),
            _substitute_bound_term(term.actual_domain, replacement, index, depth),
            _substitute_bound_term(term.target_set, replacement, index, depth),
            term.argument_kind, term.result_kind)
    elseif term isa FormalRelationSymbol
        return FormalRelationSymbol(term.semantic_id,
            _substitute_bound_term(term.left_set, replacement, index, depth),
            _substitute_bound_term(term.right_set, replacement, index, depth),
            term.left_kind, term.right_kind)
    elseif term isa ProductSetTerm
        return ProductSetTerm(
            _substitute_bound_term(term.left_set, replacement, index, depth),
            _substitute_bound_term(term.right_set, replacement, index, depth))
    elseif _is_phase_g_expression(term)
        return _phase_g_rebuild(term, child -> _substitute_bound_term(
            child, replacement, index, depth))
    elseif term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
        return _recipe_rebuild(term,
            (child, extra) -> _substitute_bound_term(child, replacement, index, depth + extra),
            (child, extra) -> _substitute_bound_formula(child, replacement, index, depth + extra), 0)
    elseif term isa _PhaseFSetTerm
        return _phase_f_rebuild(term,
            (child, extra) -> _substitute_bound_term(child, replacement, index,
                depth + extra),
            (child, extra) -> _substitute_bound_formula(child, replacement, index,
                depth + extra), 0)
    end
    return term
end

function _substitute_bound_formula(formula::FormalFormula, replacement::FormalTerm,
        index::Int, depth::Int)
    if _is_recipe_formula(formula)
        return _recipe_rebuild(formula, (child, extra) -> _substitute_bound_term(child, replacement, index, extra),
            (child, extra) -> _substitute_bound_formula(child, replacement, index, extra), depth)
    end
    substitute_term(term) = _substitute_bound_term(term, replacement, index, depth)
    if formula isa MembershipFormula
        return MembershipFormula(substitute_term(formula.element), substitute_term(formula.set))
    elseif formula isa SubsetFormula
        return SubsetFormula(substitute_term(formula.subset), substitute_term(formula.ambient))
    elseif formula isa ElementEqualityFormula
        return _make_element_equality(substitute_term(formula.context),
            substitute_term(formula.left), substitute_term(formula.right),
            _substitute_bound_formula(formula.left_qualification, replacement, index, depth),
            _substitute_bound_formula(formula.right_qualification, replacement, index, depth))
    elseif formula isa RelationFormula
        return _make_relation_formula(substitute_term(formula.relation),
            substitute_term(formula.left), substitute_term(formula.right),
            _substitute_bound_formula(formula.left_qualification, replacement, index, depth),
            _substitute_bound_formula(formula.right_qualification, replacement, index, depth))
    elseif formula isa AndFormula
        return AndFormula(_substitute_bound_formula(formula.left, replacement, index, depth),
            _substitute_bound_formula(formula.right, replacement, index, depth))
    elseif formula isa OrFormula
        return OrFormula(_substitute_bound_formula(formula.left, replacement, index, depth),
            _substitute_bound_formula(formula.right, replacement, index, depth))
    elseif formula isa ImpliesFormula
        return ImpliesFormula(
            _substitute_bound_formula(formula.antecedent, replacement, index, depth),
            _substitute_bound_formula(formula.consequent, replacement, index, depth))
    elseif formula isa ForAllInFormula
        return _make_forall_in(_substitute_bound_term(formula.domain, replacement, index, depth),
            formula.binder_kind,
            _substitute_bound_formula(formula.body, replacement, index, depth + 1))
    elseif formula isa ExistsInFormula
        return _make_exists_in(_substitute_bound_term(formula.domain, replacement, index, depth),
            formula.binder_kind,
            _substitute_bound_formula(formula.body, replacement, index, depth + 1))
    end
    return formula
end

"""Substitute for a binder in its body and remove that binder safely."""
function substitute_bound(node::_FormalIRNode, replacement::FormalTerm; index::Integer=0)
    index >= 0 || throw(ArgumentError("the substituted binder index must be nonnegative"))
    return node isa FormalTerm ?
        _substitute_bound_term(node, replacement, Int(index), 0) :
        _substitute_bound_formula(node, replacement, Int(index), 0)
end

"""Instantiate every occurrence of a named formal parameter."""
function substitute_parameter(node::_FormalIRNode, semantic_id::AbstractString,
        replacement::FormalTerm)
    isempty(semantic_id) && throw(ArgumentError("a parameter semantic id cannot be empty"))
    id = String(semantic_id)
    function term_mapper(term::FormalTerm, depth::Int=0)
        if term isa ParameterTerm && term.semantic_id == id
            term.kind === formal_kind(replacement) || throw(ArgumentError(
                "parameter substitution has a mismatched formal kind"))
            return shift_bound_variables(replacement, depth)
        end
        return nothing
    end
    function walk_term(term::FormalTerm, depth::Int)
        replaced = term_mapper(term, depth)
        replaced === nothing || return replaced
        if term isa MapApplicationTerm
            return _make_map_application(walk_term(term.map, depth),
                walk_term(term.argument, depth), walk_formula(term.qualification, depth))
        elseif term isa PairTerm
            return _make_pair(walk_term(term.product, depth), walk_term(term.first, depth),
                walk_term(term.second, depth),
                walk_formula(term.first_qualification, depth),
                walk_formula(term.second_qualification, depth))
        elseif term isa FormalMapSymbol
            return FormalMapSymbol(term.semantic_id, walk_term(term.source_set, depth),
                walk_term(term.actual_domain, depth), walk_term(term.target_set, depth),
                term.argument_kind, term.result_kind)
        elseif term isa FormalRelationSymbol
            return FormalRelationSymbol(term.semantic_id, walk_term(term.left_set, depth),
                walk_term(term.right_set, depth), term.left_kind, term.right_kind)
        elseif term isa ProductSetTerm
            return ProductSetTerm(walk_term(term.left_set, depth),
                walk_term(term.right_set, depth))
        elseif _is_phase_g_expression(term)
            return _phase_g_rebuild(term, child -> walk_term(child, depth))
        elseif term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
            return _recipe_rebuild(term, walk_term, walk_formula, depth)
        elseif term isa _PhaseFSetTerm
            return _phase_f_rebuild(term, walk_term, walk_formula, depth)
        end
        return term
    end
    function walk_formula(formula::FormalFormula, depth::Int)
        if _is_recipe_formula(formula)
            return _recipe_rebuild(formula, walk_term, walk_formula, depth)
        end
        if formula isa MembershipFormula
            return MembershipFormula(walk_term(formula.element, depth), walk_term(formula.set, depth))
        elseif formula isa SubsetFormula
            return SubsetFormula(walk_term(formula.subset, depth), walk_term(formula.ambient, depth))
        elseif formula isa ElementEqualityFormula
            return _make_element_equality(walk_term(formula.context, depth),
                walk_term(formula.left, depth), walk_term(formula.right, depth),
                walk_formula(formula.left_qualification, depth),
                walk_formula(formula.right_qualification, depth))
        elseif formula isa RelationFormula
            return _make_relation_formula(walk_term(formula.relation, depth),
                walk_term(formula.left, depth), walk_term(formula.right, depth),
                walk_formula(formula.left_qualification, depth),
                walk_formula(formula.right_qualification, depth))
        elseif formula isa AndFormula
            return AndFormula(walk_formula(formula.left, depth), walk_formula(formula.right, depth))
        elseif formula isa OrFormula
            return OrFormula(walk_formula(formula.left, depth), walk_formula(formula.right, depth))
        elseif formula isa ImpliesFormula
            return ImpliesFormula(walk_formula(formula.antecedent, depth),
                walk_formula(formula.consequent, depth))
        elseif formula isa ForAllInFormula
            return _make_forall_in(walk_term(formula.domain, depth), formula.binder_kind,
                walk_formula(formula.body, depth + 1))
        elseif formula isa ExistsInFormula
            return _make_exists_in(walk_term(formula.domain, depth), formula.binder_kind,
                walk_formula(formula.body, depth + 1))
        end
        return formula
    end
    return node isa FormalTerm ? walk_term(node, 0) : walk_formula(node, 0)
end

substitute_parameter(node::_FormalIRNode, parameter::ParameterTerm,
        replacement::FormalTerm) = substitute_parameter(node, parameter.semantic_id, replacement)

"""Substitute an exactly identified formal term, never a display name."""
function substitute_term(node::_FormalIRNode, target::FormalTerm, replacement::FormalTerm)
    formal_kind(target) === formal_kind(replacement) || throw(ArgumentError(
        "term substitution has a mismatched formal kind"))
    function walk_term(term::FormalTerm, depth::Int)
        if term == target
            return shift_bound_variables(replacement, depth)
        elseif term isa MapApplicationTerm
            return _make_map_application(walk_term(term.map, depth),
                walk_term(term.argument, depth), walk_formula(term.qualification, depth))
        elseif term isa PairTerm
            return _make_pair(walk_term(term.product, depth),
                walk_term(term.first, depth), walk_term(term.second, depth),
                walk_formula(term.first_qualification, depth),
                walk_formula(term.second_qualification, depth))
        elseif term isa FormalMapSymbol
            return FormalMapSymbol(term.semantic_id, walk_term(term.source_set, depth),
                walk_term(term.actual_domain, depth), walk_term(term.target_set, depth),
                term.argument_kind, term.result_kind)
        elseif term isa FormalRelationSymbol
            return FormalRelationSymbol(term.semantic_id, walk_term(term.left_set, depth),
                walk_term(term.right_set, depth), term.left_kind, term.right_kind)
        elseif term isa ProductSetTerm
            return ProductSetTerm(walk_term(term.left_set, depth),
                walk_term(term.right_set, depth))
        elseif _is_phase_g_expression(term)
            return _phase_g_rebuild(term, child -> walk_term(child, depth))
        elseif term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
            return _recipe_rebuild(term, walk_term, walk_formula, depth)
        elseif term isa _PhaseFSetTerm
            return _phase_f_rebuild(term, walk_term, walk_formula, depth)
        end
        return term
    end
    function walk_formula(formula::FormalFormula, depth::Int)
        if _is_recipe_formula(formula)
            return _recipe_rebuild(formula, walk_term, walk_formula, depth)
        end
        if formula isa MembershipFormula
            return MembershipFormula(walk_term(formula.element, depth),
                walk_term(formula.set, depth))
        elseif formula isa SubsetFormula
            return SubsetFormula(walk_term(formula.subset, depth),
                walk_term(formula.ambient, depth))
        elseif formula isa ElementEqualityFormula
            return _make_element_equality(walk_term(formula.context, depth),
                walk_term(formula.left, depth), walk_term(formula.right, depth),
                walk_formula(formula.left_qualification, depth),
                walk_formula(formula.right_qualification, depth))
        elseif formula isa RelationFormula
            return _make_relation_formula(walk_term(formula.relation, depth),
                walk_term(formula.left, depth), walk_term(formula.right, depth),
                walk_formula(formula.left_qualification, depth),
                walk_formula(formula.right_qualification, depth))
        elseif formula isa AndFormula
            return AndFormula(walk_formula(formula.left, depth),
                walk_formula(formula.right, depth))
        elseif formula isa OrFormula
            return OrFormula(walk_formula(formula.left, depth),
                walk_formula(formula.right, depth))
        elseif formula isa ImpliesFormula
            return ImpliesFormula(walk_formula(formula.antecedent, depth),
                walk_formula(formula.consequent, depth))
        elseif formula isa ForAllInFormula
            return _make_forall_in(walk_term(formula.domain, depth), formula.binder_kind,
                walk_formula(formula.body, depth + 1))
        elseif formula isa ExistsInFormula
            return _make_exists_in(walk_term(formula.domain, depth), formula.binder_kind,
                walk_formula(formula.body, depth + 1))
        end
        return formula
    end
    return node isa FormalTerm ? walk_term(node, 0) : walk_formula(node, 0)
end

"""Instantiate the outer bounded quantifier with a supplied formal term."""
function instantiate_bound(quantifier::Union{ForAllInFormula,ExistsInFormula},
        value::FormalTerm)
    formal_kind(value) === quantifier.binder_kind || throw(ArgumentError(
        "quantifier instantiation has a mismatched formal kind"))
    return substitute_bound(quantifier.body, value)
end

function _collect_free_term!(result, term::FormalTerm, depth::Int, binders)
    if term isa BoundVariableTerm
        if term.index >= depth
            variable = (:bound, term.index - depth, term.kind)
            any(existing -> isequal(existing, variable), result) || push!(result, variable)
        end
    elseif term isa ParameterTerm
        any(existing -> isequal(existing, term), result) || push!(result, term)
    elseif term isa _SurfaceVariableTerm
        if !any(identity -> identity === term.identity, binders)
            any(existing -> existing == term, result) || push!(result, term)
        end
    elseif term isa MapApplicationTerm
        _collect_free_term!(result, term.map, depth, binders)
        _collect_free_term!(result, term.argument, depth, binders)
        _collect_free_formula!(result, term.qualification, depth, binders)
    elseif term isa PairTerm
        _collect_free_term!(result, term.product, depth, binders)
        _collect_free_term!(result, term.first, depth, binders)
        _collect_free_term!(result, term.second, depth, binders)
        _collect_free_formula!(result, term.first_qualification, depth, binders)
        _collect_free_formula!(result, term.second_qualification, depth, binders)
    elseif term isa FormalMapSymbol
        _collect_free_term!(result, term.source_set, depth, binders)
        _collect_free_term!(result, term.actual_domain, depth, binders)
        _collect_free_term!(result, term.target_set, depth, binders)
    elseif term isa FormalRelationSymbol
        _collect_free_term!(result, term.left_set, depth, binders)
        _collect_free_term!(result, term.right_set, depth, binders)
    elseif term isa ProductSetTerm
        _collect_free_term!(result, term.left_set, depth, binders)
        _collect_free_term!(result, term.right_set, depth, binders)
    elseif _is_phase_g_expression(term)
        foreach(child -> _collect_free_term!(result, child, depth, binders),
            _phase_g_children(term))
    elseif term isa Union{_ScopedRecipeSet,_ScopedMapApplication}
        _recipe_collect_free!(result, term, depth, binders)
    elseif term isa _PhaseFSetTerm
        _phase_f_collect_free!(result, term, depth, binders)
    end
    return result
end

function _collect_free_formula!(result, formula::FormalFormula, depth::Int, binders)
    if formula isa _ScopedMembershipFormula
        return _recipe_collect_free!(result, formula, depth, binders)
    end
    add(term) = _collect_free_term!(result, term, depth, binders)
    if formula isa MembershipFormula
        add(formula.element); add(formula.set)
    elseif formula isa SubsetFormula
        add(formula.subset); add(formula.ambient)
    elseif formula isa ElementEqualityFormula
        add(formula.context); add(formula.left); add(formula.right)
        _collect_free_formula!(result, formula.left_qualification, depth, binders)
        _collect_free_formula!(result, formula.right_qualification, depth, binders)
    elseif formula isa RelationFormula
        add(formula.relation); add(formula.left); add(formula.right)
        _collect_free_formula!(result, formula.left_qualification, depth, binders)
        _collect_free_formula!(result, formula.right_qualification, depth, binders)
    elseif formula isa AndFormula || formula isa OrFormula
        _collect_free_formula!(result, formula.left, depth, binders)
        _collect_free_formula!(result, formula.right, depth, binders)
    elseif formula isa ImpliesFormula
        _collect_free_formula!(result, formula.antecedent, depth, binders)
        _collect_free_formula!(result, formula.consequent, depth, binders)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        add(formula.domain)
        _collect_free_formula!(result, formula.body, depth + 1, binders)
    elseif formula isa _SurfaceForAllInFormula || formula isa _SurfaceExistsInFormula
        add(formula.domain); add(formula.variable.binder_domain)
        _collect_free_formula!(result, formula.body, depth + 1,
            (formula.variable.identity, binders...))
    end
    return result
end

"""Return free de Bruijn references and formal parameters in deterministic traversal order."""
function free_variables(node::_FormalIRNode)
    result = Any[]
    if node isa FormalTerm
        _collect_free_term!(result, node, 0, ())
    else
        _collect_free_formula!(result, node, 0, ())
    end
    return Tuple(result)
end

"""Whether a formula has no free object variables or undeclared parameters.

The optional `parameters` collection lists `ParameterTerm`s explicitly bound by
an enclosing theorem/schema declaration.
"""
function is_closed(formula::FormalFormula; parameters=())
    all(parameter -> parameter isa ParameterTerm, parameters) || throw(ArgumentError(
        "explicit parameters must be ParameterTerm declarations"))
    declared = Tuple(parameters)
    for variable in free_variables(formula)
        variable isa ParameterTerm || return false
        any(parameter -> isequal(parameter, variable), declared) || return false
    end
    return true
end
