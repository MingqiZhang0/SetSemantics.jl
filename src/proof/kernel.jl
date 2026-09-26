struct _KernelReject <: Exception end

const _KERNEL_MAX_PROOF_DEPTH = 512
const _KERNEL_MAX_FORMULA_DEPTH = 256
const _KERNEL_MAX_WORK = 1_000_000

mutable struct _KernelWorkBudget
    remaining::Int
end

_kernel_tick!(budget::_KernelWorkBudget) =
    (budget.remaining > 0 ? (budget.remaining -= 1) : throw(_KernelReject()))

_kernel_kind(term::BoundVariableTerm) = getfield(term, :kind)
_kernel_kind(term::ParameterTerm) = getfield(term, :kind)
_kernel_kind(term::DeclaredConstantTerm) = getfield(term, :kind)
_kernel_kind(term::RuntimeConstantTerm) = getfield(term, :kind)
_kernel_kind(term::MapApplicationTerm) = getfield(term, :kind)
_kernel_kind(term::PairTerm) = getfield(term, :kind)
_kernel_kind(term::FormalMapSymbol) = getfield(term, :kind)
_kernel_kind(term::FormalRelationSymbol) = getfield(term, :kind)
_kernel_kind(term::ProductSetTerm) = getfield(term, :kind)
_kernel_kind(term::_PhaseFSetTerm) = getfield(term, :kind)

function _kernel_same_string(left::String, right::String, budget=nothing)
    ncodeunits(left) === ncodeunits(right) || return false
    for index in 1:ncodeunits(left)
        budget === nothing || _kernel_tick!(budget)
        codeunit(left, index) === codeunit(right, index) || return false
    end
    return true
end

function _kernel_same_term(left::FormalTerm, right::FormalTerm, depth::Int=0,
        budget=nothing)
    budget === nothing || _kernel_tick!(budget)
    depth <= 1024 || return false
    typeof(left) === typeof(right) || return false
    if left isa BoundVariableTerm
        return getfield(left, :index) === getfield(right, :index) &&
            _kernel_kind(left) === _kernel_kind(right)
    elseif left isa ParameterTerm || left isa DeclaredConstantTerm
        return _kernel_same_string(getfield(left, :semantic_id),
            getfield(right, :semantic_id), budget) && _kernel_kind(left) === _kernel_kind(right)
    elseif left isa RuntimeConstantTerm
        return getfield(left, :identity) === getfield(right, :identity)
    elseif left isa MapApplicationTerm
        return _kernel_same_term(getfield(left, :map), getfield(right, :map), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :argument), getfield(right, :argument), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :qualification),
                getfield(right, :qualification), depth + 1, budget) &&
            _kernel_kind(left) === _kernel_kind(right)
    elseif left isa PairTerm
        return _kernel_same_term(getfield(left, :product), getfield(right, :product), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :first), getfield(right, :first), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :second), getfield(right, :second), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :first_qualification),
                getfield(right, :first_qualification), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :second_qualification),
                getfield(right, :second_qualification), depth + 1, budget) &&
            _kernel_kind(left) === _kernel_kind(right)
    elseif left isa FormalMapSymbol
        return _kernel_same_string(getfield(left, :semantic_id), getfield(right, :semantic_id), budget) &&
            _kernel_same_term(getfield(left, :source_set), getfield(right, :source_set), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :actual_domain), getfield(right, :actual_domain), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :target_set), getfield(right, :target_set), depth + 1, budget) &&
            getfield(left, :argument_kind) === getfield(right, :argument_kind) &&
            getfield(left, :result_kind) === getfield(right, :result_kind)
    elseif left isa FormalRelationSymbol
        return _kernel_same_string(getfield(left, :semantic_id), getfield(right, :semantic_id), budget) &&
            _kernel_same_term(getfield(left, :left_set), getfield(right, :left_set), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :right_set), getfield(right, :right_set), depth + 1, budget) &&
            getfield(left, :left_kind) === getfield(right, :left_kind) &&
            getfield(left, :right_kind) === getfield(right, :right_kind)
    elseif left isa ProductSetTerm
        return _kernel_same_term(getfield(left, :left_set), getfield(right, :left_set), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :right_set), getfield(right, :right_set), depth + 1, budget)
    elseif left isa _PhaseFSetTerm
        return _phase_f_kernel_same(left, right, depth, budget)
    end
    return false
end

function _kernel_same_formula(left::FormalFormula, right::FormalFormula, depth::Int=0,
        budget=nothing)
    budget === nothing || _kernel_tick!(budget)
    depth <= 1024 || return false
    typeof(left) === typeof(right) || return false
    if left isa BottomFormula
        return true
    elseif left isa MembershipFormula
        return _kernel_same_term(getfield(left, :element), getfield(right, :element), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :set), getfield(right, :set), depth + 1, budget)
    elseif left isa SubsetFormula
        return _kernel_same_term(getfield(left, :subset), getfield(right, :subset), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :ambient), getfield(right, :ambient), depth + 1, budget)
    elseif left isa ElementEqualityFormula
        return _kernel_same_term(getfield(left, :context), getfield(right, :context), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :left), getfield(right, :left), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :right), getfield(right, :right), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :left_qualification),
                getfield(right, :left_qualification), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :right_qualification),
                getfield(right, :right_qualification), depth + 1, budget)
    elseif left isa RelationFormula
        return _kernel_same_term(getfield(left, :relation), getfield(right, :relation), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :left), getfield(right, :left), depth + 1, budget) &&
            _kernel_same_term(getfield(left, :right), getfield(right, :right), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :left_qualification),
                getfield(right, :left_qualification), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :right_qualification),
                getfield(right, :right_qualification), depth + 1, budget)
    elseif left isa AndFormula || left isa OrFormula
        return _kernel_same_formula(getfield(left, :left), getfield(right, :left), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :right), getfield(right, :right), depth + 1, budget)
    elseif left isa ImpliesFormula
        return _kernel_same_formula(getfield(left, :antecedent),
                getfield(right, :antecedent), depth + 1, budget) &&
            _kernel_same_formula(getfield(left, :consequent),
                getfield(right, :consequent), depth + 1, budget)
    elseif left isa ForAllInFormula || left isa ExistsInFormula
        return _kernel_same_term(getfield(left, :domain), getfield(right, :domain), depth + 1, budget) &&
            getfield(left, :binder_kind) === getfield(right, :binder_kind) &&
            _kernel_same_formula(getfield(left, :body), getfield(right, :body), depth + 1, budget)
    end
    return false
end

function _kernel_validate_term!(term::FormalTerm, facts, kinds, depth::Int,
        budget::_KernelWorkBudget)
    _kernel_tick!(budget)
    depth <= _KERNEL_MAX_FORMULA_DEPTH || throw(_KernelReject())
    if term isa BoundVariableTerm
        index = getfield(term, :index)
        index < length(kinds) || throw(_KernelReject())
        _kernel_kind(term) !== FormulaKind || throw(_KernelReject())
        kinds[index + 1] === _kernel_kind(term) || throw(_KernelReject())
    elseif term isa ParameterTerm || term isa DeclaredConstantTerm ||
            term isa RuntimeConstantTerm
        # Runtime constants are opaque: their wrapped Julia value is never inspected.
        _kernel_kind(term) !== FormulaKind || throw(_KernelReject())
        nothing
    elseif term isa MapApplicationTerm
        map = getfield(term, :map)
        argument = getfield(term, :argument)
        qualification = getfield(term, :qualification)
        _kernel_kind(argument) === getfield(map, :argument_kind) || throw(_KernelReject())
        _kernel_kind(term) === getfield(map, :result_kind) || throw(_KernelReject())
        qualification isa MembershipFormula || throw(_KernelReject())
        _kernel_same_term(getfield(qualification, :element), argument, 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(qualification, :set), getfield(map, :actual_domain), 0, budget) ||
            throw(_KernelReject())
        _kernel_has_formation_fact(facts, qualification, budget) || throw(_KernelReject())
        _kernel_validate_term!(map, facts, kinds, depth + 1, budget)
        _kernel_validate_term!(argument, facts, kinds, depth + 1, budget)
        _kernel_validate_formula!(qualification, facts, kinds, depth + 1, budget)
    elseif term isa PairTerm
        product = getfield(term, :product)
        first = getfield(term, :first)
        second = getfield(term, :second)
        first_fact = getfield(term, :first_qualification)
        second_fact = getfield(term, :second_qualification)
        _kernel_same_term(getfield(first_fact, :element), first, 0, budget) || throw(_KernelReject())
        _kernel_same_term(getfield(second_fact, :element), second, 0, budget) || throw(_KernelReject())
        _kernel_same_term(getfield(first_fact, :set), getfield(product, :left_set), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(second_fact, :set), getfield(product, :right_set), 0, budget) ||
            throw(_KernelReject())
        _kernel_has_formation_fact(facts, first_fact, budget) || throw(_KernelReject())
        _kernel_has_formation_fact(facts, second_fact, budget) || throw(_KernelReject())
        _kernel_kind(product) === SetKind || throw(_KernelReject())
        _kernel_kind(term) === ObjectKind || throw(_KernelReject())
        _kernel_validate_term!(product, facts, kinds, depth + 1, budget)
        _kernel_validate_term!(first, facts, kinds, depth + 1, budget)
        _kernel_validate_term!(second, facts, kinds, depth + 1, budget)
        _kernel_validate_formula!(first_fact, facts, kinds, depth + 1, budget)
        _kernel_validate_formula!(second_fact, facts, kinds, depth + 1, budget)
    elseif term isa FormalMapSymbol
        _kernel_kind(term) === MapKind || throw(_KernelReject())
        getfield(term, :argument_kind) !== FormulaKind || throw(_KernelReject())
        getfield(term, :result_kind) !== FormulaKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :source_set)) === SetKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :actual_domain)) === SetKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :target_set)) === SetKind || throw(_KernelReject())
        _kernel_validate_term!(getfield(term, :source_set), facts, kinds, depth + 1, budget)
        _kernel_validate_term!(getfield(term, :actual_domain), facts, kinds, depth + 1, budget)
        _kernel_validate_term!(getfield(term, :target_set), facts, kinds, depth + 1, budget)
    elseif term isa FormalRelationSymbol
        _kernel_kind(term) === RelationKind || throw(_KernelReject())
        getfield(term, :left_kind) !== FormulaKind || throw(_KernelReject())
        getfield(term, :right_kind) !== FormulaKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :left_set)) === SetKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :right_set)) === SetKind || throw(_KernelReject())
        _kernel_validate_term!(getfield(term, :left_set), facts, kinds, depth + 1, budget)
        _kernel_validate_term!(getfield(term, :right_set), facts, kinds, depth + 1, budget)
    elseif term isa ProductSetTerm
        _kernel_kind(term) === SetKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :left_set)) === SetKind || throw(_KernelReject())
        _kernel_kind(getfield(term, :right_set)) === SetKind || throw(_KernelReject())
        _kernel_validate_term!(getfield(term, :left_set), facts, kinds, depth + 1, budget)
        _kernel_validate_term!(getfield(term, :right_set), facts, kinds, depth + 1, budget)
    elseif term isa _PhaseFSetTerm
        _phase_f_kernel_validate!(term, facts, kinds, depth, budget)
    else
        # Excludes surface variables and user-defined FormalTerm extensions.
        throw(_KernelReject())
    end
    return nothing
end

function _kernel_charge_ir!(term::FormalTerm, budget::_KernelWorkBudget)
    _kernel_tick!(budget)
    if term isa MapApplicationTerm
        _kernel_charge_ir!(getfield(term, :map), budget)
        _kernel_charge_ir!(getfield(term, :argument), budget)
        _kernel_charge_ir!(getfield(term, :qualification), budget)
    elseif term isa PairTerm
        _kernel_charge_ir!(getfield(term, :product), budget)
        _kernel_charge_ir!(getfield(term, :first), budget)
        _kernel_charge_ir!(getfield(term, :second), budget)
        _kernel_charge_ir!(getfield(term, :first_qualification), budget)
        _kernel_charge_ir!(getfield(term, :second_qualification), budget)
    elseif term isa FormalMapSymbol
        _kernel_charge_ir!(getfield(term, :source_set), budget)
        _kernel_charge_ir!(getfield(term, :actual_domain), budget)
        _kernel_charge_ir!(getfield(term, :target_set), budget)
    elseif term isa FormalRelationSymbol
        _kernel_charge_ir!(getfield(term, :left_set), budget)
        _kernel_charge_ir!(getfield(term, :right_set), budget)
    elseif term isa ProductSetTerm
        _kernel_charge_ir!(getfield(term, :left_set), budget)
        _kernel_charge_ir!(getfield(term, :right_set), budget)
    elseif term isa _PhaseFSetTerm
        foreach(child -> _kernel_charge_ir!(child, budget), _phase_f_children(term))
    end
    return nothing
end

function _kernel_charge_ir!(formula::FormalFormula, budget::_KernelWorkBudget)
    _kernel_tick!(budget)
    if formula isa MembershipFormula
        _kernel_charge_ir!(getfield(formula, :element), budget)
        _kernel_charge_ir!(getfield(formula, :set), budget)
    elseif formula isa SubsetFormula
        _kernel_charge_ir!(getfield(formula, :subset), budget)
        _kernel_charge_ir!(getfield(formula, :ambient), budget)
    elseif formula isa ElementEqualityFormula
        _kernel_charge_ir!(getfield(formula, :context), budget)
        _kernel_charge_ir!(getfield(formula, :left), budget)
        _kernel_charge_ir!(getfield(formula, :right), budget)
        _kernel_charge_ir!(getfield(formula, :left_qualification), budget)
        _kernel_charge_ir!(getfield(formula, :right_qualification), budget)
    elseif formula isa RelationFormula
        _kernel_charge_ir!(getfield(formula, :relation), budget)
        _kernel_charge_ir!(getfield(formula, :left), budget)
        _kernel_charge_ir!(getfield(formula, :right), budget)
        _kernel_charge_ir!(getfield(formula, :left_qualification), budget)
        _kernel_charge_ir!(getfield(formula, :right_qualification), budget)
    elseif formula isa AndFormula || formula isa OrFormula
        _kernel_charge_ir!(getfield(formula, :left), budget)
        _kernel_charge_ir!(getfield(formula, :right), budget)
    elseif formula isa ImpliesFormula
        _kernel_charge_ir!(getfield(formula, :antecedent), budget)
        _kernel_charge_ir!(getfield(formula, :consequent), budget)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        _kernel_charge_ir!(getfield(formula, :domain), budget)
        _kernel_charge_ir!(getfield(formula, :body), budget)
    end
    return nothing
end

function _kernel_validate_formula!(formula::FormalFormula, facts, kinds, depth::Int,
        budget::_KernelWorkBudget)
    _kernel_tick!(budget)
    depth <= _KERNEL_MAX_FORMULA_DEPTH || throw(_KernelReject())
    term(value) = _kernel_validate_term!(value, facts, kinds, depth + 1, budget)
    if formula isa BottomFormula
        nothing
    elseif formula isa MembershipFormula
        _kernel_kind(getfield(formula, :element)) !== FormulaKind || throw(_KernelReject())
        _kernel_kind(getfield(formula, :set)) === SetKind || throw(_KernelReject())
        term(getfield(formula, :element)); term(getfield(formula, :set))
    elseif formula isa SubsetFormula
        _kernel_kind(getfield(formula, :subset)) === SetKind || throw(_KernelReject())
        _kernel_kind(getfield(formula, :ambient)) === SetKind || throw(_KernelReject())
        term(getfield(formula, :subset)); term(getfield(formula, :ambient))
    elseif formula isa ElementEqualityFormula
        left_fact = getfield(formula, :left_qualification)
        right_fact = getfield(formula, :right_qualification)
        left_fact isa MembershipFormula || throw(_KernelReject())
        right_fact isa MembershipFormula || throw(_KernelReject())
        _kernel_same_term(getfield(left_fact, :element), getfield(formula, :left), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(right_fact, :element), getfield(formula, :right), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(left_fact, :set), getfield(formula, :context), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(right_fact, :set), getfield(formula, :context), 0, budget) ||
            throw(_KernelReject())
        _kernel_kind(getfield(formula, :left)) ===
            _kernel_kind(getfield(formula, :right)) || throw(_KernelReject())
        _kernel_kind(getfield(formula, :context)) === SetKind || throw(_KernelReject())
        _kernel_has_formation_fact(facts, left_fact, budget) || throw(_KernelReject())
        _kernel_has_formation_fact(facts, right_fact, budget) || throw(_KernelReject())
        term(getfield(formula, :context)); term(getfield(formula, :left));
        term(getfield(formula, :right))
        _kernel_validate_formula!(left_fact, facts, kinds, depth + 1, budget)
        _kernel_validate_formula!(right_fact, facts, kinds, depth + 1, budget)
    elseif formula isa RelationFormula
        relation = getfield(formula, :relation)
        left_fact = getfield(formula, :left_qualification)
        right_fact = getfield(formula, :right_qualification)
        left_fact isa MembershipFormula || throw(_KernelReject())
        right_fact isa MembershipFormula || throw(_KernelReject())
        _kernel_kind(getfield(formula, :left)) === getfield(relation, :left_kind) ||
            throw(_KernelReject())
        _kernel_kind(getfield(formula, :right)) === getfield(relation, :right_kind) ||
            throw(_KernelReject())
        _kernel_kind(relation) === RelationKind || throw(_KernelReject())
        _kernel_same_term(getfield(left_fact, :element), getfield(formula, :left), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(right_fact, :element), getfield(formula, :right), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(left_fact, :set), getfield(relation, :left_set), 0, budget) ||
            throw(_KernelReject())
        _kernel_same_term(getfield(right_fact, :set), getfield(relation, :right_set), 0, budget) ||
            throw(_KernelReject())
        _kernel_has_formation_fact(facts, left_fact, budget) || throw(_KernelReject())
        _kernel_has_formation_fact(facts, right_fact, budget) || throw(_KernelReject())
        term(getfield(formula, :relation)); term(getfield(formula, :left));
        term(getfield(formula, :right))
        _kernel_validate_formula!(left_fact, facts, kinds, depth + 1, budget)
        _kernel_validate_formula!(right_fact, facts, kinds, depth + 1, budget)
    elseif formula isa AndFormula || formula isa OrFormula
        _kernel_validate_formula!(getfield(formula, :left), facts, kinds, depth + 1, budget)
        _kernel_validate_formula!(getfield(formula, :right), facts, kinds, depth + 1, budget)
    elseif formula isa ImpliesFormula
        _kernel_validate_formula!(getfield(formula, :antecedent), facts, kinds,
            depth + 1, budget)
        _kernel_validate_formula!(getfield(formula, :consequent), facts, kinds,
            depth + 1, budget)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        domain = getfield(formula, :domain)
        binder_kind = getfield(formula, :binder_kind)
        term(domain)
        _kernel_kind(domain) === SetKind || throw(_KernelReject())
        binder_kind !== FormulaKind || throw(_KernelReject())
        shifted_facts = MembershipFormula[]
        for fact in facts
            _kernel_charge_ir!(fact, budget)
            push!(shifted_facts, _shift_formula(fact, 1, 0))
        end
        local_fact = MembershipFormula(BoundVariableTerm(0, binder_kind),
            _shift_term(domain, 1, 0))
        _kernel_validate_formula!(getfield(formula, :body),
            (shifted_facts..., local_fact), (binder_kind, kinds...), depth + 1, budget)
    else
        throw(_KernelReject())
    end
    return nothing
end

function _kernel_has_fact(facts, expected::MembershipFormula, budget::_KernelWorkBudget)
    for fact in facts
        _kernel_tick!(budget)
        _kernel_same_formula(fact, expected, 0, budget) && return true
    end
    return false
end

function _kernel_has_formation_fact(facts, expected::MembershipFormula,
        budget::_KernelWorkBudget)
    _kernel_has_fact(facts, expected, budget) && return true
    element = getfield(expected, :element)
    set = getfield(expected, :set)
    if element isa MapApplicationTerm
        _kernel_tick!(budget)
        return _kernel_same_term(set, getfield(getfield(element, :map), :target_set),
            0, budget)
    elseif element isa PairTerm
        _kernel_tick!(budget)
        return _kernel_same_term(set, getfield(element, :product), 0, budget)
    end
    return false
end

function _kernel_facts(context::ProofContext, budget::_KernelWorkBudget)
    facts = MembershipFormula[]
    for formula in context.formulas
        _kernel_tick!(budget)
        formula isa MembershipFormula && push!(facts, formula)
    end
    return Tuple(facts)
end

function _kernel_validate_in_context!(formula::FormalFormula, context::ProofContext,
        budget::_KernelWorkBudget)
    facts = _kernel_facts(context, budget)
    _kernel_validate_formula!(formula, facts, (), 0, budget)
    return nothing
end

function _kernel_extend(context::ProofContext, assumptions::FormalFormula...;
        budget::_KernelWorkBudget)
    formulas = context.formulas
    for assumption in assumptions
        assumption isa FormalFormula || throw(_KernelReject())
        current = ProofContext(formulas)
        _kernel_validate_in_context!(assumption, current, budget)
        for _ in formulas
            _kernel_tick!(budget)
        end
        formulas = (formulas..., assumption)
        length(formulas) <= 100_000 || throw(_KernelReject())
    end
    return ProofContext(formulas)
end

function _kernel_contains_parameter(term::FormalTerm, parameter::ParameterTerm,
        budget::_KernelWorkBudget)
    _kernel_tick!(budget)
    if term isa ParameterTerm
        return _kernel_same_term(term, parameter, 0, budget)
    elseif term isa MapApplicationTerm
        return _kernel_contains_parameter(getfield(term, :map), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :argument), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :qualification), parameter, budget)
    elseif term isa PairTerm
        return _kernel_contains_parameter(getfield(term, :product), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :first), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :second), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :first_qualification), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :second_qualification), parameter, budget)
    elseif term isa FormalMapSymbol
        return _kernel_contains_parameter(getfield(term, :source_set), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :actual_domain), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :target_set), parameter, budget)
    elseif term isa FormalRelationSymbol
        return _kernel_contains_parameter(getfield(term, :left_set), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :right_set), parameter, budget)
    elseif term isa ProductSetTerm
        return _kernel_contains_parameter(getfield(term, :left_set), parameter, budget) ||
            _kernel_contains_parameter(getfield(term, :right_set), parameter, budget)
    elseif term isa _PhaseFSetTerm
        return any(child -> _kernel_contains_parameter(child, parameter, budget),
            _phase_f_children(term))
    end
    return false
end

function _kernel_contains_parameter(formula::FormalFormula, parameter::ParameterTerm,
        budget::_KernelWorkBudget)
    _kernel_tick!(budget)
    if formula isa MembershipFormula
        return _kernel_contains_parameter(getfield(formula, :element), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :set), parameter, budget)
    elseif formula isa SubsetFormula
        return _kernel_contains_parameter(getfield(formula, :subset), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :ambient), parameter, budget)
    elseif formula isa ElementEqualityFormula
        return _kernel_contains_parameter(getfield(formula, :context), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :left), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :right), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :left_qualification), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :right_qualification), parameter, budget)
    elseif formula isa RelationFormula
        return _kernel_contains_parameter(getfield(formula, :relation), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :left), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :right), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :left_qualification), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :right_qualification), parameter, budget)
    elseif formula isa AndFormula || formula isa OrFormula
        return _kernel_contains_parameter(getfield(formula, :left), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :right), parameter, budget)
    elseif formula isa ImpliesFormula
        return _kernel_contains_parameter(getfield(formula, :antecedent), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :consequent), parameter, budget)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        return _kernel_contains_parameter(getfield(formula, :domain), parameter, budget) ||
            _kernel_contains_parameter(getfield(formula, :body), parameter, budget)
    end
    return false
end

function _kernel_fresh(parameter::ParameterTerm, context::ProofContext,
        formula::FormalFormula, budget::_KernelWorkBudget)
    for hypothesis in context.formulas
        _kernel_tick!(budget)
        _kernel_contains_parameter(hypothesis, parameter, budget) && return false
    end
    return !_kernel_contains_parameter(formula, parameter, budget)
end

function _kernel_derive(certificate::ProofCertificate, reference::Int,
        context::ProofContext, budget::_KernelWorkBudget, depth::Int)
    _kernel_tick!(budget)
    depth <= _KERNEL_MAX_PROOF_DEPTH || throw(_KernelReject())
    node = certificate.nodes[reference]
    if node isa HypothesisNode
        index = getfield(node, :index)
        1 <= index <= length(context.formulas) || throw(_KernelReject())
        return context.formulas[index]
    elseif node isa AndIntroNode
        left = _kernel_derive(certificate, getfield(node, :left), context, budget, depth + 1)
        right = _kernel_derive(certificate, getfield(node, :right), context, budget, depth + 1)
        return AndFormula(left, right)
    elseif node isa AndElimLeftNode || node isa AndElimRightNode
        premise = _kernel_derive(certificate, getfield(node, :child), context, budget, depth + 1)
        premise isa AndFormula || throw(_KernelReject())
        return node isa AndElimLeftNode ? getfield(premise, :left) : getfield(premise, :right)
    elseif node isa OrIntroLeftNode
        child = _kernel_derive(certificate, getfield(node, :child), context, budget, depth + 1)
        other = getfield(node, :right)
        _kernel_validate_in_context!(other, context, budget)
        return OrFormula(child, other)
    elseif node isa OrIntroRightNode
        other = getfield(node, :left)
        _kernel_validate_in_context!(other, context, budget)
        child = _kernel_derive(certificate, getfield(node, :child), context, budget, depth + 1)
        return OrFormula(other, child)
    elseif node isa OrElimNode
        disjunction = _kernel_derive(certificate, getfield(node, :disjunction),
            context, budget, depth + 1)
        disjunction isa OrFormula || throw(_KernelReject())
        left_context = _kernel_extend(context, getfield(disjunction, :left); budget)
        right_context = _kernel_extend(context, getfield(disjunction, :right); budget)
        left_result = _kernel_derive(certificate, getfield(node, :left_case),
            left_context, budget, depth + 1)
        right_result = _kernel_derive(certificate, getfield(node, :right_case),
            right_context, budget, depth + 1)
        _kernel_same_formula(left_result, right_result, 0, budget) || throw(_KernelReject())
        return left_result
    elseif node isa ImplicationIntroNode
        antecedent = getfield(node, :antecedent)
        _kernel_validate_in_context!(antecedent, context, budget)
        local_context = _kernel_extend(context, antecedent; budget)
        consequent = _kernel_derive(certificate, getfield(node, :child),
            local_context, budget, depth + 1)
        return ImpliesFormula(antecedent, consequent)
    elseif node isa ImplicationElimNode
        implication = _kernel_derive(certificate, getfield(node, :implication),
            context, budget, depth + 1)
        argument = _kernel_derive(certificate, getfield(node, :argument),
            context, budget, depth + 1)
        implication isa ImpliesFormula || throw(_KernelReject())
        _kernel_same_formula(getfield(implication, :antecedent), argument, 0, budget) ||
            throw(_KernelReject())
        return getfield(implication, :consequent)
    elseif node isa FalseElimNode
        premise = _kernel_derive(certificate, getfield(node, :child), context, budget, depth + 1)
        premise isa BottomFormula || throw(_KernelReject())
        target = getfield(node, :target)
        _kernel_validate_in_context!(target, context, budget)
        return target
    elseif node isa ForAllIntroNode
        target = getfield(node, :target)
        eigenvariable = getfield(node, :eigenvariable)
        target isa ForAllInFormula || throw(_KernelReject())
        getfield(target, :binder_kind) === _kernel_kind(eigenvariable) || throw(_KernelReject())
        _kernel_validate_in_context!(target, context, budget)
        _kernel_fresh(eigenvariable, context, target, budget) || throw(_KernelReject())
        membership = MembershipFormula(eigenvariable, getfield(target, :domain))
        local_context = _kernel_extend(context, membership; budget)
        body = substitute_bound(getfield(target, :body), eigenvariable)
        _kernel_validate_in_context!(body, local_context, budget)
        child = _kernel_derive(certificate, getfield(node, :child),
            local_context, budget, depth + 1)
        _kernel_same_formula(body, child, 0, budget) || throw(_KernelReject())
        return target
    elseif node isa ForAllElimNode
        quantifier = _kernel_derive(certificate, getfield(node, :child), context,
            budget, depth + 1)
        quantifier isa ForAllInFormula || throw(_KernelReject())
        argument = getfield(node, :argument)
        _kernel_kind(argument) === getfield(quantifier, :binder_kind) || throw(_KernelReject())
        _kernel_validate_term!(argument, _kernel_facts(context, budget), (), 0, budget)
        required = MembershipFormula(argument, getfield(quantifier, :domain))
        _kernel_has_fact(_kernel_facts(context, budget), required, budget) ||
            throw(_KernelReject())
        result = substitute_bound(getfield(quantifier, :body), argument)
        _kernel_validate_in_context!(result, context, budget)
        return result
    elseif node isa ExistsIntroNode
        target = getfield(node, :target)
        witness = getfield(node, :witness)
        target isa ExistsInFormula || throw(_KernelReject())
        _kernel_kind(witness) === getfield(target, :binder_kind) || throw(_KernelReject())
        _kernel_validate_in_context!(target, context, budget)
        _kernel_validate_term!(witness, _kernel_facts(context, budget), (), 0, budget)
        required = MembershipFormula(witness, getfield(target, :domain))
        _kernel_has_fact(_kernel_facts(context, budget), required, budget) ||
            throw(_KernelReject())
        body = substitute_bound(getfield(target, :body), witness)
        _kernel_validate_in_context!(body, context, budget)
        child = _kernel_derive(certificate, getfield(node, :child),
            context, budget, depth + 1)
        _kernel_same_formula(body, child, 0, budget) || throw(_KernelReject())
        return target
    elseif node isa ExistsElimNode
        existential = _kernel_derive(certificate, getfield(node, :existential),
            context, budget, depth + 1)
        existential isa ExistsInFormula || throw(_KernelReject())
        eigenvariable = getfield(node, :eigenvariable)
        _kernel_kind(eigenvariable) === getfield(existential, :binder_kind) ||
            throw(_KernelReject())
        _kernel_fresh(eigenvariable, context, existential, budget) || throw(_KernelReject())
        membership = MembershipFormula(eigenvariable, getfield(existential, :domain))
        body = substitute_bound(getfield(existential, :body), eigenvariable)
        local_context = _kernel_extend(context, membership, body; budget)
        conclusion = _kernel_derive(certificate, getfield(node, :branch),
            local_context, budget, depth + 1)
        _kernel_contains_parameter(conclusion, eigenvariable, budget) &&
            throw(_KernelReject())
        return conclusion
    end
    throw(_KernelReject())
end

"""Replay a closed-world natural-deduction certificate without evaluating user code."""
function check_certificate(certificate; context=ProofContext(), goal=nothing)
    try
        certificate isa ProofCertificate || throw(_KernelReject())
        context isa ProofContext || throw(_KernelReject())
        budget = _KernelWorkBudget(_KERNEL_MAX_WORK)
        facts = _kernel_facts(context, budget)
        for formula in context.formulas
            formula isa FormalFormula || throw(_KernelReject())
            _kernel_validate_formula!(formula, facts, (), 0, budget)
        end
        conclusion = _kernel_derive(certificate, getfield(certificate, :root),
            context, budget, 0)
        if goal !== nothing
            goal isa FormalFormula || throw(_KernelReject())
            _kernel_validate_in_context!(goal, context, budget)
            _kernel_same_formula(conclusion, goal, 0, budget) || throw(_KernelReject())
        end
        return _kernel_result(conclusion)
    catch
        return _kernel_rejection("certificate rejected by the trusted proof kernel")
    end
end
