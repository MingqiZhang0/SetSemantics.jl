@testset "Phase E hardening: binding and observation boundaries" begin
    world = _BRIDGE
    theory = world.theory
    empty_i = RuntimeInterpretation(theory)

    declarations = ((world.a_decl, ObjectBinding), (world.copy_decl, ObjectBinding),
        (world.X_decl, SetBinding), (world.f_decl, MapBinding),
        (world.R_decl, RelationBinding))
    categories = (ObjectBinding, SetBinding, MapBinding, RelationBinding)
    for (declaration, expected_category) in declarations, category in categories
        if category === expected_category
            extended, binding = assume_binding(empty_i, category, declaration,
                :opaque_runtime_value)
            @test binding_category(binding) === category
            @test formal_ref(binding) == declaration_ref(declaration)
            @test length(bindings(extended)) == 1
            @test isempty(bindings(empty_i))
        else
            @test_throws RuntimeBindingKindError assume_binding(empty_i,
                category, declaration, :opaque_runtime_value)
        end
    end

    object_i, object_binding = assume_object_binding(empty_i, world.a_decl, 1)
    @test runtime_binding(object_i, world.a_decl) === object_binding
    @test runtime_binding(object_i, declaration_ref(world.a_decl)) === object_binding
    @test runtime_value(object_i, world.a_decl) == 1
    @test runtime_value(object_i, declaration_ref(world.a_decl)) == 1
    @test_throws MissingRuntimeBindingError runtime_binding(empty_i, world.a_decl)
    @test_throws MissingRuntimeBindingError runtime_value(empty_i,
        declaration_ref(world.a_decl))
    @test_throws RuntimeBindingConflictError assume_object_binding(object_i,
        world.a_decl, 2)
    @test length(bindings(object_i)) == 1
    @test runtime_value(object_i, world.a_decl) == 1

    set_i, x_binding = assume_set_binding(empty_i, world.X_decl, world.X_rt)
    both_i, y_binding = assume_set_binding(set_i, world.Y_decl, world.Y_rt)
    full_i, _ = assume_object_binding(both_i, world.a_decl, 1)
    @test isempty(bindings(empty_i))
    @test Tuple(binding_category(item) for item in bindings(set_i)) == (SetBinding,)
    @test Tuple(binding_category(item) for item in bindings(both_i)) ==
        (SetBinding, SetBinding)
    @test Tuple(binding_category(item) for item in bindings(full_i)) ==
        (SetBinding, SetBinding, ObjectBinding)
    @test runtime_handle(x_binding) !== runtime_handle(y_binding)
    @test runtime_value(set_i, world.X_decl) === world.X_rt
    @test runtime_value(both_i, world.Y_decl) === world.Y_rt
    @test_throws MissingRuntimeBindingError runtime_binding(set_i, world.Y_decl)
    @test theory_digest(full_i) == theory_digest(theory)
    @test interpretation_theory(full_i) === theory
    @test portability(full_i) === SessionLocal
    @test !is_portable(full_i)

    # Runtime membership is deliberately evaluated through the provider for
    # values on both sides of the provider's boundary, including zero.
    good = _bridge_good_interpretation()
    # Representative negative, zero, positive, and magnitude-boundary inputs.
    for value in (-32, 0, 32, typemax(Int))
        formula = runtime_membership_formula(value, world.X_sym)
        observation = observe(good, formula)
        @test observation_formula(observation) === formula
        @test observation_operation(observation) === :membership
        @test is_affirmed(judgment(observation)) == (value > 0)
        @test portability(formula) === SessionLocal
        @test portability(observation) === SessionLocal
    end
    for value in -24:24
        observation = observe(good,
            runtime_membership_formula(value, world.X_sym))
        @test is_affirmed(judgment(observation)) == (value > 0)
        @test observation_operation(observation) === :membership
    end
    @test is_denied(judgment(observe(good,
        runtime_membership_formula(:not_an_integer, world.X_sym))))
    @test is_unknown(judgment(observe(_bridge_unknown_interpretation(),
        runtime_membership_formula(1, world.X_sym))))

    # Runtime parameters and de Bruijn environments are explicit and scoped.
    parameter = ParameterTerm("hardening.E.parameter", ObjectKind)
    parameter_formula = membership_formula(parameter, world.X_sym)
    for value in (1, -1)
        observed = observe(good, parameter_formula;
            parameters=Dict("hardening.E.parameter" => value))
        @test is_affirmed(judgment(observed)) == (value > 0)
        @test observation_formula(observed) === parameter_formula
    end
    @test_throws RuntimeEvaluationError observe(good, parameter_formula)
    @test_throws RuntimeEvaluationError observe(good, parameter_formula;
        parameters=Dict("hardening.E.other" => 1))
    @test_throws RuntimeEvaluationError realize_term(good, parameter;
        parameters=Dict("hardening.E.other" => 1))
    @test realize_term(good, parameter;
        parameters=("hardening.E.parameter" => 7,)) == 7
    @test realize_term(good, BoundVariableTerm(0, ObjectKind); bound=(9, 4)) == 9
    @test realize_term(good, BoundVariableTerm(1, ObjectKind); bound=(9, 4)) == 4
    @test_throws RuntimeEvaluationError realize_term(good,
        BoundVariableTerm(2, ObjectKind); bound=(9, 4))
    @test_throws RuntimeEvaluationError observe(good,
        membership_formula(BoundVariableTerm(0, ObjectKind), world.X_sym))

    # Every observation records only the runtime bindings it actually used.
    membership_obs = observe(good, world.p)
    relation_obs = observe(good, world.relation_atom)
    equality_obs = observe(good, world.equality)
    subset_obs = observe(good, subset_formula(world.X_sym, world.X_sym))
    @test Tuple(binding.reference for binding in observation_bindings(membership_obs)) ==
        (declaration_ref(world.a_decl), declaration_ref(world.X_decl))
    @test Tuple(binding.reference for binding in observation_bindings(relation_obs)) ==
        (declaration_ref(world.R_decl), declaration_ref(world.a_decl),
            declaration_ref(world.a_decl))
    @test Tuple(binding.reference for binding in observation_bindings(equality_obs)) ==
        (declaration_ref(world.X_decl), declaration_ref(world.a_decl),
            declaration_ref(world.a_decl))
    @test Tuple(binding.reference for binding in observation_bindings(subset_obs)) ==
        (declaration_ref(world.X_decl), declaration_ref(world.X_decl))
    @test observation_operation(relation_obs) === :relates
    @test observation_operation(equality_obs) === :equal_in
    @test observation_operation(subset_obs) === :subseteq
    @test is_unknown(judgment(equality_obs))
    @test is_affirmed(judgment(subset_obs))

    and_good = observe(good, and_formula(world.p, world.p))
    and_bad = observe(_bridge_bad_interpretation(), and_formula(world.p, world.p))
    and_unknown = observe(_bridge_unknown_interpretation(),
        and_formula(world.p, world.p))
    @test is_affirmed(judgment(and_good))
    @test is_denied(judgment(and_bad))
    @test is_unknown(judgment(and_unknown))
    @test observation_operation(and_good) === :and
    @test length(observation_bindings(and_good)) == 4
    @test is_unknown(judgment(observe(good, or_formula(world.p, world.p))))
    @test is_unknown(judgment(observe(good,
        implies_formula(world.p, world.p))))
    @test is_unknown(judgment(observe(good, world.universal)))

    # Observation, comparison, and runtime support never alter formal status.
    before_digest = theory_digest(theory)
    before_class = verification_class(world.T_decl)
    support = interpret_theorem(good, world.T_decl)
    agreed = compare(support, membership_obs)
    bad = _bridge_bad_interpretation()
    contradicted = compare(interpret_theorem(bad, world.T_decl),
        observe(bad, world.p))
    @test comparison_status(agreed) === Agreement
    @test comparison_status(contradicted) === Conflict
    @test verification_class(world.T_decl) === before_class === KernelChecked
    @test theory_digest(theory) == before_digest
    @test theory_digest(good) == before_digest
    @test is_assumption_dependent(formal_judgment(theory, world.T_decl))
    @test formal_ref(support) == declaration_ref(world.T_decl)
    @test portability(support) === SessionLocal
    @test !is_portable(support)
    @test explain(agreed).theory == before_digest
    @test explain(membership_obs).theory == before_digest

    runtime_formula = runtime_membership_formula(1, world.X_sym)
    @test_throws ArgumentError checked_proof(theory, runtime_formula, (),
        ProofCertificate((), 1))
    @test_throws ArgumentError declare_axiom(theory, "hardening.E.runtime-axiom",
        "runtime evidence", runtime_formula)
    @test_throws ArgumentError declare_conjecture(theory,
        "hardening.E.runtime-conjecture", "runtime conjecture", runtime_formula)
    @test_throws ArgumentError finite_decide_formula(runtime_formula,
        FiniteDecisionEnvironment(theory))
    @test_throws MethodError finite_presentation_formula(runtime_formula,
        empty_set(world.X_sym))
    @test !is_portable(runtime_formula)
    @test !is_portable(observe(good, runtime_formula))
    @test is_portable(world.p)
    @test verification_class(world.T_decl) === KernelChecked
end

@testset "Phase E exact theory scope and whole-tree provider prevalidation" begin
    world = _BRIDGE
    theory = world.theory
    good = _bridge_good_interpretation()
    support = interpret_theorem(good, world.T_decl)

    # An unrelated theory extension changes the exact snapshot even when the
    # proposition and runtime values are retained.
    extended, _ = declare_axiom(theory, "hardening.E.snapshot-extension",
        "unrelated snapshot extension", implies_formula(world.p, world.p))
    extended_i = RuntimeInterpretation(extended)
    extended_i, _ = assume_set_binding(extended_i, world.X_decl, world.X_rt)
    extended_i, _ = assume_object_binding(extended_i, world.a_decl, 1)
    extended_observation = observe(extended_i, world.p)
    extended_comparison = compare(support, extended_observation)
    @test comparison_status(extended_comparison) === NotComparable
    @test observation_formula(extended_observation) == world.p
    @test theory_digest(extended_i) != theory_digest(theory)
    @test formal_ref(support) == declaration_ref(world.T_decl)
    @test is_assumption_dependent(judgment(support))
    @test portability(extended_comparison) === SessionLocal

    # The same runtime value can sit under two different formal declarations;
    # that does not make their propositions comparable.
    copied = RuntimeInterpretation(theory)
    copied, _ = assume_set_binding(copied, world.X_decl, world.X_rt)
    copied, original_binding = assume_object_binding(copied, world.a_decl, 1)
    copied, copy_binding = assume_object_binding(copied, world.copy_decl, 1)
    copied_support = interpret_theorem(copied, world.T_decl)
    copy_formula = membership_formula(formal_symbol(world.copy_decl), world.X_sym)
    copy_observation = observe(copied, copy_formula)
    copy_comparison = compare(copied_support, copy_observation)
    @test runtime_value(copied, world.a_decl) == runtime_value(copied, world.copy_decl)
    @test formal_ref(original_binding) != formal_ref(copy_binding)
    @test comparison_status(copy_comparison) === NotComparable
    @test observation_formula(copy_observation) == copy_formula

    # Reusing the same runtime set through two independently-created
    # interpretations still creates distinct session-local handles.
    first = _bridge_good_interpretation()
    second = _bridge_good_interpretation()
    first_handle = runtime_handle(runtime_binding(first, world.X_decl))
    second_handle = runtime_handle(runtime_binding(second, world.X_decl))
    @test runtime_value(first, world.X_decl) === runtime_value(second, world.X_decl)
    @test first_handle !== second_handle
    @test comparison_status(compare(interpret_theorem(first, world.T_decl),
        observe(second, world.p))) === NotComparable

    # A bad child anywhere in the formal tree is rejected before the set
    # provider runs, including children below unevaluated formula constructors.
    provider_calls = Ref(0)
    counting_set = PredicateSet(:hardening_E_prevalidation, value -> begin
        provider_calls[] += 1
        value == 1
    end)
    guarded = RuntimeInterpretation(theory)
    guarded, _ = assume_set_binding(guarded, world.X_decl, counting_set)
    guarded, _ = assume_object_binding(guarded, world.a_decl, 1)
    ghost = DeclaredConstantTerm("hardening.E.unadmitted-child", ObjectKind)
    invalid_atom = membership_formula(ghost, world.X_sym)
    invalid_trees = (invalid_atom, and_formula(world.p, invalid_atom),
        or_formula(world.p, invalid_atom),
        implies_formula(world.p, invalid_atom),
        forall_in(world.X_sym) do _
            invalid_atom
        end)
    for invalid_tree in invalid_trees
        @test_throws RuntimeBindingTheoryError observe(guarded, invalid_tree)
        @test provider_calls[] == 0
    end
    @test_throws RuntimeEvaluationError observe(guarded,
        and_formula(world.p, _BridgeForeignFormula()))
    @test provider_calls[] == 0
    @test is_affirmed(judgment(observe(guarded, world.p)))
    @test provider_calls[] == 1

    empty_i = RuntimeInterpretation(theory)
    for symbol in (world.a_sym, world.X_sym, world.f_sym, world.R_sym)
        @test_throws MissingRuntimeBindingError realize_term(empty_i, symbol)
    end
end

struct _HardeningMalformedProviderSet end
SetSemantics.membership(::Int, ::_HardeningMalformedProviderSet) = :affirmed
struct _HardeningNotApplicableProviderSet end
SetSemantics.membership(::Int, ::_HardeningNotApplicableProviderSet) =
    Judgment(NotApplicable; provenance="hardening provider has no membership question")

@testset "Phase E checked binding endpoints and realized compound terms" begin
    world = _BRIDGE
    interpretation = RuntimeInterpretation(world.theory)
    interpretation, x_binding = assume_set_binding(interpretation,
        world.X_decl, world.X_rt)
    interpretation, y_binding = assume_set_binding(interpretation,
        world.Y_decl, world.Y_rt)
    interpretation, object_binding = assume_object_binding(interpretation,
        world.a_decl, 1)
    checked, map_binding = checked_map_binding(interpretation, world.f_decl,
        _BRIDGE_F_RT)
    checked, relation_binding = checked_relation_binding(checked,
        world.R_decl, _BRIDGE_R_RT)

    @test check_binding(checked, x_binding).outcome === NotApplicable
    @test check_binding(checked, y_binding).outcome === NotApplicable
    @test check_binding(checked, object_binding).outcome === NotApplicable
    @test is_affirmed(check_binding(checked, map_binding))
    @test is_affirmed(check_binding(checked, relation_binding))
    @test Tuple(binding_category(binding) for binding in bindings(checked)) ==
        (SetBinding, SetBinding, ObjectBinding, MapBinding, RelationBinding)
    @test runtime_value(checked, world.f_decl) === _BRIDGE_F_RT
    @test runtime_value(checked, world.R_decl) === _BRIDGE_R_RT

    wrong_source_map = SetSemantics.Map(world.Y_rt, world.Y_rt, identity)
    wrong_target_map = SetSemantics.Map(world.X_rt, world.X_rt, identity)
    @test_throws RuntimeBindingConflictError checked_map_binding(interpretation,
        world.f_decl, wrong_source_map)
    @test_throws RuntimeBindingConflictError checked_map_binding(interpretation,
        world.f_decl, wrong_target_map)
    wrong_left_relation = SetSemantics.Relation(world.Y_rt, world.X_rt, ==)
    wrong_right_relation = SetSemantics.Relation(world.X_rt, world.Y_rt, ==)
    @test_throws RuntimeBindingConflictError checked_relation_binding(
        interpretation, world.R_decl, wrong_left_relation)
    @test_throws RuntimeBindingConflictError checked_relation_binding(
        interpretation, world.R_decl, wrong_right_relation)
    @test length(bindings(interpretation)) == 3
    @test_throws RuntimeBindingConflictError check_binding(interpretation,
        map_binding)
    @test_throws RuntimeBindingConflictError check_binding(interpretation,
        relation_binding)
    @test_throws RuntimeBindingConflictError assume_map_binding(checked,
        world.f_decl, _BRIDGE_F_RT)
    @test_throws RuntimeBindingConflictError assume_relation_binding(checked,
        world.R_decl, _BRIDGE_R_RT)
    @test_throws MissingRuntimeBindingError runtime_binding(interpretation,
        world.f_decl)
    @test_throws MissingRuntimeBindingError runtime_binding(interpretation,
        world.R_decl)

    good = _bridge_good_interpretation()
    applied_membership = membership_formula(world.application, world.Y_sym)
    application_observation = observe(good, applied_membership)
    @test is_affirmed(judgment(application_observation))
    @test observation_operation(application_observation) === :membership
    @test observation_formula(application_observation) === applied_membership
    @test !is_portable(application_observation)
    @test portability(application_observation) === SessionLocal
    @test declaration_ref(world.a_decl) in Tuple(binding.reference
        for binding in observation_bindings(application_observation))
    @test declaration_ref(world.f_decl) in Tuple(binding.reference
        for binding in observation_bindings(application_observation))

    pair_membership = membership_formula(world.pair, world.product)
    pair_observation = observe(good, pair_membership)
    @test is_affirmed(judgment(pair_observation))
    @test observation_operation(pair_observation) === :membership
    @test observation_formula(pair_observation) === pair_membership
    @test !is_portable(pair_observation)
    @test declaration_ref(world.X_decl) in Tuple(binding.reference
        for binding in observation_bindings(pair_observation))

    relation_observation = observe(good, world.relation_atom)
    @test is_affirmed(judgment(relation_observation))
    @test observation_operation(relation_observation) === :relates
    @test declaration_ref(world.R_decl) in Tuple(binding.reference
        for binding in observation_bindings(relation_observation))
    @test declaration_ref(world.a_decl) in Tuple(binding.reference
        for binding in observation_bindings(relation_observation))
    @test explain(application_observation).operation === :membership
    @test explain(pair_observation).operation === :membership
    @test explain(relation_observation).operation === :relates
    @test explain(application_observation).theory == theory_digest(world.theory)
    @test explain(pair_observation).theory == theory_digest(world.theory)
    @test explain(relation_observation).theory == theory_digest(world.theory)
    @test_throws MethodError checked_proof(world.theory,
        application_observation, (),
        ProofCertificate((HypothesisNode(1),), 1))
    @test_throws MethodError declare_axiom(world.theory,
        "hardening.E.observation-axiom", "observation evidence",
        application_observation)
    @test_throws MethodError declare_conjecture(world.theory,
        "hardening.E.observation-conjecture", "observation evidence",
        application_observation)
    @test_throws MethodError finite_decide_formula(application_observation,
        FiniteDecisionEnvironment(world.theory))

    agreement_support = interpret_theorem(good, world.T_decl)
    agreement = compare(agreement_support, observe(good, world.p))
    bad = _bridge_bad_interpretation()
    conflict = compare(interpret_theorem(bad, world.T_decl),
        observe(bad, world.p))
    unknown = _bridge_unknown_interpretation()
    undetermined = compare(interpret_theorem(unknown, world.T_decl),
        observe(unknown, world.p))
    @test comparison_status(agreement) === Agreement
    @test comparison_status(conflict) === Conflict
    @test comparison_status(undetermined) === Undetermined
    @test explain(agreement).status === Agreement
    @test explain(conflict).status === Conflict
    @test explain(undetermined).status === Undetermined
    @test is_portable(statement(agreement_support))
    @test portability(agreement) === SessionLocal
    @test portability(conflict) === SessionLocal
    @test portability(undetermined) === SessionLocal
    @test verification_class(world.T_decl) === KernelChecked
    @test theory_digest(good) == theory_digest(bad) == theory_digest(unknown)
    @test theory_digest(good) == theory_digest(world.theory)
    @test verification_class(world.T_decl) === KernelChecked

    malformed = RuntimeInterpretation(world.theory)
    malformed, _ = assume_set_binding(malformed, world.X_decl,
        _HardeningMalformedProviderSet())
    malformed, _ = assume_object_binding(malformed, world.a_decl, 1)
    @test_throws MethodError observe(malformed, world.p)

    not_applicable = RuntimeInterpretation(world.theory)
    not_applicable, _ = assume_set_binding(not_applicable, world.X_decl,
        _HardeningNotApplicableProviderSet())
    not_applicable, _ = assume_object_binding(not_applicable, world.a_decl, 1)
    not_applicable_observation = observe(not_applicable, world.p)
    not_applicable_comparison = compare(
        interpret_theorem(not_applicable, world.T_decl),
        not_applicable_observation)
    @test judgment(not_applicable_observation).outcome === NotApplicable
    @test comparison_status(not_applicable_comparison) === Undetermined
    @test explain(not_applicable_comparison).status === Undetermined
    @test portability(not_applicable_comparison) === SessionLocal
end

@testset "Phase E prevalidation reaches every nested formal child" begin
    world = _BRIDGE
    provider_calls = Ref(0)
    counting_set = PredicateSet(:hardening_E_nested_prevalidation, value -> begin
        provider_calls[] += 1
        value == 1
    end)
    interpretation = RuntimeInterpretation(world.theory)
    interpretation, _ = assume_set_binding(interpretation, world.X_decl,
        counting_set)
    interpretation, _ = assume_object_binding(interpretation, world.a_decl, 1)

    ghost = DeclaredConstantTerm("hardening.E.nested-ghost", ObjectKind)
    ghost_set = DeclaredConstantTerm("hardening.E.nested-ghost-set", SetKind)
    ghost_membership = membership_formula(ghost, world.X_sym)
    context = FormationContext(ghost_membership,
        membership_formula(world.a_sym, world.X_sym))
    invalid_equality = element_equality_formula(world.X_sym, ghost,
        world.a_sym; formation_context=context)
    invalid_relation = relation_formula(world.R_sym, ghost, world.a_sym;
        formation_context=context)
    invalid_application = apply_term(world.f_sym, ghost;
        context=FormationContext(ghost_membership))
    invalid_pair = pair_term(world.product, ghost, world.a_sym;
        context=FormationContext(context.facts...))
    invalid_trees = (
        ghost_membership,
        and_formula(world.p, ghost_membership),
        or_formula(world.p, ghost_membership),
        implies_formula(world.p, ghost_membership),
        forall_in(world.X_sym) do _
            ghost_membership
        end,
        exists_in(world.X_sym) do _
            ghost_membership
        end,
        invalid_equality,
        invalid_relation,
        subset_formula(ghost_set, world.X_sym),
        membership_formula(invalid_application, world.Y_sym),
        membership_formula(invalid_pair, world.product))

    for invalid_tree in invalid_trees
        @test_throws RuntimeBindingTheoryError observe(interpretation,
            invalid_tree)
        @test provider_calls[] == 0
    end
    @test_throws RuntimeBindingTheoryError observe(interpretation,
        not_formula(ghost_membership))
    @test provider_calls[] == 0
    @test is_affirmed(judgment(observe(interpretation, world.p)))
    @test provider_calls[] == 1
end
