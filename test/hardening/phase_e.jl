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
    for value in (-32, -8, -1, 0, 1, 2, 3, 8, 16, 32)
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
    for value in (1, 2, 11, -1, 0)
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
