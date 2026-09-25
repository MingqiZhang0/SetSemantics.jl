@testset "formal kinds and terms keep syntax separate from membership" begin
    object = ParameterTerm("point", ObjectKind)
    set = DeclaredConstantTerm("integers", SetKind)
    map = DeclaredConstantTerm("successor", MapKind)
    relation = DeclaredConstantTerm("less_than", RelationKind)

    @test formal_kind(object) === ObjectKind
    @test formal_kind(set) === SetKind
    @test formal_kind(map) === MapKind
    @test formal_kind(relation) === RelationKind
    @test portability(object) === Portable
    @test membership_formula(set, set) isa MembershipFormula
    product = product_set(set, set)
    product_pair = pair_term(product, object, object;
        context=FormationContext(membership_formula(object, set)))
    @test is_portable(product_pair)
    formal_successor = formal_map("successor", set, set, set)
    application = apply_term(formal_successor, object;
        context=FormationContext(membership_formula(object, set)))
    @test formal_kind(application) === ObjectKind
    set_valued_map = formal_total_map("set-valued", set, set;
        argument_kind=SetKind, result_kind=SetKind)
    @test set_valued_map.argument_kind === SetKind
    @test set_valued_map.result_kind === SetKind
    inferred_map = @inferred formal_map("inferred-map", set, set, set)
    inferred_total_map = @inferred formal_total_map("inferred-total-map", set, set;
        result_kind=SetKind)
    inferred_relation = @inferred formal_relation("inferred-relation", set, set;
        left_kind=SetKind)
    inferred_application = @inferred apply_term(inferred_map, object;
        context=FormationContext(membership_formula(object, set)))
    @test (@inferred formal_kind(inferred_application)) === ObjectKind
    @test (@inferred portability(inferred_application)) === Portable
    @test (@inferred is_portable(inferred_application))
    @test (@inferred canonicalize(membership_formula(object, set);
        context=FormationContext(membership_formula(object, set)))) isa MembershipFormula
    @test formal_kind(inferred_total_map) === MapKind
    @test formal_kind(inferred_relation) === RelationKind
    @test portability(RuntimeConstantTerm(() -> true)) === SessionLocal
    @test !is_portable(RuntimeConstantTerm(17))
    runtime_a = RuntimeConstantTerm(17)
    runtime_b = RuntimeConstantTerm(17)
    @test runtime_a != runtime_b
    @test runtime_a == runtime_a

    @test_throws ArgumentError BoundVariableTerm(-1, ObjectKind)
    @test_throws ArgumentError ParameterTerm("", ObjectKind)
    @test_throws ArgumentError DeclaredConstantTerm("formula", FormulaKind)
    @test_throws ArgumentError apply_term(formal_successor, object)
    @test_throws ArgumentError apply_term(formal_successor, set)
    @test_throws ArgumentError pair_term(product, object, object)
    @test_throws MethodError RuntimeConstantTerm{Int}(17, ObjectKind,
        SS._SessionLocalIdentity())
end

@testset "formal formulas have sealed formation and canonical binders" begin
    carrier = DeclaredConstantTerm("carrier", SetKind)
    relation = formal_relation("relation", carrier, carrier)

    by_x_y = forall_in(carrier; name=:x) do x
        forall_in(carrier; name=:y) do y
            relation_formula(relation, x, y)
        end
    end
    by_a_b = forall_in(carrier; name=:a) do a
        forall_in(carrier; name=:b) do b
            relation_formula(relation, a, b)
        end
    end
    @test by_x_y isa ForAllInFormula
    @test by_x_y == by_a_b
    @test isequal(by_x_y, by_a_b)
    @test hash(by_x_y) == hash(by_a_b)
    @test is_closed(by_x_y)
    @test isempty(free_variables(by_x_y))
    @test portability(by_x_y) === Portable

    @test by_x_y.body isa ForAllInFormula
    inner_relation = by_x_y.body.body
    @test inner_relation.left == BoundVariableTerm(1, ObjectKind)
    @test inner_relation.right == BoundVariableTerm(0, ObjectKind)

    p = membership_formula(ParameterTerm("x", ObjectKind), carrier)
    @test !is_closed(p)
    @test is_closed(p; parameters=(ParameterTerm("x", ObjectKind),))
    @test !is_closed(p; parameters=(ParameterTerm("x", SetKind),))
    @test free_variables(p) == (ParameterTerm("x", ObjectKind),)

    open = membership_formula(BoundVariableTerm(0, ObjectKind), carrier)
    @test !is_closed(open)
    @test free_variables(open) == ((:bound, 0, ObjectKind),)

    @test_throws ArgumentError subset_formula(relation, carrier)
    @test_throws ArgumentError element_equality_formula(relation,
        ParameterTerm("a", ObjectKind), ParameterTerm("b", ObjectKind))
    @test_throws ArgumentError relation_formula(carrier,
        ParameterTerm("a", ObjectKind), ParameterTerm("b", ObjectKind))
    @test_throws MethodError ForAllInFormula(carrier, ObjectKind,
        membership_formula(BoundVariableTerm(0, SetKind), carrier))
end

@testset "formal substitutions are capture-safe and kind-checked" begin
    carrier = DeclaredConstantTerm("substitution_carrier", SetKind)
    relation = formal_relation("substitution_relation", carrier, carrier)
    point = DeclaredConstantTerm("point", ObjectKind)
    q = forall_in(carrier) do x
        membership_formula(x, carrier)
    end

    @test instantiate_bound(q, point) == membership_formula(point, carrier)
    @test substitute_bound(q.body, point) == membership_formula(point, carrier)
    @test_throws ArgumentError instantiate_bound(q, carrier)
    @test_throws ArgumentError substitute_bound(q.body,
        DeclaredConstantTerm("other_set", SetKind))

    nested = forall_in(carrier; name=:x) do x
        forall_in(carrier; name=:y) do y
            relation_formula(relation, x, y)
        end
    end
    reduced = substitute_bound(nested.body, point)
    @test reduced isa ForAllInFormula
    reduced_expected_context = FormationContext(
        membership_formula(point, carrier),
        membership_formula(BoundVariableTerm(0, ObjectKind), carrier))
    @test reduced.body == relation_formula(relation, point,
        BoundVariableTerm(0, ObjectKind);
        formation_context=reduced_expected_context)

    parameter = ParameterTerm("formal_point", ObjectKind)
    under_binder = forall_in(carrier; kind=ObjectKind) do _
        membership_formula(parameter, carrier)
    end
    capture_safe = substitute_parameter(under_binder, parameter, BoundVariableTerm(0, ObjectKind))
    @test capture_safe.body.element == BoundVariableTerm(1, ObjectKind)
    @test free_variables(capture_safe) == ((:bound, 0, ObjectKind),)

    capture_by_ground_substitution = substitute_term(under_binder, parameter,
        BoundVariableTerm(0, ObjectKind))
    @test capture_by_ground_substitution.body.element == BoundVariableTerm(1, ObjectKind)

    @test substitute_term(membership_formula(point, carrier), point,
        ParameterTerm("replacement", ObjectKind)) ==
        membership_formula(ParameterTerm("replacement", ObjectKind), carrier)
    @test_throws ArgumentError substitute_term(membership_formula(point, carrier),
        point, carrier)
end

@testset "logical constructors preserve formula identity" begin
    carrier = DeclaredConstantTerm("logic_carrier", SetKind)
    x = ParameterTerm("logic_x", ObjectKind)
    p = membership_formula(x, carrier)
    q = subset_formula(carrier, carrier)

    @test and_formula(p, q) isa AndFormula
    @test or_formula(p, q) isa OrFormula
    @test implies_formula(p, q) isa ImpliesFormula
    @test not_formula(p) == ImpliesFormula(p, BottomFormula())
    @test iff_formula(p, q) isa AndFormula
    @test !is_closed(iff_formula(p, q))
end
