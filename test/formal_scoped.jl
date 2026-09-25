struct _FormalEqualityTrap end
Base.:(==)(::_FormalEqualityTrap, ::_FormalEqualityTrap) =
    error("runtime equality must not decide contextual mathematical equality")
Base.isequal(::_FormalEqualityTrap, ::_FormalEqualityTrap) =
    error("runtime isequal must not decide contextual mathematical equality")

@testset "formal map application requires actual-domain qualification" begin
    source_set = DeclaredConstantTerm("map_source", SetKind)
    actual_domain = DeclaredConstantTerm("map_domain", SetKind)
    target_set = DeclaredConstantTerm("map_target", SetKind)
    f = formal_map("partial_f", source_set, actual_domain, target_set)
    x = ParameterTerm("map_x", ObjectKind)

    @test_throws ArgumentError apply_term(f, x)
    @test_throws ArgumentError apply_term(f, x;
        context=FormationContext(membership_formula(x, source_set)))

    domain_context = FormationContext(membership_formula(x, actual_domain))
    application = apply_term(f, x; context=domain_context)
    proposition = membership_formula(application, target_set)
    @test_throws ArgumentError canonicalize(proposition)
    @test canonicalize(proposition; context=domain_context) == proposition

    second_domain = DeclaredConstantTerm("second_map_domain", SetKind)
    multiple_contexts = FormationContext(membership_formula(x, actual_domain),
        membership_formula(x, second_domain))
    second_map = formal_map("second_domain_map", source_set, second_domain, target_set)
    second_application = apply_term(second_map, x; context=multiple_contexts)
    @test canonicalize(membership_formula(second_application, target_set);
        context=multiple_contexts) isa MembershipFormula

    bad_application = SS.MapApplicationTerm(f, x,
        membership_formula(x, actual_domain))
    @test_throws ArgumentError canonicalize(membership_formula(bad_application, target_set))
    @test_throws MethodError SS.MapApplicationTerm(f, x)

    under_binder = forall_in(actual_domain; name=:x) do point
        membership_formula(apply_term(f, point), target_set)
    end
    alpha_renamed = forall_in(actual_domain; name=:renamed) do point
        membership_formula(apply_term(f, point), target_set)
    end
    @test under_binder == alpha_renamed
    @test is_closed(under_binder)
    @test is_portable(under_binder)

    context_bound_application = forall_in(actual_domain) do point, local_context
        @test length(local_context.facts) == 1
        membership_formula(apply_term(f, point; context=local_context), target_set)
    end
    @test context_bound_application == under_binder

    @test_throws ArgumentError begin
        forall_in(source_set) do point
            membership_formula(apply_term(f, point), target_set)
        end
    end
end

@testset "pair formation is tied to the specified product" begin
    left_set = DeclaredConstantTerm("pair_left", SetKind)
    right_set = DeclaredConstantTerm("pair_right", SetKind)
    product = product_set(left_set, right_set)
    x = ParameterTerm("pair_x", ObjectKind)
    y = ParameterTerm("pair_y", ObjectKind)

    @test_throws ArgumentError pair_term(product, x, y)
    left_only = FormationContext(membership_formula(x, left_set))
    @test_throws ArgumentError pair_term(product, x, y; context=left_only)
    reversed = FormationContext(membership_formula(x, right_set),
        membership_formula(y, left_set))
    @test_throws ArgumentError pair_term(product, x, y; context=reversed)

    pair_context = FormationContext(membership_formula(x, left_set),
        membership_formula(y, right_set))
    pair = pair_term(product, x, y; context=pair_context)
    @test canonicalize(pair; context=pair_context) == pair
    @test_throws ArgumentError canonicalize(pair)
    @test_throws MethodError SS.PairTerm(product, x, y)
    pair_formula = forall_in(left_set) do first
        forall_in(right_set) do second
            element_equality_formula(product,
                pair_term(product, first, second),
                pair_term(product, first, second))
        end
    end
    @test is_closed(pair_formula)
    @test portability(pair_formula) === Portable
end

@testset "contextual equality and respectfulness stay ordinary propositions" begin
    carrier = DeclaredConstantTerm("setoid_carrier", SetKind)
    subset = DeclaredConstantTerm("setoid_subset", SetKind)
    other = DeclaredConstantTerm("setoid_other", SetKind)
    f = formal_map("setoid_map", carrier, subset, other)
    relation = formal_relation("setoid_relation", carrier, other)

    laws = setoid_law_formulas(carrier)
    @test laws.reflexive isa ForAllInFormula
    @test laws.symmetric isa ForAllInFormula
    @test laws.transitive isa ForAllInFormula
    @test all(is_closed, (laws.reflexive, laws.symmetric, laws.transitive))
    @test element_equality_formula(carrier,
        ParameterTerm("a", ObjectKind), ParameterTerm("b", ObjectKind)) isa
        ElementEqualityFormula

    map_respect = map_respectfulness_formula(f)
    subset_respect = subset_respectfulness_formula(subset, carrier)
    relation_respect = relation_respectfulness_formula(relation)
    @test is_closed(map_respect)
    @test is_closed(subset_respect)
    @test is_closed(relation_respect)
    @test is_portable(map_respect)
    @test is_portable(subset_respect)
    @test is_portable(relation_respect)
    @test map_respect == map_respectfulness_formula(
        formal_map("setoid_map", carrier, subset, other))

    parameter_domain = ParameterTerm("parameter_domain", SetKind)
    parameter_target = ParameterTerm("parameter_target", SetKind)
    symbolic_map = formal_map("symbolic_map", parameter_domain,
        parameter_domain, parameter_target)
    point = ParameterTerm("symbolic_point", ObjectKind)
    qualified_symbolic = apply_term(symbolic_map, point;
        context=FormationContext(membership_formula(point, parameter_domain)))
    instantiated_symbolic = substitute_parameter(qualified_symbolic,
        parameter_domain, carrier)
    @test instantiated_symbolic.map.actual_domain == carrier
    @test instantiated_symbolic.qualification.set == carrier

    runtime = PredicateSet(:formal_equal_context, _ -> true)
    @test is_unknown(equal_in(1, 1, runtime))
    runtime_carrier = PredicateSet(:equal_in_quotient, x -> x isa Int)
    quotient_relation = SS.Relation(runtime_carrier, runtime_carrier,
        (x, y) -> x == y)
    equivalence = EquivalenceRelation(quotient_relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    quotient = QuotientSet(equivalence)
    ca, cb = EquivalenceClass(quotient, 1), EquivalenceClass(quotient, 1)
    @test is_affirmed(equal_in(ca, cb, quotient))

    @test is_unknown(equal_in(_FormalEqualityTrap(), _FormalEqualityTrap(), carrier))
end


@testset "formal set terms remain objects without a unique parent set" begin
    powerset = DeclaredConstantTerm("powerset", SetKind)
    set_parameter = ParameterTerm("formal_set", SetKind)
    other_parameter = ParameterTerm("another_formal_set", SetKind)

    quantified = forall_in(powerset; kind=SetKind, name=:A) do A
        element_equality_formula(powerset, A, A)
    end
    @test is_closed(quantified)
    @test free_variables(quantified) == ()
    @test membership_formula(set_parameter, powerset) isa MembershipFormula
    context = FormationContext(membership_formula(set_parameter, powerset),
        membership_formula(set_parameter, DeclaredConstantTerm("universe", SetKind)))
    @test length(context.facts) == 2
    @test is_unknown(equal_in(set_parameter, other_parameter, powerset))
    set_binder = forall_in(powerset; kind=SetKind) do A
        membership_formula(A, powerset)
    end
    @test is_closed(set_binder)
end
