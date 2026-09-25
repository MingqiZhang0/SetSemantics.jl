struct _FormalEqualityTrap end
Base.:(==)(::_FormalEqualityTrap, ::_FormalEqualityTrap) =
    error("runtime equality must not decide contextual mathematical equality")
Base.isequal(::_FormalEqualityTrap, ::_FormalEqualityTrap) =
    error("runtime isequal must not decide contextual mathematical equality")

struct _ForeignFormalTerm <: SS.FormalTerm
    kind::FormalKind
end
struct _ForeignFormalFormula <: SS.FormalFormula end
struct _ForeignFormalRelation <: SS.FormalTerm
    kind::FormalKind
end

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
    @test formation_context(application).facts ==
        (membership_formula(application, target_set),)
    target_equality = element_equality_formula(target_set, application, application)
    @test canonicalize(target_equality; context=domain_context) == target_equality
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

    @test_throws MethodError SS.MapApplicationTerm(f, x,
        membership_formula(x, actual_domain))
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
    @test formation_context(pair).facts == (membership_formula(pair, product),)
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
    equality_a = ParameterTerm("a", ObjectKind)
    equality_b = ParameterTerm("b", ObjectKind)
    @test_throws ArgumentError element_equality_formula(carrier, equality_a, equality_b)
    @test element_equality_formula(carrier, equality_a, equality_b;
        formation_context=FormationContext(membership_formula(equality_a, carrier),
            membership_formula(equality_b, carrier))) isa ElementEqualityFormula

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

@testset "many-sorted map and relation signatures" begin
    I = DeclaredConstantTerm("sort_I", SetKind)
    X = DeclaredConstantTerm("sort_X", SetKind)
    PX = DeclaredConstantTerm("sort_PX", SetKind)
    i = ParameterTerm("sort_i", ObjectKind)
    A = ParameterTerm("sort_A", SetKind)
    object_map = formal_total_map("object-map", I, X)
    object_context = FormationContext(membership_formula(i, I))
    @test formal_kind(apply_term(object_map, i; context=object_context)) === ObjectKind
    @test_throws ArgumentError apply_term(object_map, A;
        context=FormationContext(membership_formula(A, I)))

    set_family = formal_total_map("set-family", I, PX;
        argument_kind=ObjectKind, result_kind=SetKind)
    family_formula = forall_in(I; name=:i) do index
        Ai = apply_term(set_family, index)
        and_formula(subset_formula(Ai, X), forall_in(Ai; name=:x) do x
            membership_formula(x, X)
        end)
    end
    @test is_closed(family_formula)
    @test family_formula.body.left.subset isa MapApplicationTerm
    @test formal_kind(family_formula.body.left.subset) === SetKind
    @test family_formula.body.right.domain == family_formula.body.left.subset

    set_map = formal_total_map("set-map", PX, PX;
        argument_kind=SetKind, result_kind=SetKind)
    set_map_formula = forall_in(PX; kind=SetKind, name=:A) do set_value
        subset_formula(apply_term(set_map, set_value), X)
    end
    @test is_closed(set_map_formula)
    @test set_map_formula.binder_kind === SetKind
    @test set_map_formula.body.subset.kind === SetKind

    set_to_object = formal_total_map("set-to-object", PX, X;
        argument_kind=SetKind, result_kind=ObjectKind)
    set_to_object_formula = forall_in(PX; kind=SetKind) do set_value
        membership_formula(apply_term(set_to_object, set_value), X)
    end
    @test set_to_object_formula.body.element.kind === ObjectKind
    @test is_closed(set_to_object_formula)

    setoid_on_sets = setoid_law_formulas(PX; element_kind=SetKind)
    @test setoid_on_sets.reflexive.binder_kind === SetKind
    @test is_closed(setoid_on_sets.transitive)
    family_respectfulness = map_respectfulness_formula(set_family)
    set_result_equality = family_respectfulness.body.body.consequent
    @test set_result_equality.left.kind === SetKind
    @test set_result_equality.right.kind === SetKind

    set_relation = formal_relation("set-relation", PX, PX;
        left_kind=SetKind, right_kind=SetKind)
    set_relation_formula = forall_in(PX; kind=SetKind) do left_set
        forall_in(PX; kind=SetKind) do right_set
            relation_formula(set_relation, left_set, right_set)
        end
    end
    @test is_closed(set_relation_formula)

    mixed = formal_relation("mixed-relation", PX, X;
        left_kind=SetKind, right_kind=ObjectKind)
    mixed_formula = forall_in(PX; kind=SetKind) do set_value
        forall_in(X; kind=ObjectKind) do point
            relation_formula(mixed, set_value, point)
        end
    end
    @test is_closed(mixed_formula)
    @test_throws ArgumentError relation_formula(mixed, i, A;
        formation_context=FormationContext(membership_formula(i, PX),
            membership_formula(A, X)))
    @test is_closed(relation_respectfulness_formula(mixed))
    mixed_respectfulness = relation_respectfulness_formula(mixed)
    @test mixed_respectfulness.binder_kind === SetKind
    @test mixed_respectfulness.body.binder_kind === SetKind
    @test mixed_respectfulness.body.body.binder_kind === ObjectKind
    @test mixed_respectfulness.body.body.body.binder_kind === ObjectKind

    set_argument = ParameterTerm("set-argument", SetKind)
    set_application = apply_term(set_map, set_argument;
        context=FormationContext(membership_formula(set_argument, PX)))
    replaced_application = substitute_parameter(set_application, set_argument,
        ParameterTerm("replacement-set-argument", SetKind))
    @test replaced_application.map.argument_kind === SetKind
    @test replaced_application.map.result_kind === SetKind
    @test formal_kind(replaced_application) === SetKind
    @test_throws ArgumentError formal_map("bad-map", I, I, X;
        argument_kind=FormulaKind)
    @test_throws ArgumentError formal_relation("bad-relation", I, X;
        right_kind=FormulaKind)
end

@testset "contextual equality and relation atoms require endpoint qualifications" begin
    X = DeclaredConstantTerm("qualified_X", SetKind)
    Y = DeclaredConstantTerm("qualified_Y", SetKind)
    a = DeclaredConstantTerm("qualified_a", ObjectKind)
    b = DeclaredConstantTerm("qualified_b", ObjectKind)
    R = formal_relation("qualified_R", X, Y)
    both = FormationContext(membership_formula(a, X), membership_formula(b, X))

    @test_throws ArgumentError element_equality_formula(X, a, b)
    @test_throws ArgumentError element_equality_formula(X, a, b;
        formation_context=FormationContext(membership_formula(a, X)))
    eq = element_equality_formula(X, a, b; formation_context=both)
    @test eq isa ElementEqualityFormula
    @test !(eq isa AndFormula)
    @test canonicalize(eq; context=both) == eq
    @test_throws MethodError SS.ElementEqualityFormula(X, a, b)

    x = ParameterTerm("qualified_x", ObjectKind)
    y = ParameterTerm("qualified_y", ObjectKind)
    @test_throws ArgumentError relation_formula(R, x, y)
    @test_throws ArgumentError relation_formula(R, x, y;
        formation_context=FormationContext(membership_formula(x, Y),
            membership_formula(y, Y)))
    relation_context = FormationContext(membership_formula(x, X),
        membership_formula(y, Y))
    rel = relation_formula(R, x, y; formation_context=relation_context)
    @test rel isa RelationFormula
    @test canonicalize(rel; context=relation_context) == rel
    @test_throws MethodError SS.RelationFormula(R, x, y)
    @test_throws ArgumentError relation_formula(_ForeignFormalRelation(RelationKind), x, y)

    symmetric = forall_in(X; name=:x) do left
        forall_in(X; name=:y) do right
            implies_formula(element_equality_formula(X, left, right),
                element_equality_formula(X, right, left))
        end
    end
    bounded_relation = forall_in(X) do left
        forall_in(Y) do right
            implies_formula(relation_formula(R, left, right),
                relation_formula(R, left, right))
        end
    end
    @test is_closed(symmetric)
    @test is_closed(bounded_relation)
end

@testset "dependent signatures canonicalize with binder scope" begin
    PX = DeclaredConstantTerm("dependent_PX", SetKind)

    function dependent_map_formula(name)
        forall_in(PX; name=name, kind=SetKind) do A
            forall_in(A; name=:x, kind=ObjectKind) do x
                f = formal_total_map("dependent-f", A, A)
                element_equality_formula(A, apply_term(f, x), x)
            end
        end
    end
    dependent_map = dependent_map_formula(:A)
    renamed_map = dependent_map_formula(:B)
    @test dependent_map == renamed_map
    @test hash(dependent_map) == hash(renamed_map)
    @test !SS._has_free_surface_variables(dependent_map)
    map_quantifier = dependent_map.body
    map_equality = map_quantifier.body
    @test map_quantifier.domain == BoundVariableTerm(0, SetKind)
    @test map_equality.context == BoundVariableTerm(1, SetKind)
    @test map_equality.left.map.source_set == BoundVariableTerm(1, SetKind)
    @test map_equality.left.map.actual_domain == BoundVariableTerm(1, SetKind)
    @test map_equality.left.map.target_set == BoundVariableTerm(1, SetKind)
    @test map_equality.left.qualification.set == BoundVariableTerm(1, SetKind)
    @test map_equality.left.map.argument_kind === ObjectKind
    @test map_equality.left.map.result_kind === ObjectKind

    function dependent_relation_formula(name)
        forall_in(PX; name=name, kind=SetKind) do A
            forall_in(A; name=:x, kind=ObjectKind) do x
                R = formal_relation("dependent-R", A, A)
                relation_formula(R, x, x)
            end
        end
    end
    dependent_relation = dependent_relation_formula(:A)
    renamed_relation = dependent_relation_formula(:B)
    @test dependent_relation == renamed_relation
    @test hash(dependent_relation) == hash(renamed_relation)
    @test !SS._has_free_surface_variables(dependent_relation)
    relation_atom = dependent_relation.body.body
    @test relation_atom.relation.left_set == BoundVariableTerm(1, SetKind)
    @test relation_atom.relation.right_set == BoundVariableTerm(1, SetKind)
    @test relation_atom.left_qualification.set == BoundVariableTerm(1, SetKind)
    @test relation_atom.relation.left_kind === ObjectKind
    @test relation_atom.relation.right_kind === ObjectKind

    dependent_PX_parameter = ParameterTerm("dependent_PX_parameter", SetKind)
    dependent_X = DeclaredConstantTerm("dependent_mixed_X", SetKind)
    dependent_mixed_relation = formal_relation("dependent-mixed-relation",
        dependent_PX_parameter, dependent_X;
        left_kind=SetKind, right_kind=ObjectKind)
    mixed_formula = forall_in(dependent_PX_parameter; kind=SetKind) do set_value
        forall_in(dependent_X; kind=ObjectKind) do point
            relation_formula(dependent_mixed_relation, set_value, point)
        end
    end
    substituted_relation = substitute_parameter(mixed_formula, dependent_PX_parameter,
        DeclaredConstantTerm("dependent_PX_replacement", SetKind))
    substituted_relation_atom = substituted_relation.body.body
    @test substituted_relation_atom.relation.left_set ==
        DeclaredConstantTerm("dependent_PX_replacement", SetKind)
    @test substituted_relation_atom.relation.left_kind === SetKind
    @test substituted_relation_atom.relation.right_kind === ObjectKind

    shifted = shift_bound_variables(dependent_relation.body.body, 1; cutoff=1)
    @test shifted.left_qualification.element == BoundVariableTerm(0, ObjectKind)
    @test shifted.left_qualification.set == BoundVariableTerm(2, SetKind)
    substituted = substitute_bound(dependent_map.body.body,
        ParameterTerm("replacement-A", SetKind); index=1)
    @test substituted.context == ParameterTerm("replacement-A", SetKind)
    @test substituted.left.map.source_set == ParameterTerm("replacement-A", SetKind)
    @test substituted.left.map.argument_kind === ObjectKind
    @test substituted.left.map.result_kind === ObjectKind
    @test substituted.left.qualification.set == ParameterTerm("replacement-A", SetKind)
end

@testset "portable IR fails closed for foreign nodes" begin
    X = DeclaredConstantTerm("portability_X", SetKind)
    portable = subset_formula(X, X)
    local_term = RuntimeConstantTerm(1)
    local_formula = membership_formula(local_term, X)
    foreign_term = _ForeignFormalTerm(ObjectKind)
    foreign_formula = _ForeignFormalFormula()
    @test portability(portable) === Portable
    @test portability(local_formula) === SessionLocal
    @test portability(foreign_term) === SessionLocal
    @test portability(foreign_formula) === SessionLocal
    @test !is_portable(foreign_term)
    @test !is_portable(foreign_formula)
    @test portability(and_formula(portable, local_formula)) === SessionLocal
end
