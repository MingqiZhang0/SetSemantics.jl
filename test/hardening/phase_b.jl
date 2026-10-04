@testset "Phase B hardening: exact setoid and formation boundaries" begin
    sets = ntuple(i -> DeclaredConstantTerm("hardening.B.X$(i)", SetKind), 8)
    source, d1, d2, target, left_factor, right_factor, other, set_elements = sets
    points = ntuple(i -> ParameterTerm("hardening.B.x$(i)", ObjectKind), 8)
    x1, x2, x3, x4, x5, x6, x7, x8 = points

    map_cases = (
        (formal_map("hardening.B.f1", source, d1, target), x1,
            FormationContext(membership_formula(x1, d1)),
            membership_formula(x1, source)),
        (formal_map("hardening.B.f2", d1, d2, other), x2,
            FormationContext(membership_formula(x2, d2)),
            membership_formula(x2, d1)),
        (formal_map("hardening.B.f3", other, target, source), x3,
            FormationContext(membership_formula(x3, target)),
            membership_formula(x3, other)),
        (formal_total_map("hardening.B.f4", left_factor, right_factor), x4,
            FormationContext(membership_formula(x4, left_factor)),
            membership_formula(x4, right_factor)),
        (formal_map("hardening.B.f5", source, other, target), x5,
            FormationContext(membership_formula(x5, other)),
            membership_formula(x5, target)),
        (formal_map("hardening.B.f6", d2, source, left_factor), x6,
            FormationContext(membership_formula(x6, source)),
            membership_formula(x6, d2)))
    for (map, point, good_context, wrong_fact) in map_cases
        application = apply_term(map, point; context=good_context)
        @test application isa MapApplicationTerm
        @test application.qualification == first(good_context.facts)
        # BIND-13 contract correction: syntax has no permanent conclusion.
        @test isempty(formation_context(application).facts)
        @test_throws ArgumentError apply_term(map, point;
            context=FormationContext(wrong_fact))
    end

    set_valued_map = formal_total_map("hardening.B.set-valued", source,
        set_elements; argument_kind=ObjectKind, result_kind=SetKind)
    for point in (x1, x2, x3, x4)
        application = apply_term(set_valued_map, point;
            context=FormationContext(membership_formula(point, source)))
        @test formal_kind(application) === SetKind
        @test membership_formula(application, set_elements) isa MembershipFormula
        # BIND-13 applies equally to SetKind results.
        @test isempty(formation_context(application).facts)
    end
    @test_throws ArgumentError apply_term(set_valued_map, set_elements;
        context=FormationContext(membership_formula(set_elements, source)))
    @test_throws ArgumentError apply_term(set_valued_map, x1;
        context=FormationContext(membership_formula(x1, target)))

    equality_cases = (
        (left_factor, x1, x2), (right_factor, x3, x4),
        (other, x5, x6), (target, x7, x8),
        (source, x1, x8), (d2, x2, x7))
    for (ambient, left, right) in equality_cases
        left_fact, right_fact = membership_formula(left, ambient),
            membership_formula(right, ambient)
        context = FormationContext(left_fact, right_fact)
        equality = element_equality_formula(ambient, left, right;
            formation_context=context)
        @test equality isa ElementEqualityFormula
        @test equality.left_qualification == left_fact
        @test equality.right_qualification == right_fact
        @test canonicalize(equality; context) == equality
        @test_throws ArgumentError element_equality_formula(ambient, left,
            right; formation_context=FormationContext(left_fact))
    end
    xy_context = FormationContext(membership_formula(x1, source),
        membership_formula(x2, source), membership_formula(x1, target),
        membership_formula(x2, target))
    equality_in_source = element_equality_formula(source, x1, x2;
        formation_context=xy_context)
    equality_in_target = element_equality_formula(target, x1, x2;
        formation_context=xy_context)
    @test equality_in_source != equality_in_target
    @test semantic_digest(equality_in_source) != semantic_digest(equality_in_target)
    @test equality_in_source.left_qualification.set == source
    @test equality_in_source.right_qualification.set == source
    @test equality_in_target.left_qualification.set == target
    @test equality_in_target.right_qualification.set == target
    @test_throws ArgumentError element_equality_formula(source, x1, x2;
        formation_context=FormationContext(membership_formula(x1, target),
            membership_formula(x2, source)))
    @test_throws ArgumentError element_equality_formula(source, x1, x2;
        formation_context=FormationContext(membership_formula(x1, source),
            membership_formula(x2, target)))

    pair_cases = (
        (left_factor, right_factor, x1, x2),
        (other, target, x3, x4),
        (source, d1, x5, x6),
        (d2, set_elements, x7, x8),
        (target, left_factor, x2, x5),
        (right_factor, source, x4, x7))
    for (left_set, right_set, left, right) in pair_cases
        product = product_set(left_set, right_set)
        context = FormationContext(membership_formula(left, left_set),
            membership_formula(right, right_set))
        pair = pair_term(product, left, right; context)
        @test pair isa PairTerm
        @test pair.product == product
        @test pair.first_qualification == membership_formula(left, left_set)
        @test pair.second_qualification == membership_formula(right, right_set)
        # BIND-13: component premises must be current when used.
        @test isempty(formation_context(pair).facts)
        @test canonicalize(pair; context) == pair
    end
    for (left_set, right_set, left, right) in pair_cases
        product = product_set(left_set, right_set)
        swapped_context = FormationContext(membership_formula(left, right_set),
            membership_formula(right, left_set))
        @test_throws ArgumentError pair_term(product, left, right;
            context=swapped_context)
    end
    @test_throws ArgumentError pair_term(product_set(left_factor, right_factor),
        x1, x2; context=FormationContext(membership_formula(x1, left_factor)))
    @test_throws MethodError PairTerm(product_set(left_factor, right_factor),
        set_elements, x2, membership_formula(set_elements, left_factor),
        membership_formula(x2, right_factor))

    relation_cases = (
        (formal_relation("hardening.B.R1", source, d1), x1, x2, source, d1),
        (formal_relation("hardening.B.R2", d1, other), x3, x4, d1, other),
        (formal_relation("hardening.B.R3", target, source), x5, x6, target, source),
        (formal_relation("hardening.B.R4", right_factor, d2), x7, x8,
            right_factor, d2))
    for (relation, left, right, left_set, right_set) in relation_cases
        context = FormationContext(membership_formula(left, left_set),
            membership_formula(right, right_set))
        atom = relation_formula(relation, left, right; formation_context=context)
        @test atom isa RelationFormula
        @test atom.left_qualification == first(context.facts)
        @test atom.right_qualification == last(context.facts)
        @test canonicalize(atom; context) == atom
        @test_throws ArgumentError relation_formula(relation, right, left;
            formation_context=context)
        @test_throws ArgumentError relation_formula(relation, left, right;
            formation_context=FormationContext(membership_formula(left,
                right_set), membership_formula(right, left_set)))
    end

    semantic_subset = comprehension_set(source) do value, local_context
        @test length(local_context.facts) == 1
        membership_formula(value, left_factor)
    end
    subset_map = formal_map("hardening.B.semantic-subset-map", source,
        source, target)
    @test semantic_subset isa FormalTerm
    @test !SS._is_core_formation_domain(semantic_subset)
    @test_throws ArgumentError formal_map("hardening.B.bad-subset-signature",
        source, semantic_subset, target)
    @test_throws ArgumentError apply_term(subset_map, x1;
        context=FormationContext(membership_formula(x1, semantic_subset)))
    @test_throws ArgumentError extend_formation_context(FormationContext(),
        subset_formula(source, target))
    @test_throws ArgumentError FormationContext(subset_formula(source, target))

    original_context = FormationContext(membership_formula(x1, source))
    extended_context = extend_formation_context(original_context,
        membership_formula(x1, target))
    @test length(original_context.facts) == 1
    @test length(extended_context.facts) == 2
    @test original_context.facts[1].set == source
    @test extended_context.facts[2].set == target
    @test apply_term(subset_map, x1; context=original_context) isa MapApplicationTerm
    @test apply_term(subset_map, x1; context=extended_context) isa MapApplicationTerm

    nested = forall_in(source; name=:outer) do outer, outer_context
        inner_map = formal_map("hardening.B.nested", source, source, target)
        @test length(outer_context.facts) == 1
        forall_in(source; name=:inner) do inner, inner_context
            @test length(inner_context.facts) == 1
            and_formula(membership_formula(apply_term(inner_map, outer;
                context=outer_context), target),
                membership_formula(apply_term(inner_map, inner;
                    context=inner_context), target))
        end
    end
    @test is_closed(nested)
    @test is_portable(nested)
    @test nested == forall_in(source; name=:renamed_outer) do outer, outer_context
        inner_map = formal_map("hardening.B.nested", source, source, target)
        forall_in(source; name=:renamed_inner) do inner, inner_context
            and_formula(membership_formula(apply_term(inner_map, outer;
                context=outer_context), target),
                membership_formula(apply_term(inner_map, inner;
                    context=inner_context), target))
        end
    end
    @test !is_closed(forall_in(source; name=:unqualified) do _
        membership_formula(x1, source)
    end)
end
