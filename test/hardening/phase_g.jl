@testset "Phase G deterministic signature, calculus, and theorem-target hardening" begin
    map_digests = SemanticDigest[]
    relation_digests = SemanticDigest[]

    for index in 1:36
        source = DeclaredConstantTerm("hardening.G.source.$index", SetKind)
        domain = DeclaredConstantTerm("hardening.G.domain.$index", SetKind)
        middle = DeclaredConstantTerm("hardening.G.middle.$index", SetKind)
        target = DeclaredConstantTerm("hardening.G.target.$index", SetKind)
        foreign_middle = DeclaredConstantTerm(
            "hardening.G.foreign-middle.$index", SetKind)
        before = formal_map("hardening.G.before.$index", source, domain, middle)
        after = formal_map("hardening.G.after.$index", middle, middle, target)
        composite = compose_maps(after, before)
        clone = compose_maps(after, before)
        push!(map_digests, semantic_digest(composite))

        @test formal_kind(composite) === MapKind
        @test map_source(composite) == source
        @test map_domain(composite) == domain
        @test map_target(composite) == target
        @test map_argument_kind(composite) === ObjectKind
        @test map_result_kind(composite) === ObjectKind
        @test is_portable(composite)
        @test semantic_digest(composite) == semantic_digest(clone)
        @test compose_maps(after, before) == composite
        @test_throws ArgumentError compose_maps(formal_map(
            "hardening.G.bad-after.$index", middle, foreign_middle, target), before)
        @test_throws ArgumentError compose_maps(formal_map(
            "hardening.G.bad-kind-after.$index", middle, middle, target;
            argument_kind=SetKind), before)

        graph = map_graph_relation(composite)
        @test formal_kind(graph) === RelationKind
        @test relation_left_domain(graph) == domain
        @test relation_right_domain(graph) == target
        @test relation_right_unique_formula(graph) isa ForAllInFormula
        @test relation_left_total_formula(graph) isa ForAllInFormula

        alternative_source = DeclaredConstantTerm(
            "hardening.G.alternative-source.$index", SetKind)
        alternative = formal_map("hardening.G.alternative.$index",
            alternative_source, domain, target)
        @test map_action_equivalence_formula(composite, alternative) isa
            ForAllInFormula
        @test_throws ArgumentError map_extensional_equivalence_formula(
            composite, alternative)

        relation_before = formal_relation("hardening.G.relation-before.$index",
            source, middle)
        relation_after = formal_relation("hardening.G.relation-after.$index",
            middle, target)
        relation_composite = compose_relations(relation_after, relation_before)
        relation_clone = compose_relations(relation_after, relation_before)
        push!(relation_digests, semantic_digest(relation_composite))
        @test formal_kind(relation_composite) === RelationKind
        @test relation_left_domain(relation_composite) == source
        @test relation_right_domain(relation_composite) == target
        @test semantic_digest(relation_composite) == semantic_digest(relation_clone)
        @test relation_extensional_equivalence_formula(relation_composite,
            relation_clone) isa ForAllInFormula
        @test relation_left_domain(converse_relation(relation_composite)) == target
        @test relation_right_domain(converse_relation(relation_composite)) == source
        @test_throws ArgumentError compose_relations(formal_relation(
            "hardening.G.bad-relation-after.$index", foreign_middle, target),
            relation_before)
        @test_throws ArgumentError compose_relations(formal_relation(
            "hardening.G.bad-relation-kind.$index", middle, target;
            left_kind=SetKind), relation_before)
    end
    @test length(unique(map_digests)) == 36
    @test length(unique(relation_digests)) == 36

    # Exact existing-language theorem targets for the historical G candidates.
    A = DeclaredConstantTerm("hardening.G.seed-A", SetKind)
    B = DeclaredConstantTerm("hardening.G.seed-B", SetKind)
    C = DeclaredConstantTerm("hardening.G.seed-C", SetKind)
    D = DeclaredConstantTerm("hardening.G.seed-D", SetKind)
    E = DeclaredConstantTerm("hardening.G.seed-E", SetKind)
    f = formal_total_map("hardening.G.seed-f", A, B)
    g = formal_total_map("hardening.G.seed-g", B, C)
    h = formal_total_map("hardening.G.seed-h", C, D)
    R = formal_relation("hardening.G.seed-R", A, B)
    S = formal_relation("hardening.G.seed-S", B, C)
    T = formal_relation("hardening.G.seed-T", C, D)
    relation_left = compose_relations(T, compose_relations(S, R))
    relation_right = compose_relations(compose_relations(T, S), R)
    relation_associativity = relation_extensional_equivalence_formula(
        relation_left, relation_right)
    @test relation_associativity isa ForAllInFormula
    @test is_portable(relation_associativity)
    @test semantic_digest(relation_left) != semantic_digest(relation_right)

    source_a = empty_set(A)
    source_b = comprehension_set(A) do point, local_context
        element_equality_formula(A, point, point;
            formation_context=local_context)
    end
    target_a = empty_set(B)
    target_b = comprehension_set(B) do point, local_context
        element_equality_formula(B, point, point;
            formation_context=local_context)
    end
    target_union = union_set(B, target_a, target_b)
    preimage_union_lhs = map_preimage_set(f, target_union)
    preimage_union_rhs = union_set(A, map_preimage_set(f, target_a),
        map_preimage_set(f, target_b))
    preimage_union_law = set_extensional_equivalence_formula(
        preimage_union_lhs, preimage_union_rhs, A)
    @test preimage_union_law isa ForAllInFormula
    @test is_portable(preimage_union_law)
    @test preimage_union_lhs isa ComprehensionSetTerm
    @test preimage_union_rhs isa UnionSetTerm

    image_union_lhs = map_image_set(f, union_set(A, source_a, source_b))
    image_union_rhs = union_set(B, map_image_set(f, source_a),
        map_image_set(f, source_b))
    image_union_law = set_extensional_equivalence_formula(
        image_union_lhs, image_union_rhs, B)
    @test image_union_law isa ForAllInFormula
    @test is_portable(image_union_law)
    @test image_union_lhs isa ComprehensionSetTerm
    @test image_union_rhs isa UnionSetTerm

    surjective_composition = ImpliesFormula(
        and_formula(map_surjective_formula(f), map_surjective_formula(g)),
        map_surjective_formula(compose_maps(g, f)))
    @test surjective_composition isa ImpliesFormula
    @test surjective_composition.antecedent isa AndFormula
    @test surjective_composition.consequent isa ForAllInFormula
    @test is_portable(surjective_composition)

    exact_graph = map_graph_relation(f)
    @test relation_right_unique_formula(exact_graph) isa ForAllInFormula
    @test relation_left_total_formula(exact_graph) isa ForAllInFormula
    @test relation_right_domain(exact_graph) == B
    partial = formal_map("hardening.G.partial", A, B, C)
    partial_identity = compose_maps(partial, identity_map(B))
    action_right_identity = map_action_equivalence_formula(partial_identity, partial)
    @test action_right_identity isa ForAllInFormula
    @test_throws ArgumentError map_extensional_equivalence_formula(
        partial_identity, partial)

    source_relation = formal_relation("hardening.G.seed-source-equivalence", A, A)
    target_relation = formal_relation("hardening.G.seed-target-equivalence", B, B)
    source_equivalence = equivalence_relation_formula(source_relation)
    target_equivalence = equivalence_relation_formula(target_relation)
    descent = quotient_descent_requirements_formula(f, source_relation,
        target_relation)
    @test source_equivalence isa AndFormula
    @test target_equivalence isa AndFormula
    @test descent isa AndFormula
    @test descent.right.right == map_relation_respectfulness_formula(f,
        source_relation, target_relation)
    @test is_portable(descent)
    @test_throws ArgumentError quotient_descent_requirements_formula(g,
        source_relation, target_relation)

    # Set-valued map results keep their exact signature and qualification.
    set_valued = formal_map("hardening.G.set-valued", A, A, E;
        argument_kind=ObjectKind, result_kind=SetKind)
    x = ParameterTerm("hardening.G.set-valued-x", ObjectKind)
    x_context = FormationContext(membership_formula(x, A))
    result = map_apply_term(set_valued, x; context=x_context)
    @test formal_kind(result) === SetKind
    @test result.qualification == membership_formula(x, A)
    @test map_target(set_valued) == E
    @test_throws ArgumentError map_apply_term(set_valued,
        ParameterTerm("hardening.G.set-valued-wrong-domain", ObjectKind);
        context=FormationContext(membership_formula(
            ParameterTerm("hardening.G.set-valued-wrong-domain", ObjectKind), B)))
    @test_throws ArgumentError map_apply_term(set_valued,
        ParameterTerm("hardening.G.set-valued-wrong-kind", SetKind);
        context=FormationContext(membership_formula(
            ParameterTerm("hardening.G.set-valued-wrong-kind", SetKind), A)))
end
