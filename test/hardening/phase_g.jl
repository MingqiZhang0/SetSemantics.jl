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
    @test !SetSemantics._is_core_formation_domain(result)
    @test !SetSemantics._is_core_formation_domain(product_set(result, A))
    @test_throws ArgumentError empty_set(result)
    @test_throws ArgumentError empty_set(product_set(result, A))
    @test_throws ArgumentError formal_map("hardening.G.map-result-domain",
        result, A, A)
    @test_throws ArgumentError map_apply_term(set_valued,
        ParameterTerm("hardening.G.set-valued-wrong-domain", ObjectKind);
        context=FormationContext(membership_formula(
            ParameterTerm("hardening.G.set-valued-wrong-domain", ObjectKind), B)))
    @test_throws ArgumentError map_apply_term(set_valued,
        ParameterTerm("hardening.G.set-valued-wrong-kind", SetKind);
        context=FormationContext(membership_formula(
            ParameterTerm("hardening.G.set-valued-wrong-kind", SetKind), A)))

    # Object-valued map applications retain their declared-target formation
    # fact even though SetKind applications are not structural domains.
    object_map = formal_map("hardening.G.object-valued", A, A, E)
    object_value = map_apply_term(object_map, x; context=x_context)
    @test formal_kind(object_value) === ObjectKind
    # BIND-13 contract correction: target membership requires current premises.
    @test isempty(formation_context(object_value).facts)
end

@testset "Phase G preimage-of-union kernel theorem coverage" begin
    theory, Xdecl, Ddecl, Ydecl, _, _, fdecl, _, _, _, _ = _phase_g_theory()
    D = formal_symbol(Ddecl)
    Y = formal_symbol(Ydecl)
    f = formal_symbol(fdecl)

    empty_target = empty_set(Y)
    reflexive_target = comprehension_set(Y) do point, context
        element_equality_formula(Y, point, point; formation_context=context)
    end
    target_union = union_set(Y, empty_target, reflexive_target)
    left = map_preimage_set(f, target_union)
    right = union_set(D, map_preimage_set(f, empty_target),
        map_preimage_set(f, reflexive_target))
    target = set_extensional_equivalence_formula(left, right, D)

    proof = begin_structured_proof(theory, target)
    fix!(proof, :x)
    and_intro!(proof)
    intro!(proof, :forward)
    exact!(proof, :forward)
    intro!(proof, :backward)
    exact!(proof, :backward)
    checked = finish_structured_proof(proof)

    @test checked.target == target
    @test verification_class(checked.artifact) === KernelChecked
    @test is_portable(checked.artifact)
end

@testset "Phase G image-union and relation-associativity kernel theorems" begin
    theory, _, Ddecl, Ydecl, _, _, fdecl, _, _, _, Rdecl = _phase_g_theory()
    D = formal_symbol(Ddecl)
    Y = formal_symbol(Ydecl)
    f = formal_symbol(fdecl)
    R = formal_symbol(Rdecl)

    source_empty = empty_set(D)
    source_reflexive = comprehension_set(D) do point, context
        element_equality_formula(D, point, point; formation_context=context)
    end
    source_union = union_set(D, source_empty, source_reflexive)
    image_left = map_image_set(f, source_union)
    image_right = union_set(Y, map_image_set(f, source_empty),
        map_image_set(f, source_reflexive))
    image_target = set_extensional_equivalence_formula(image_left, image_right, Y)

    image_proof = begin_structured_proof(theory, image_target)
    fix!(image_proof, :y)
    and_intro!(image_proof)
    intro!(image_proof, :image_of_union)
    exists_cases!(image_proof, :image_of_union; eigen_name=:x,
        membership_name=:x_member, body_name=:image_body)
    x = last(current_goal(image_proof).eigenvariables).second
    and_elim_left!(image_proof, :source_case, :image_body)
    and_elim_right!(image_proof, :image_equality, :image_body)
    cases!(image_proof, :source_case; left_name=:empty_case,
        right_name=:reflexive_case)
    or_left!(image_proof)
    exists_intro!(image_proof, x)
    and_intro!(image_proof)
    exact!(image_proof, :empty_case)
    exact!(image_proof, :image_equality)
    or_right!(image_proof)
    exists_intro!(image_proof, x)
    and_intro!(image_proof)
    exact!(image_proof, :reflexive_case)
    exact!(image_proof, :image_equality)

    intro!(image_proof, :union_of_images)
    cases!(image_proof, :union_of_images; left_name=:empty_image,
        right_name=:reflexive_image)
    exists_cases!(image_proof, :empty_image; eigen_name=:x_empty,
        membership_name=:x_empty_member, body_name=:empty_body)
    x_empty = last(current_goal(image_proof).eigenvariables).second
    and_elim_left!(image_proof, :empty_member, :empty_body)
    and_elim_right!(image_proof, :empty_equality, :empty_body)
    exists_intro!(image_proof, x_empty)
    and_intro!(image_proof)
    or_left!(image_proof)
    exact!(image_proof, :empty_member)
    exact!(image_proof, :empty_equality)
    exists_cases!(image_proof, :reflexive_image; eigen_name=:x_reflexive,
        membership_name=:x_reflexive_member, body_name=:reflexive_body)
    x_reflexive = last(current_goal(image_proof).eigenvariables).second
    and_elim_left!(image_proof, :reflexive_member, :reflexive_body)
    and_elim_right!(image_proof, :reflexive_equality, :reflexive_body)
    exists_intro!(image_proof, x_reflexive)
    and_intro!(image_proof)
    or_right!(image_proof)
    exact!(image_proof, :reflexive_member)
    exact!(image_proof, :reflexive_equality)
    checked_image = finish_structured_proof(image_proof)

    left_associated = compose_relations(R, compose_relations(R, R))
    right_associated = compose_relations(compose_relations(R, R), R)
    association_target = relation_extensional_equivalence_formula(
        left_associated, right_associated)
    association = begin_structured_proof(theory, association_target)
    fix!(association, :x)
    fix!(association, :z)
    and_intro!(association)
    intro!(association, :left_composite)
    exists_cases!(association, :left_composite; eigen_name=:b,
        membership_name=:b_member, body_name=:outer_left)
    b = last(current_goal(association).eigenvariables).second
    and_elim_left!(association, :inner_left, :outer_left)
    and_elim_right!(association, :rightmost_relation, :outer_left)
    exists_cases!(association, :inner_left; eigen_name=:a,
        membership_name=:a_member, body_name=:inner_body)
    a = last(current_goal(association).eigenvariables).second
    and_elim_left!(association, :first_relation, :inner_body)
    and_elim_right!(association, :second_relation, :inner_body)
    exists_intro!(association, a)
    and_intro!(association)
    exact!(association, :first_relation)
    exists_intro!(association, b)
    and_intro!(association)
    exact!(association, :second_relation)
    exact!(association, :rightmost_relation)

    intro!(association, :right_composite)
    exists_cases!(association, :right_composite; eigen_name=:a2,
        membership_name=:a2_member, body_name=:outer_right)
    a2 = last(current_goal(association).eigenvariables).second
    and_elim_left!(association, :first_relation_right, :outer_right)
    and_elim_right!(association, :inner_right, :outer_right)
    exists_cases!(association, :inner_right; eigen_name=:b2,
        membership_name=:b2_member, body_name=:inner_body_right)
    b2 = last(current_goal(association).eigenvariables).second
    and_elim_left!(association, :second_relation_right, :inner_body_right)
    and_elim_right!(association, :third_relation_right, :inner_body_right)
    exists_intro!(association, b2)
    and_intro!(association)
    exists_intro!(association, a2)
    and_intro!(association)
    exact!(association, :first_relation_right)
    exact!(association, :second_relation_right)
    exact!(association, :third_relation_right)
    checked_association = finish_structured_proof(association)

    @test checked_image.target == image_target
    @test verification_class(checked_image.artifact) === KernelChecked
    @test is_portable(checked_image.artifact)
    @test checked_association.target == association_target
    @test verification_class(checked_association.artifact) === KernelChecked
    @test is_portable(checked_association.artifact)
end

@testset "Phase G heterogeneous map and relation scenario matrix" begin
    A = ParameterTerm("hardening.G.matrix-A", SetKind)
    B = ParameterTerm("hardening.G.matrix-B", SetKind)
    C = ParameterTerm("hardening.G.matrix-C", SetKind)
    D = ParameterTerm("hardening.G.matrix-D", SetKind)
    E = ParameterTerm("hardening.G.matrix-E", SetKind)

    f = formal_total_map("hardening.G.matrix-f", A, B)
    g = formal_total_map("hardening.G.matrix-g", B, C)
    h = formal_total_map("hardening.G.matrix-h", C, D)
    partial = formal_map("hardening.G.matrix-partial", A, D, B)
    set_result = formal_map("hardening.G.matrix-set-result", A, A, E;
        result_kind=SetKind)
    set_consumer = formal_map("hardening.G.matrix-set-consumer", E, E, A;
        argument_kind=SetKind)
    set_round_trip = compose_maps(set_consumer, set_result)
    set_argument_object = formal_map("hardening.G.matrix-set-argument-object",
        A, B, C; argument_kind=SetKind)
    set_argument_set = formal_map("hardening.G.matrix-set-argument-set",
        A, B, E; argument_kind=SetKind, result_kind=SetKind)
    set_argument_consumer = formal_map(
        "hardening.G.matrix-set-argument-consumer", E, E, D;
        argument_kind=SetKind)
    set_argument_composite = compose_maps(set_argument_consumer,
        set_argument_set)
    product_domain = product_set(A, B)
    map_cases = (
        (identity_map(A), A, A, A, ObjectKind, ObjectKind),
        (f, A, A, B, ObjectKind, ObjectKind),
        (partial, A, D, B, ObjectKind, ObjectKind),
        (compose_maps(g, f), A, A, C, ObjectKind, ObjectKind),
        (compose_maps(h, compose_maps(g, f)), A, A, D, ObjectKind, ObjectKind),
        (set_result, A, A, E, ObjectKind, SetKind),
        (identity_map(E; element_kind=SetKind), E, E, E, SetKind, SetKind),
        (set_round_trip, A, A, A, ObjectKind, ObjectKind),
        (set_argument_object, A, B, C, SetKind, ObjectKind),
        (set_argument_set, A, B, E, SetKind, SetKind),
        (set_argument_composite, A, B, D, SetKind, ObjectKind),
        (identity_map(product_domain), product_domain, product_domain,
            product_domain, ObjectKind, ObjectKind))

    for (map, expected_source, expected_domain, expected_target,
            expected_argument_kind, expected_result_kind) in map_cases
        @test formal_kind(map) === MapKind
        @test map_source(map) == expected_source
        @test map_domain(map) == expected_domain
        @test map_target(map) == expected_target
        @test map_argument_kind(map) === expected_argument_kind
        @test map_result_kind(map) === expected_result_kind
        @test is_portable(map)
        @test map_extensional_equivalence_formula(map, map) isa ForAllInFormula
        @test map_action_equivalence_formula(map, map) isa ForAllInFormula
        @test map_injective_formula(map) isa ForAllInFormula
        @test map_surjective_formula(map) isa ForAllInFormula
        @test map_bijective_formula(map) isa AndFormula
        @test map_domain_inclusion_formula(map) isa SubsetFormula
        @test is_portable(map_bijective_formula(map))

        graph = map_graph_relation(map)
        @test formal_kind(graph) === RelationKind
        @test relation_left_domain(graph) == expected_domain
        @test relation_right_domain(graph) == expected_target
        @test relation_left_kind(graph) === expected_argument_kind
        @test relation_right_kind(graph) === expected_result_kind
        @test relation_right_unique_formula(graph) isa ForAllInFormula
        @test relation_left_total_formula(graph) isa ForAllInFormula
    end

    R = formal_relation("hardening.G.matrix-R", A, A)
    relation_ab = formal_relation("hardening.G.matrix-relation-AB", A, B)
    relation_bc = formal_relation("hardening.G.matrix-relation-BC", B, C)
    relation_ac = compose_relations(relation_bc, relation_ab)
    converse = converse_relation(R)
    double_converse = converse_relation(converse)
    relation_composite = compose_relations(R, R)
    subset_a = empty_set(A)
    subset_b = comprehension_set(A) do point, context
        element_equality_formula(A, point, point; formation_context=context)
    end
    restricted = restrict_relation(R, subset_a, subset_b)
    graph_identity = map_graph_relation(identity_map(A))
    asymmetric_converse = converse_relation(relation_ab)
    asymmetric_double_converse = converse_relation(asymmetric_converse)
    set_object_relation = formal_relation(
        "hardening.G.matrix-set-object-relation", E, D;
        left_kind=SetKind, right_kind=ObjectKind)
    relation_cases = (
        (identity_relation(A), A, A, ObjectKind, ObjectKind),
        (R, A, A, ObjectKind, ObjectKind),
        (relation_ab, A, B, ObjectKind, ObjectKind),
        (relation_bc, B, C, ObjectKind, ObjectKind),
        (relation_ac, A, C, ObjectKind, ObjectKind),
        (converse, A, A, ObjectKind, ObjectKind),
        (double_converse, A, A, ObjectKind, ObjectKind),
        (asymmetric_converse, B, A, ObjectKind, ObjectKind),
        (asymmetric_double_converse, A, B, ObjectKind, ObjectKind),
        (relation_composite, A, A, ObjectKind, ObjectKind),
        (restricted, A, A, ObjectKind, ObjectKind),
        (graph_identity, A, A, ObjectKind, ObjectKind),
        (set_object_relation, E, D, SetKind, ObjectKind))

    for (relation, expected_left, expected_right, expected_left_kind,
            expected_right_kind) in relation_cases
        @test formal_kind(relation) === RelationKind
        @test relation_left_domain(relation) == expected_left
        @test relation_right_domain(relation) == expected_right
        @test relation_left_kind(relation) === expected_left_kind
        @test relation_right_kind(relation) === expected_right_kind
        @test is_portable(relation)
        @test relation_extensional_equivalence_formula(relation, relation) isa
            ForAllInFormula
        x = ParameterTerm("hardening.G.matrix-x-$(length(string(relation)))",
            expected_left_kind)
        y = ParameterTerm("hardening.G.matrix-y-$(length(string(relation)))",
            expected_right_kind)
        relation_context = FormationContext(membership_formula(x, expected_left),
            membership_formula(y, expected_right))
        @test relation_holds_formula(relation, x, y;
            context=relation_context) isa FormalFormula
        if expected_left == expected_right && expected_left_kind === expected_right_kind
            @test relation_reflexive_formula(relation) isa ForAllInFormula
            @test relation_symmetric_formula(relation) isa ForAllInFormula
            @test relation_transitive_formula(relation) isa ForAllInFormula
            @test relation_antisymmetric_formula(relation) isa ForAllInFormula
            @test equivalence_relation_formula(relation) isa AndFormula
        else
            @test_throws ArgumentError relation_reflexive_formula(relation)
            @test_throws ArgumentError relation_symmetric_formula(relation)
            @test_throws ArgumentError equivalence_relation_formula(relation)
        end
        @test relation_right_unique_formula(relation) isa ForAllInFormula
        @test relation_left_total_formula(relation) isa ForAllInFormula
        @test relation_domain_set(relation) isa ComprehensionSetTerm
        @test relation_range_set(relation) isa ComprehensionSetTerm
    end

    alternative_source = formal_map("hardening.G.matrix-alternative-source",
        B, D, B)
    @test map_action_equivalence_formula(partial, alternative_source) isa
        ForAllInFormula
    @test_throws ArgumentError map_extensional_equivalence_formula(
        partial, alternative_source)
    @test_throws ArgumentError map_action_equivalence_formula(partial,
        formal_map("hardening.G.matrix-other-domain", A, A, B))
    @test_throws ArgumentError map_action_equivalence_formula(partial,
        formal_map("hardening.G.matrix-other-target", A, D, C))
    @test_throws ArgumentError map_action_equivalence_formula(partial,
        formal_map("hardening.G.matrix-other-result-kind", A, D, B;
            result_kind=SetKind))
    @test map_extensional_equivalence_formula(f, f) isa ForAllInFormula
    @test map_extensional_equivalence_formula(
        compose_maps(identity_map(B), f), f) isa ForAllInFormula
    @test map_extensional_equivalence_formula(
        compose_maps(f, identity_map(A)), f) isa ForAllInFormula
    @test map_action_equivalence_formula(
        compose_maps(partial, identity_map(D)), partial) isa ForAllInFormula
    @test_throws ArgumentError map_extensional_equivalence_formula(
        compose_maps(partial, identity_map(D)), partial)
    @test_throws ArgumentError compose_maps(formal_map(
        "hardening.G.matrix-wrong-compose-domain", B, C, D), f)
    @test_throws ArgumentError compose_maps(formal_map(
        "hardening.G.matrix-wrong-compose-kind", B, B, D;
            argument_kind=SetKind), f)

    S = formal_relation("hardening.G.matrix-S", B, B)
    @test formal_kind(compose_relations(S, formal_relation(
        "hardening.G.matrix-R-AB", A, B))) === RelationKind
    @test relation_left_domain(converse_relation(R)) == A
    @test relation_right_domain(converse_relation(R)) == A
    @test relation_left_domain(double_converse) == A
    @test relation_right_domain(double_converse) == A
    @test_throws ArgumentError compose_relations(S, R)
    @test_throws ArgumentError compose_relations(formal_relation(
        "hardening.G.matrix-wrong-relation-kind", B, C;
            left_kind=SetKind), formal_relation("hardening.G.matrix-R-AB2", A, B))
    @test relation_left_domain(restricted) == A
    @test relation_right_domain(restricted) == A
    @test is_portable(restricted)
    restricted_x = ParameterTerm("hardening.G.matrix-restricted-x", ObjectKind)
    restricted_y = ParameterTerm("hardening.G.matrix-restricted-y", ObjectKind)
    restricted_context = FormationContext(membership_formula(restricted_x, A),
        membership_formula(restricted_y, A))
    @test is_portable(relation_holds_formula(restricted, restricted_x,
        restricted_y; context=restricted_context))
end

include("final_integration.jl")
include("bind14_contextual_reduction.jl")
