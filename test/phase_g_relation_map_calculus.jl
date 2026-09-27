using Test
using SetSemantics

const PG = SetSemantics

struct _PhaseGForeignTerm <: FormalTerm end

function unrelated_set()
    return comprehension_set(DeclaredConstantTerm("phase-g-unrelated", SetKind);
            element_kind=ObjectKind) do _, _
        BottomFormula()
    end
end

function _phase_g_identity_subset(ambient)
    return comprehension_set(ambient; element_kind=ObjectKind) do element, context
        element_equality_formula(ambient, element, element;
            formation_context=context)
    end
end

function _phase_g_assumed_obligations(theory, candidate)
    return Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
end

function _phase_g_find_subsequence(haystack::AbstractVector{UInt8},
        needle::AbstractVector{UInt8})
    isempty(needle) && return firstindex(haystack)
    length(needle) <= length(haystack) || return nothing
    last_start = lastindex(haystack) - length(needle) + 1
    for start in firstindex(haystack):last_start
        @views haystack[start:start + length(needle) - 1] == needle && return start
    end
    return nothing
end

function _phase_g_raw_expression(tag::Integer, children::Tuple;
        element_kind=nothing)
    io = IOBuffer()
    PG._wbyte(io, tag)
    for child in children
        PG._wformal(io, child)
    end
    element_kind === nothing || PG._wkind(io, element_kind)
    return take!(io)
end

function _phase_g_theory()
    theory = TheorySnapshot()
    theory, Xdecl = declare_set(theory, "phase-g-theory-X", "X", ObjectKind,
        _phase_g_assumed_obligations(theory,
            set_candidate(theory, "phase-g-theory-X", "X", ObjectKind)))
    theory, Ddecl = declare_set(theory, "phase-g-theory-D", "D", ObjectKind,
        _phase_g_assumed_obligations(theory,
            set_candidate(theory, "phase-g-theory-D", "D", ObjectKind)))
    theory, Ydecl = declare_set(theory, "phase-g-theory-Y", "Y", ObjectKind,
        _phase_g_assumed_obligations(theory,
            set_candidate(theory, "phase-g-theory-Y", "Y", ObjectKind)))
    theory, Zdecl = declare_set(theory, "phase-g-theory-Z", "Z", ObjectKind,
        _phase_g_assumed_obligations(theory,
            set_candidate(theory, "phase-g-theory-Z", "Z", ObjectKind)))
    theory, Wdecl = declare_set(theory, "phase-g-theory-W", "W", ObjectKind,
        _phase_g_assumed_obligations(theory,
            set_candidate(theory, "phase-g-theory-W", "W", ObjectKind)))
    theory, fdecl = declare_map(theory, "phase-g-theory-f", "f", Xdecl, Ddecl,
        Ydecl, _phase_g_assumed_obligations(theory,
            map_candidate(theory, "phase-g-theory-f", "f", Xdecl, Ddecl, Ydecl)))
    theory, udecl = declare_map(theory, "phase-g-theory-u", "u", Ddecl, Ddecl,
        Ydecl, _phase_g_assumed_obligations(theory,
            map_candidate(theory, "phase-g-theory-u", "u", Ddecl, Ddecl, Ydecl)))
    theory, gdecl = declare_map(theory, "phase-g-theory-g", "g", Ydecl, Ydecl,
        Zdecl, _phase_g_assumed_obligations(theory,
            map_candidate(theory, "phase-g-theory-g", "g", Ydecl, Ydecl, Zdecl)))
    theory, hdecl = declare_map(theory, "phase-g-theory-h", "h", Zdecl, Zdecl,
        Wdecl, _phase_g_assumed_obligations(theory,
            map_candidate(theory, "phase-g-theory-h", "h", Zdecl, Zdecl, Wdecl)))
    theory, Rdecl = declare_relation(theory, "phase-g-theory-R", "R", Ddecl,
        Ddecl, _phase_g_assumed_obligations(theory,
            relation_candidate(theory, "phase-g-theory-R", "R", Ddecl, Ddecl)))
    return theory, Xdecl, Ddecl, Ydecl, Zdecl, Wdecl, fdecl, udecl, gdecl,
        hdecl, Rdecl
end

function _phase_g_reflexive_map_proof(theory, target, left_map, right_map,
        domain, target_set, target_declaration, key)
    eigen = ParameterTerm("phase-g-proof-eigen-$key", ObjectKind)
    local_context = FormationContext(membership_formula(eigen, domain))
    left_value = map_apply_term(left_map, eigen; context=local_context)
    right_value = map_apply_term(right_map, eigen; context=local_context)
    @assert semantic_digest(left_value) == semantic_digest(right_value)
    certificate = ProofCertificate((HypothesisNode(1),
        ForAllElimNode(1, left_value), ForAllIntroNode(target, eigen, 2)), 3)
    reflexivity = only(filter(ref -> ref.label == "setoid.reflexivity",
        admission_assumption_refs(theory, target_declaration)))
    return checked_proof(theory, target,
        (AdmissionAssumptionPremise(reflexivity),), certificate)
end

function _phase_g_reflexive_set_equivalence_proof(theory, target, domain, key)
    @assert target isa ForAllInFormula
    eigen = ParameterTerm("phase-g-set-proof-eigen-$key", target.binder_kind)
    point = substitute_bound(target.body, eigen)
    @assert point isa AndFormula
    @assert semantic_digest(point.left.antecedent) ==
        semantic_digest(point.left.consequent)
    @assert semantic_digest(point.right.antecedent) ==
        semantic_digest(point.right.consequent)
    certificate = ProofCertificate((
        HypothesisNode(2),
        ImplicationIntroNode(point.left.antecedent, 1),
        HypothesisNode(2),
        ImplicationIntroNode(point.right.antecedent, 3),
        AndIntroNode(2, 4),
        ForAllIntroNode(target, eigen, 5)), 6)
    return checked_proof(theory, target, (), certificate)
end

function _phase_g_injective_composition_proof(theory, map_f, map_g)
    composite = compose_maps(map_g, map_f)
    assumptions = AndFormula(map_injective_formula(map_f),
        map_injective_formula(map_g))
    conclusion = map_injective_formula(composite)
    target = ImpliesFormula(assumptions, conclusion)
    eigen_x = ParameterTerm("phase-g-injective-x", map_argument_kind(map_f))
    eigen_y = ParameterTerm("phase-g-injective-y", map_argument_kind(map_f))
    inner_target = substitute_bound(conclusion.body, eigen_x)
    point = substitute_bound(inner_target.body, eigen_y)
    @assert point isa ImpliesFormula
    local_context = FormationContext(membership_formula(eigen_x, map_domain(map_f)),
        membership_formula(eigen_y, map_domain(map_f)))
    fx = map_apply_term(map_f, eigen_x; context=local_context)
    fy = map_apply_term(map_f, eigen_y; context=local_context)
    certificate = ProofCertificate((
        HypothesisNode(1),
        AndElimLeftNode(1),
        AndElimRightNode(1),
        HypothesisNode(4),
        ForAllElimNode(3, fx),
        ForAllElimNode(5, fy),
        ImplicationElimNode(6, 4),
        ForAllElimNode(2, eigen_x),
        ForAllElimNode(8, eigen_y),
        ImplicationElimNode(9, 7),
        ImplicationIntroNode(point.antecedent, 10),
        ForAllIntroNode(inner_target, eigen_y, 11),
        ForAllIntroNode(conclusion, eigen_x, 12),
        ImplicationIntroNode(assumptions, 13)), 14)
    return target, checked_proof(theory, target, (), certificate)
end

function _phase_g_respectfulness_composition_proof(theory, map_f, map_g,
        source_relation, middle_relation, target_relation)
    composite = compose_maps(map_g, map_f)
    assumptions = AndFormula(
        map_relation_respectfulness_formula(map_f, source_relation,
            middle_relation),
        map_relation_respectfulness_formula(map_g, middle_relation,
            target_relation))
    conclusion = map_relation_respectfulness_formula(composite,
        source_relation, target_relation)
    target = ImpliesFormula(assumptions, conclusion)
    eigen_x = ParameterTerm("phase-g-respects-x", map_argument_kind(map_f))
    eigen_y = ParameterTerm("phase-g-respects-y", map_argument_kind(map_f))
    inner_target = substitute_bound(conclusion.body, eigen_x)
    point = substitute_bound(inner_target.body, eigen_y)
    @assert point isa ImpliesFormula
    local_context = FormationContext(membership_formula(eigen_x, map_domain(map_f)),
        membership_formula(eigen_y, map_domain(map_f)))
    fx = map_apply_term(map_f, eigen_x; context=local_context)
    fy = map_apply_term(map_f, eigen_y; context=local_context)
    certificate = ProofCertificate((
        HypothesisNode(1),
        AndElimLeftNode(1),
        AndElimRightNode(1),
        HypothesisNode(4),
        ForAllElimNode(2, eigen_x),
        ForAllElimNode(5, eigen_y),
        ImplicationElimNode(6, 4),
        ForAllElimNode(3, fx),
        ForAllElimNode(8, fy),
        ImplicationElimNode(9, 7),
        ImplicationIntroNode(point.antecedent, 10),
        ForAllIntroNode(inner_target, eigen_y, 11),
        ForAllIntroNode(conclusion, eigen_x, 12),
        ImplicationIntroNode(assumptions, 13)), 14)
    return target, checked_proof(theory, target, (), certificate)
end

function _phase_g_self_implication_proof(theory, formula)
    target = ImpliesFormula(formula, formula)
    certificate = ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(formula, 1)), 2)
    return target, checked_proof(theory, target, (), certificate)
end

@testset "Phase G formal relation and map calculus" begin
    X = DeclaredConstantTerm("phase-g-X", SetKind)
    D = DeclaredConstantTerm("phase-g-D", SetKind)
    Y = DeclaredConstantTerm("phase-g-Y", SetKind)
    Z = DeclaredConstantTerm("phase-g-Z", SetKind)
    W = DeclaredConstantTerm("phase-g-W", SetKind)
    X2 = DeclaredConstantTerm("phase-g-X2", SetKind)
    x = ParameterTerm("phase-g-x", ObjectKind)
    y = ParameterTerm("phase-g-y", ObjectKind)
    xD = FormationContext(membership_formula(x, D))
    yY = FormationContext(membership_formula(y, Y))

    f = formal_map("phase-g-f", X, D, Y)
    g = formal_map("phase-g-g", Y, Y, Z)
    h = formal_map("phase-g-h", Z, Z, W)
    bad_middle = formal_map("phase-g-bad-middle", Z, Z, W)
    wrong_kind = formal_map("phase-g-wrong-kind", Y, Y, Z;
        argument_kind=SetKind, result_kind=ObjectKind)
    gf = compose_maps(g, f)
    ghf = compose_maps(h, gf)

    @testset "map signatures, application, and properties" begin
        idD = identity_map(D)
        idY = identity_map(Y)
        @test (@inferred formal_kind(idD)) === MapKind
        @test (@inferred FormalTerm map_domain(idD)) == D
        @test (@inferred FormalTerm relation_left_domain(identity_relation(D))) == D
        @test formal_kind(idD) === MapKind
        @test map_source(idD) == D
        @test map_domain(idD) == D
        @test map_target(idD) == D
        @test map_argument_kind(idD) === ObjectKind
        @test map_result_kind(idD) === ObjectKind
        @test map_apply_term(idD, x; context=xD) == x
        @test_throws ArgumentError map_apply_term(idD, x)
        @test_throws ArgumentError identity_map(empty_set(D))
        @test_throws ArgumentError identity_map(D; element_kind=FormulaKind)

        @test map_source(f) == X
        @test map_domain(f) == D
        @test map_target(f) == Y
        @test map_domain_inclusion_formula(f) == subset_formula(D, X)
        @test formal_kind(gf) === MapKind
        @test map_source(gf) == X
        @test map_domain(gf) == D
        @test map_target(gf) == Z
        @test_throws ArgumentError compose_maps(bad_middle, f)
        @test_throws ArgumentError compose_maps(wrong_kind, f)
        @test_throws ArgumentError compose_maps(g, formal_map(
            "phase-g-semantic-domain", X, empty_set(X), Y))

        @test map_apply_term(compose_maps(idY, f), x; context=xD) isa MapApplicationTerm
        composite_value = map_apply_term(gf, x; context=xD)
        @test composite_value isa MapApplicationTerm
        @test composite_value.map == g
        @test composite_value.argument isa MapApplicationTerm
        @test PG._validate_canonical_formations(composite_value, xD) === composite_value
        @test semantic_digest(compose_maps(idY, f)) != semantic_digest(f)
        identity_law = map_extensional_equivalence_formula(compose_maps(idY, f), f)
        @test identity_law isa ForAllInFormula
        @test PG._validate_canonical_formations(identity_law, nothing) === identity_law
        @test_throws ArgumentError map_extensional_equivalence_formula(f, g)

        respectful = map_respectfulness_formula(f)
        injective = map_injective_formula(f)
        surjective = map_surjective_formula(f)
        bijective = map_bijective_formula(f)
        @test respectful isa ForAllInFormula
        @test respectful.body isa ForAllInFormula
        @test respectful.body.body isa ImpliesFormula
        @test injective isa ForAllInFormula
        @test injective.body isa ForAllInFormula
        @test injective.body.body isa ImpliesFormula
        @test surjective isa ForAllInFormula
        @test surjective.body isa ExistsInFormula
        @test bijective isa AndFormula
        @test PG._validate_canonical_formations(respectful, nothing) === respectful
        @test PG._validate_canonical_formations(injective, nothing) === injective
        @test PG._validate_canonical_formations(surjective, nothing) === surjective
        @test PG._validate_canonical_formations(bijective, nothing) === bijective
        @test_throws ArgumentError map_apply_term(f, x;
            context=FormationContext(membership_formula(x, X)))
    end

    @testset "Phase F map image, preimage, range, and fibers" begin
        B = comprehension_set(Y; element_kind=ObjectKind) do _, _
            BottomFormula()
        end
        A = comprehension_set(D; element_kind=ObjectKind) do _, _
            BottomFormula()
        end
        unrelated = comprehension_set(X; element_kind=ObjectKind) do _, _
            BottomFormula()
        end
        pre = map_preimage_set(f, B)
        full_pre = map_preimage_set(f, Y)
        image = map_image_set(f, A)
        range_set = map_range_set(f)
        fiber = map_fiber_set(f, y; context=yY)
        expanded_fiber = map_preimage_set(f,
            singleton_set(Y, y; context=yY); context=yY)
        @test pre isa ComprehensionSetTerm
        @test pre.ambient == D
        @test pre.body isa FormalFormula
        @test full_pre.ambient == D
        @test full_pre.body == ImpliesFormula(BottomFormula(), BottomFormula())
        @test image isa ComprehensionSetTerm
        @test image.ambient == Y
        @test image.body isa ExistsInFormula
        @test range_set.ambient == Y
        @test fiber.ambient == D
        @test semantic_digest(fiber) == semantic_digest(expanded_fiber)
        @test_throws ArgumentError map_preimage_set(f, unrelated)
        @test_throws ArgumentError map_image_set(f, unrelated)
        @test_throws ArgumentError map_fiber_set(f, y)
        @test_throws ArgumentError map_fiber_set(f,
            ParameterTerm("phase-g-wrong-kind-fiber", SetKind);
            context=FormationContext(membership_formula(
                ParameterTerm("phase-g-wrong-kind-fiber", SetKind), Y)))
        @test !PG._is_core_formation_domain(pre)
        @test !PG._is_core_formation_domain(image)
    end

    @testset "formal relation algebra and semantic application" begin
        R = formal_relation("phase-g-R", D, D)
        S = formal_relation("phase-g-S", D, Y)
        T = formal_relation("phase-g-T", Y, Y)
        idD = identity_relation(D)
        converse = converse_relation(S)
        SR = compose_relations(converse, S)
        @test formal_kind(idD) === RelationKind
        @test relation_left_domain(idD) == D
        @test relation_right_domain(idD) == D
        @test relation_left_kind(idD) === ObjectKind
        @test relation_right_kind(idD) === ObjectKind
        @test relation_left_domain(converse) == Y
        @test relation_right_domain(converse) == D
        @test relation_left_domain(SR) == D
        @test relation_right_domain(SR) == D
        @test_throws ArgumentError compose_relations(T, R)
        bad_relation_kind = formal_relation("phase-g-bad-relation-kind",
            Y, Z; left_kind=SetKind, right_kind=ObjectKind)
        @test_throws ArgumentError compose_relations(bad_relation_kind, S)
        @test_throws ArgumentError identity_relation(power_set(D))
        @test_throws ArgumentError converse_relation(f)

        atomic = relation_holds_formula(R, x, x; context=xD)
        @test atomic isa RelationFormula
        identity_holds = relation_holds_formula(idD, x, x; context=xD)
        @test identity_holds isa ElementEqualityFormula
        converse_holds = relation_holds_formula(converse, y, x; context=
            FormationContext(membership_formula(y, Y), membership_formula(x, D)))
        @test converse_holds isa RelationFormula
        @test converse_holds.left == x
        @test converse_holds.right == y

        composition_formula = relation_holds_formula(SR, x, x; context=xD)
        @test composition_formula isa ExistsInFormula
        @test composition_formula.domain == Y
        @test composition_formula.body isa AndFormula
        scoped_composition = forall_in(D) do a, actx
            relation_holds_formula(SR, a, a; context=actx)
        end
        @test PG._validate_canonical_formations(scoped_composition, nothing) ===
            scoped_composition

        A = singleton_set(D, x; context=xD)
        B = singleton_set(Y, y; context=yY)
        restricted = restrict_relation(S, A, B)
        @test relation_left_domain(restricted) == D
        @test relation_right_domain(restricted) == Y
        restricted_holds = relation_holds_formula(restricted, x, y;
            context=FormationContext(membership_formula(x, D),
                membership_formula(y, Y)))
        @test restricted_holds isa AndFormula
        @test restricted_holds.left isa ElementEqualityFormula
        @test restricted_holds.right isa AndFormula
        @test restricted_holds.right.left isa ElementEqualityFormula
        @test_throws ArgumentError restrict_relation(S, unrelated_set(), B)

        R2 = formal_relation("phase-g-R2", D, D)
        @test relation_extensional_equivalence_formula(R, R2) isa ForAllInFormula
        @test_throws ArgumentError relation_extensional_equivalence_formula(R, S)
        @test relation_reflexive_formula(R) isa ForAllInFormula
        @test relation_symmetric_formula(R) isa ForAllInFormula
        @test relation_transitive_formula(R) isa ForAllInFormula
        @test relation_antisymmetric_formula(R) isa ForAllInFormula
        equivalence = equivalence_relation_formula(R)
        @test equivalence isa AndFormula
        @test equivalence.right isa AndFormula
        @test relation_right_unique_formula(S) isa ForAllInFormula
        @test relation_left_total_formula(S) isa ForAllInFormula
        @test relation_domain_set(S).ambient == D
        @test relation_range_set(S).ambient == Y
        @test_throws ArgumentError relation_reflexive_formula(S)
        @test PG._validate_canonical_formations(equivalence, nothing) === equivalence
    end

    @testset "map graph and quotient descent criteria" begin
        R = formal_relation("phase-g-domain-relation", D, D)
        S = formal_relation("phase-g-target-relation", Y, Y)
        graph = map_graph_relation(f)
        @test formal_kind(graph) === RelationKind
        @test relation_left_domain(graph) == D
        @test relation_right_domain(graph) == Y
        graph_holds = relation_holds_formula(graph, x, y;
            context=FormationContext(membership_formula(x, D),
                membership_formula(y, Y)))
        @test graph_holds isa ElementEqualityFormula
        @test graph_holds.context == Y
        @test graph_holds.right isa MapApplicationTerm
        @test_throws ArgumentError map_graph_relation(R)

        respects = map_relation_respectfulness_formula(f, R, S)
        descent = quotient_descent_requirements_formula(f, R, S)
        @test respects isa ForAllInFormula
        @test descent isa AndFormula
        @test descent.right isa AndFormula
        @test is_portable(descent)
        @test PG._validate_canonical_formations(respects, nothing) === respects
        @test PG._validate_canonical_formations(descent, nothing) === descent
        @test_throws ArgumentError map_relation_respectfulness_formula(f, S, S)
        @test_throws ArgumentError quotient_descent_requirements_formula(g, R, S)
    end

    @testset "Phase G syntax identity, portability, traversal, and codec" begin
        identity_composition = compose_maps(identity_map(Y), f)
        converse_twice = converse_relation(converse_relation(
            formal_relation("phase-g-portable-R", D, Y)))
        @test semantic_digest(identity_composition) != semantic_digest(f)
        @test semantic_digest(converse_twice) != semantic_digest(
            formal_relation("phase-g-portable-R", D, Y))
        @test is_portable(identity_composition)
        @test is_portable(converse_twice)
        session_local_carrier = RuntimeConstantTerm(:phase_g_runtime, SetKind)
        session_local_identity = identity_map(session_local_carrier)
        @test portability(session_local_identity) === SessionLocal
        @test_throws ArgumentError semantic_digest(session_local_identity)
        session_local_subset = comprehension_set(D; element_kind=ObjectKind) do _, _
            membership_formula(RuntimeConstantTerm(:phase_g_local_element,
                ObjectKind), D)
        end
        session_local_restriction = restrict_relation(
            formal_relation("phase-g-session-local-R", D, D),
            session_local_subset, empty_set(D))
        @test portability(session_local_restriction) === SessionLocal
        @test_throws ArgumentError semantic_digest(session_local_restriction)
        @test declaration_ids(identity_composition) == declaration_ids(f)

        codec_R = formal_relation("phase-g-codec-R", D, Y)
        codec_S = formal_relation("phase-g-codec-S", Y, Z)
        codec_nodes = (
            identity_map(D),
            compose_maps(g, f),
            identity_relation(D),
            converse_relation(codec_R),
            compose_relations(codec_S, codec_R),
            restrict_relation(codec_R, empty_set(D), empty_set(Y)),
            map_graph_relation(f))
        codec_tags = UInt8[31, 32, 33, 34, 35, 36, 37]
        for (node, tag) in zip(codec_nodes, codec_tags)
            encoded = IOBuffer()
            PG._wformal(encoded, node)
            node_bytes = take!(encoded)
            @test node_bytes[1] == tag
            node_reader = PG._reader(node_bytes, ReplayLimits())
            node_copy = PG._rformal(node_reader)
            @test node_reader.position == length(node_bytes) + 1
            @test semantic_digest(node_copy) == semantic_digest(node)
            canonical = IOBuffer()
            PG._wformal(canonical, node_copy)
            @test take!(canonical) == node_bytes
        end
        malformed_g_nodes = (
            _phase_g_raw_expression(31,
                (ParameterTerm("phase-g-not-a-domain", ObjectKind),);
                element_kind=ObjectKind),
            _phase_g_raw_expression(33,
                (ParameterTerm("phase-g-not-a-relation-domain", ObjectKind),);
                element_kind=ObjectKind),
            _phase_g_raw_expression(34, (formal_map("phase-g-not-relation",
                D, D, Y),)),
            _phase_g_raw_expression(32, (formal_map("phase-g-bad-after",
                Z, Z, W), f)),
            _phase_g_raw_expression(35, (codec_S,
                formal_relation("phase-g-bad-before", D, Z))),
            _phase_g_raw_expression(36, (codec_R, empty_set(X), empty_set(Y))),
            _phase_g_raw_expression(37, (codec_R,)))
        for malformed in malformed_g_nodes
            @test_throws Exception PG._rformal(PG._reader(malformed, ReplayLimits()))
        end
        @test (@inferred formal_kind(identity_map(D))) === MapKind
        @test (@inferred formal_kind(compose_maps(g, f))) === MapKind
        @test (@inferred FormalTerm map_domain(identity_map(D))) == D
        @test (@inferred formal_kind(identity_relation(D))) === RelationKind
        @test (@inferred formal_kind(map_graph_relation(f))) === RelationKind
        @test (@inferred portability(identity_map(D))) === Portable

        deep_map = f
        for _ in 1:72
            deep_map = compose_maps(identity_map(Y), deep_map)
        end
        @test semantic_digest(deep_map) isa SemanticDigest
        deep_formula = membership_formula(deep_map, X)
        deep_certificate = ProofCertificate((HypothesisNode(1),), 1)
        @test proof_accepted(check_certificate(deep_certificate;
            context=ProofContext((deep_formula,)), goal=deep_formula))
        deep_bytes = IOBuffer()
        PG._wformal(deep_bytes, deep_map)
        deep_reader = PG._reader(take!(deep_bytes), ReplayLimits())
        @test semantic_digest(PG._rformal(deep_reader)) == semantic_digest(deep_map)

        io = IOBuffer()
        PG._wformal(io, identity_composition)
        bytes = take!(io)
        reader = PG._reader(bytes, ReplayLimits())
        decoded = PG._rformal(reader)
        @test reader.position == length(bytes) + 1
        @test semantic_digest(decoded) == semantic_digest(identity_composition)
        @test PORTABLE_FORMAT_VERSION == 1
        crossed = copy(bytes)
        crossed[1] = UInt8(35)
        @test_throws Exception PG._rformal(PG._reader(crossed, ReplayLimits()))

        term_formula = membership_formula(identity_composition, X)
        hypothesis = ProofCertificate((HypothesisNode(1),), 1)
        @test proof_accepted(check_certificate(hypothesis;
            context=ProofContext((term_formula,)), goal=term_formula))
        @test_throws ArgumentError PG._research_refs(TheorySnapshot(), term_formula)
        ghost_relation = formal_relation("phase-g-ghost-relation", D, D)
        ghost_formula = membership_formula(converse_relation(ghost_relation), X)
        @test_throws ArgumentError PG._research_refs(TheorySnapshot(), ghost_formula)
    end

    @testset "kernel-checked map identity and associativity laws" begin
        theory, Xdecl, Ddecl, Ydecl, Zdecl, Wdecl, fdecl, udecl, gdecl,
            hdecl, Rdecl =
            _phase_g_theory()
        Xsym = formal_symbol(Xdecl)
        Dsym = formal_symbol(Ddecl)
        Ysym = formal_symbol(Ydecl)
        Zsym = formal_symbol(Zdecl)
        Wsym = formal_symbol(Wdecl)
        fsym = formal_symbol(fdecl)
        usym = formal_symbol(udecl)
        gsym = formal_symbol(gdecl)
        hsym = formal_symbol(hdecl)

        left_id = compose_maps(identity_map(Ysym), fsym)
        left_target = map_extensional_equivalence_formula(left_id, fsym)
        left_proof = _phase_g_reflexive_map_proof(theory, left_target, left_id,
            fsym, Dsym, Ysym, Ydecl, "left-id")
        @test verification_class(left_proof) === KernelChecked
        theory, left_theorem = declare_theorem(theory, "phase-g-left-id",
            "Map left identity", left_target, left_proof)
        @test verification_class(left_theorem) === KernelChecked

        right_id = compose_maps(usym, identity_map(Dsym))
        right_target = map_extensional_equivalence_formula(right_id, usym)
        right_proof = _phase_g_reflexive_map_proof(theory, right_target, right_id,
            usym, Dsym, Ysym, Ydecl, "right-id")
        @test verification_class(right_proof) === KernelChecked
        theory, right_theorem = declare_theorem(theory, "phase-g-right-id",
            "Map right identity", right_target, right_proof)
        @test verification_class(right_theorem) === KernelChecked

        left_assoc = compose_maps(hsym, compose_maps(gsym, fsym))
        right_assoc = compose_maps(compose_maps(hsym, gsym), fsym)
        assoc_target = map_extensional_equivalence_formula(left_assoc, right_assoc)
        assoc_proof = _phase_g_reflexive_map_proof(theory, assoc_target,
            left_assoc, right_assoc, Dsym, Wsym, Wdecl, "associativity")
        @test verification_class(assoc_proof) === KernelChecked
        theory, assoc_theorem = declare_theorem(theory, "phase-g-associativity",
            "Map composition associativity", assoc_target, assoc_proof)
        @test verification_class(assoc_theorem) === KernelChecked

        Rsym = formal_symbol(Rdecl)
        converse_twice = converse_relation(converse_relation(Rsym))
        converse_target = relation_extensional_equivalence_formula(converse_twice,
            Rsym)
        px = ParameterTerm("phase-g-converse-x", ObjectKind)
        py = ParameterTerm("phase-g-converse-y", ObjectKind)
        point_context = FormationContext(membership_formula(px, Dsym),
            membership_formula(py, Dsym))
        relation_point = relation_holds_formula(Rsym, px, py;
            context=point_context)
        converse_inner_target = substitute_bound(converse_target.body, px)
        converse_body = substitute_bound(converse_inner_target.body, py)
        converse_certificate = ProofCertificate((
            HypothesisNode(3),
            ImplicationIntroNode(converse_body.left.antecedent, 1),
            HypothesisNode(3),
            ImplicationIntroNode(converse_body.right.antecedent, 3),
            AndIntroNode(2, 4),
            ForAllIntroNode(converse_inner_target, py, 5),
            ForAllIntroNode(converse_target, px, 6)), 7)
        converse_proof = checked_proof(theory, converse_target, (),
            converse_certificate)
        @test verification_class(converse_proof) === KernelChecked
        theory, converse_theorem = declare_theorem(theory,
            "phase-g-converse-involution", "Relation converse involution",
            converse_target, converse_proof)
        @test verification_class(converse_theorem) === KernelChecked

        idD = identity_relation(Dsym)
        identity_composition = compose_relations(idD, idD)
        relation_identity_target = relation_extensional_equivalence_formula(
            identity_composition, idD)
        ix = ParameterTerm("phase-g-rel-id-x", ObjectKind)
        iz = ParameterTerm("phase-g-rel-id-z", ObjectKind)
        middle = ParameterTerm("phase-g-rel-id-middle", ObjectKind)
        id_context = FormationContext(membership_formula(ix, Dsym),
            membership_formula(iz, Dsym))
        composed_point = relation_holds_formula(identity_composition, ix, iz;
            context=id_context)
        identity_inner_target = substitute_bound(relation_identity_target.body, ix)
        id_body = substitute_bound(identity_inner_target.body, iz)
        q_to_p = id_body.left
        p_to_q = id_body.right
        setoid_refs = admission_assumption_refs(theory, Ddecl)
        reflexivity_ref = only(filter(ref -> ref.label == "setoid.reflexivity",
            setoid_refs))
        transitivity_ref = only(filter(ref -> ref.label == "setoid.transitivity",
            setoid_refs))
        relation_identity_certificate = ProofCertificate((
            HypothesisNode(2),
            ForAllElimNode(1, ix),
            ForAllElimNode(2, middle),
            ForAllElimNode(3, iz),
            HypothesisNode(5),
            HypothesisNode(7),
            AndElimLeftNode(6),
            AndElimRightNode(6),
            AndIntroNode(7, 8),
            ImplicationElimNode(4, 9),
            ExistsElimNode(5, middle, 10),
            ImplicationIntroNode(q_to_p.antecedent, 11),
            HypothesisNode(1),
            ForAllElimNode(13, iz),
            HypothesisNode(5),
            AndIntroNode(15, 14),
            ExistsIntroNode(composed_point, iz, 16),
            ImplicationIntroNode(p_to_q.antecedent, 17),
            AndIntroNode(12, 18),
            ForAllIntroNode(identity_inner_target, iz, 19),
            ForAllIntroNode(relation_identity_target, ix, 20)), 21)
        relation_identity_proof = checked_proof(theory,
            relation_identity_target,
            (AdmissionAssumptionPremise(reflexivity_ref),
                AdmissionAssumptionPremise(transitivity_ref)),
            relation_identity_certificate)
        @test verification_class(relation_identity_proof) === KernelChecked
        theory, relation_identity_theorem = declare_theorem(theory,
            "phase-g-relation-identity", "Relation identity law",
            relation_identity_target, relation_identity_proof)
        @test verification_class(relation_identity_theorem) === KernelChecked

        identity_map_on_D = identity_map(Dsym)
        identity_relation_on_D = identity_relation(Dsym)
        descent_target = map_relation_respectfulness_formula(identity_map_on_D,
            identity_relation_on_D, identity_relation_on_D)
        descent_x = ParameterTerm("phase-g-descent-x", ObjectKind)
        descent_y = ParameterTerm("phase-g-descent-y", ObjectKind)
        descent_inner = substitute_bound(descent_target.body, descent_x)
        descent_point = substitute_bound(descent_inner.body, descent_y)
        descent_certificate = ProofCertificate((HypothesisNode(3),
            ImplicationIntroNode(descent_point.antecedent, 1),
            ForAllIntroNode(descent_inner, descent_y, 2),
            ForAllIntroNode(descent_target, descent_x, 3)), 4)
        descent_proof = checked_proof(theory, descent_target, (),
            descent_certificate)
        @test verification_class(descent_proof) === KernelChecked
        @test_throws ArgumentError declare_theorem(theory,
            "phase-g-wrong-descent-target-proof", "Wrong target proof",
            relation_reflexive_formula(Rsym), descent_proof)
        theory, descent_theorem = declare_theorem(theory,
            "phase-g-identity-descent", "Identity map respects identity relation",
            descent_target, descent_proof)
        @test verification_class(descent_theorem) === KernelChecked
        @test quotient_descent_requirements_formula(identity_map_on_D,
            identity_relation_on_D, identity_relation_on_D) isa AndFormula
        @test_throws ArgumentError map_relation_respectfulness_formula(
            identity_map_on_D, identity_relation_on_D,
            formal_relation("phase-g-wrong-descent-target", Ysym, Ysym))

        inj_target, inj_proof = _phase_g_injective_composition_proof(theory,
            fsym, gsym)
        @test verification_class(inj_proof) === KernelChecked
        theory, inj_theorem = declare_theorem(theory,
            "phase-g-injective-composition", "Injective maps compose",
            inj_target, inj_proof)
        @test verification_class(inj_theorem) === KernelChecked

        source_relation = formal_symbol(Rdecl)
        middle_relation = identity_relation(Ysym)
        target_relation = identity_relation(Zsym)
        respects_target, respects_proof =
            _phase_g_respectfulness_composition_proof(theory, fsym, gsym,
                source_relation, middle_relation, target_relation)
        @test verification_class(respects_proof) === KernelChecked
        theory, respects_theorem = declare_theorem(theory,
            "phase-g-respectfulness-composition",
            "Relation-respectful maps compose", respects_target, respects_proof)
        @test verification_class(respects_theorem) === KernelChecked

        subset_c = difference_set(Zsym, _phase_g_identity_subset(Zsym),
            empty_set(Zsym))
        preimage_composite = map_preimage_set(compose_maps(gsym, fsym), subset_c)
        preimage_iterated = map_preimage_set(fsym,
            map_preimage_set(gsym, subset_c))
        preimage_composition_target = set_extensional_equivalence_formula(
            preimage_composite, preimage_iterated, Dsym)
        preimage_composition_proof = _phase_g_reflexive_set_equivalence_proof(
            theory, preimage_composition_target, Dsym, "preimage-composition")
        @test verification_class(preimage_composition_proof) === KernelChecked
        theory, preimage_composition_theorem = declare_theorem(theory,
            "phase-g-preimage-composition", "Preimage composition",
            preimage_composition_target, preimage_composition_proof)
        @test verification_class(preimage_composition_theorem) === KernelChecked

        subset_b = _phase_g_identity_subset(Ysym)
        subset_c = difference_set(Ysym, _phase_g_identity_subset(Ysym),
            empty_set(Ysym))
        preimage_intersection_left = map_preimage_set(fsym,
            intersection_set(Ysym, subset_b, subset_c))
        preimage_intersection_right = intersection_set(Dsym,
            map_preimage_set(fsym, subset_b), map_preimage_set(fsym, subset_c))
        preimage_intersection_target = set_extensional_equivalence_formula(
            preimage_intersection_left, preimage_intersection_right, Dsym)
        preimage_intersection_proof = _phase_g_reflexive_set_equivalence_proof(
            theory, preimage_intersection_target, Dsym, "preimage-intersection")
        @test verification_class(preimage_intersection_proof) === KernelChecked
        theory, preimage_intersection_theorem = declare_theorem(theory,
            "phase-g-preimage-intersection", "Preimage preserves intersection",
            preimage_intersection_target, preimage_intersection_proof)
        @test verification_class(preimage_intersection_theorem) === KernelChecked

        map_syntax_target, map_syntax_proof = _phase_g_self_implication_proof(
            theory, membership_formula(compose_maps(gsym, fsym), Xsym))
        theory, map_syntax_theorem = declare_theorem(theory,
            "phase-g-map-expression-portability", "Map expression portability",
            map_syntax_target, map_syntax_proof)
        @test verification_class(map_syntax_theorem) === KernelChecked
        relation_syntax = AndFormula(
            membership_formula(converse_relation(Rsym), Xsym),
            AndFormula(membership_formula(compose_relations(Rsym, Rsym), Xsym),
                membership_formula(restrict_relation(Rsym, empty_set(Dsym), Dsym),
                    Xsym)))
        relation_syntax_target, relation_syntax_proof =
            _phase_g_self_implication_proof(theory, relation_syntax)
        theory, relation_syntax_theorem = declare_theorem(theory,
            "phase-g-relation-expression-portability",
            "Relation expression portability", relation_syntax_target,
            relation_syntax_proof)
        @test verification_class(relation_syntax_theorem) === KernelChecked

        @test semantic_digest(Xsym) != semantic_digest(Dsym)
        @test theory isa TheorySnapshot

        interpretation = RuntimeInterpretation(theory)
        runtime_valid = (
            identity_map(Dsym),
            compose_maps(gsym, fsym),
            converse_relation(Rsym),
            compose_relations(identity_relation(Dsym), Rsym),
            restrict_relation(Rsym, empty_set(Dsym), Dsym),
            map_graph_relation(fsym))
        for expression in runtime_valid
            @test PG._validate_runtime_tree!(interpretation, expression,
                Dict{String,Any}(), ()) === nothing
        end
        @test_throws RuntimeEvaluationError PG._validate_runtime_tree!(
            interpretation, _PhaseGForeignTerm(), Dict{String,Any}(), ())
        ghost_map = formal_map("phase-g-runtime-ghost-map", Ysym, Ysym, Zsym)
        ghost_relation = formal_relation("phase-g-runtime-ghost-relation",
            Dsym, Dsym)
        ghost_expressions = (
            compose_maps(ghost_map, fsym),
            converse_relation(ghost_relation),
            map_graph_relation(ghost_map))
        for expression in ghost_expressions
            @test_throws RuntimeBindingTheoryError PG._validate_runtime_tree!(
                interpretation, expression, Dict{String,Any}(), ())
            @test_throws ArgumentError PG._research_refs(theory,
                membership_formula(expression, Xsym))
        end

        bundle_bytes = encode_bundle(TheoryBundle(theory))
        replayed = replay_bundle(bundle_bytes)
        @test theory_digest(replayed.theory) == theory_digest(theory)
        @test encode_bundle(replayed) == bundle_bytes
        replay_ids = (semantic_id(left_theorem), semantic_id(assoc_theorem),
            semantic_id(converse_theorem), semantic_id(relation_identity_theorem),
            semantic_id(descent_theorem), semantic_id(inj_theorem),
            semantic_id(respects_theorem), semantic_id(preimage_composition_theorem),
            semantic_id(preimage_intersection_theorem),
            semantic_id(map_syntax_theorem), semantic_id(relation_syntax_theorem))
        for id in replay_ids
            original = lookup(theory, id)
            restored = lookup(replayed.theory, id)
            @test restored !== nothing
            @test verification_class(restored) === KernelChecked
            @test semantic_digest(restored) == semantic_digest(original)
            @test dependencies(restored) == dependencies(original)
        end
        composite_bytes = IOBuffer()
        PG._wformal(composite_bytes, compose_maps(gsym, fsym))
        needle = take!(composite_bytes)
        offset = _phase_g_find_subsequence(bundle_bytes, needle)
        @test offset !== nothing
        if offset !== nothing
            cross_tagged_bundle = copy(bundle_bytes)
            cross_tagged_bundle[offset] = UInt8(37)
            @test_throws Exception replay_bundle(cross_tagged_bundle)
        end

        mktempdir() do directory
            artifact_path = joinpath(directory, "phase-g.bundle")
            write(artifact_path, bundle_bytes)
            depot = joinpath(directory, "depot")
            expected_theory = string(theory_digest(theory))
            expected_ids = join(replay_ids, ",")
            script = "using SetSemantics; bytes=read(ARGS[1]); result=replay_bundle(bytes); " *
                "string(theory_digest(result.theory))==ARGS[2] || error(\"theory digest mismatch\"); " *
                "ids=split(ARGS[3], ','); all(id -> begin d=lookup(result.theory,id); " *
                "d !== nothing && verification_class(d) === KernelChecked end, ids) || " *
                "error(\"G theorem replay mismatch\"); encode_bundle(result)==bytes || " *
                "error(\"noncanonical replay\")"
            command = `$(Base.julia_cmd()) --project=$(dirname(@__DIR__)) --startup-file=no -e $script $artifact_path $expected_theory $expected_ids`
            isolated = addenv(command, "JULIA_DEPOT_PATH" => depot,
                "JULIA_PKG_PRECOMPILE_AUTO" => "0")
            @test success(isolated)
        end
    end
end
