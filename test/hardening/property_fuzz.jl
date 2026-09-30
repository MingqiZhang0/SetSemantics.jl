@testset "Deterministic bounded property and fail-closed fuzz campaign" begin
    seed = UInt64(0x6f5a_2c91_d847_b30e)
    state = Ref(seed)
    function next_word!()
        value = state[]
        value ⊻= value << 13
        value ⊻= value >> 7
        value ⊻= value << 17
        state[] = value
        return value
    end

    function generated_formula()
        formula = BottomFormula()
        depth = 1 + Int(mod(next_word!(), UInt64(8)))
        for _ in 1:depth
            atom = isodd(next_word!()) ? BottomFormula() :
                implies_formula(BottomFormula(), BottomFormula())
            choice = Int(mod(next_word!(), UInt64(4)))
            formula = choice == 0 ? and_formula(formula, atom) :
                choice == 1 ? or_formula(formula, atom) :
                choice == 2 ? implies_formula(formula, atom) :
                    and_formula(atom, formula)
        end
        return formula
    end

    @testset "generated IR roundtrip and digest stability" begin
        for _ in 1:48
            formula = generated_formula()
            canonical = canonicalize(formula)
            @test canonicalize(canonical) == canonical
            @test semantic_digest(canonical) == semantic_digest(formula)
            @test is_portable(canonical)
            @test SetSemantics._ir_equal(canonical, formula)
        end
    end

    @testset "binder shift and capture-safe substitution properties" begin
        domain = DeclaredConstantTerm("hardening.property.binder-domain",
            SetKind)
        for index in 1:32
            quantified = forall_in(domain; name=Symbol("property_x_", index)) do variable, local_context
                membership_formula(variable, domain)
            end
            lifted = shift_bound_variables(quantified.body, 1)
            restored = shift_bound_variables(lifted, -1)
            @test quantified isa ForAllInFormula
            @test lifted.element.index == 1
            @test restored == quantified.body
            @test canonicalize(quantified) == quantified
        end
    end

    @testset "malformed portable-node tag mutation rejection" begin
        for tag in UInt8(38):UInt8(69)
            reader = SetSemantics._reader(UInt8[tag], ReplayLimits())
            @test_throws PortableArtifactParseError SetSemantics._rformal(reader)
        end
    end

    @testset "proof-certificate index mutations fail closed" begin
        target = implies_formula(BottomFormula(), BottomFormula())
        valid = ProofCertificate((HypothesisNode(1),
            ImplicationIntroNode(BottomFormula(), 1)), 2)
        @test proof_accepted(check_certificate(valid; goal=target))
        for bad_index in 1:24
            malformed = ProofCertificate((HypothesisNode(bad_index),), 1)
            @test !proof_accepted(check_certificate(malformed;
                goal=BottomFormula()))
        end
    end

    @testset "generated map and relation signature consistency" begin
        map_digests = SemanticDigest[]
        relation_digests = SemanticDigest[]
        for index in 1:12
            source = DeclaredConstantTerm("hardening.property.source.$index",
                SetKind)
            middle = DeclaredConstantTerm("hardening.property.middle.$index",
                SetKind)
            target = DeclaredConstantTerm("hardening.property.target.$index",
                SetKind)
            f = formal_total_map("hardening.property.map-f.$index", source,
                middle)
            g = formal_total_map("hardening.property.map-g.$index", middle,
                target)
            composed = compose_maps(g, f)
            push!(map_digests, semantic_digest(composed))
            @test map_source(composed) == source
            @test map_target(composed) == target
            @test map_action_equivalence_formula(composed,
                compose_maps(g, f)) isa ForAllInFormula

            left = formal_relation("hardening.property.rel-left.$index",
                source, middle)
            right = formal_relation("hardening.property.rel-right.$index",
                middle, target)
            relation = compose_relations(right, left)
            push!(relation_digests, semantic_digest(relation))
            @test relation_left_domain(relation) == source
            @test relation_right_domain(relation) == target
            @test relation_extensional_equivalence_formula(relation,
                compose_relations(right, left)) isa ForAllInFormula
        end
        @test length(unique(map_digests)) == 12
        @test length(unique(relation_digests)) == 12
    end
end
