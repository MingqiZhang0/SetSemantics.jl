@testset "Phase D hardening: exact identity, proof basis, and replay" begin
    root = TheorySnapshot()
    root_digest = theory_digest(root)
    left_branch, same_named_left = declare_object(root,
        "hardening.D.shared-object", "left label")
    right_branch, same_named_right = declare_object(root,
        "hardening.D.shared-object", "right label")
    @test theory_digest(root) == root_digest
    @test semantic_id(same_named_left) == semantic_id(same_named_right)
    @test semantic_digest(same_named_left) == semantic_digest(same_named_right)
    @test display_name(same_named_left) != display_name(same_named_right)
    @test theory_digest(left_branch) == theory_digest(right_branch)
    @test lookup(left_branch, declaration_ref(same_named_left)) === same_named_left
    @test lookup(right_branch, declaration_ref(same_named_right)) === same_named_right
    @test lookup(left_branch, declaration_ref(same_named_right)) === same_named_left
    @test_throws DuplicateSemanticKeyError declare_object(left_branch,
        "hardening.D.shared-object", "third label")

    left_child, left_child_object = declare_object(left_branch,
        "hardening.D.left-child", "left child")
    right_child, right_child_object = declare_object(right_branch,
        "hardening.D.right-child", "right child")
    @test theory_digest(left_child) != theory_digest(right_child)
    @test lookup(left_child, declaration_ref(left_child_object)) === left_child_object
    @test lookup(right_child, declaration_ref(right_child_object)) === right_child_object
    @test_throws UnknownDeclarationReferenceError lookup(left_child,
        declaration_ref(right_child_object))
    @test declarations(root) == ()
    @test length(declarations(left_branch)) == 1
    @test length(declarations(left_child)) == 2
    @test left_branch.parent === root
    @test right_branch.parent === root

    bottom = BottomFormula()
    tautology = implies_formula(bottom, bottom)
    axiom_theory, axiom = declare_axiom(root, "hardening.D.tautology-axiom",
        "Assumed tautology", tautology)
    dependent_proof = checked_proof(axiom_theory, tautology,
        (TopLevelAxiomPremise(declaration_ref(axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    dependent_theory, dependent_theorem = declare_theorem(axiom_theory,
        "hardening.D.dependent-theorem", "Dependent theorem", tautology,
        dependent_proof)
    established_proof = checked_proof(root, tautology, (),
        ProofCertificate((HypothesisNode(1),
            ImplicationIntroNode(bottom, 1)), 2))
    established_theory, established_theorem = declare_theorem(root,
        "hardening.D.dependent-theorem", "Dependent theorem", tautology,
        established_proof)
    @test verification_class(axiom) === Assumed
    @test verification_class(dependent_proof) === KernelChecked
    @test verification_class(dependent_theorem) === KernelChecked
    @test verification_class(established_theorem) === KernelChecked
    @test semantic_id(dependent_theorem) == semantic_id(established_theorem)
    @test semantic_digest(dependent_theorem) == semantic_digest(established_theorem)
    @test proof_artifact_digest(dependent_proof) !=
        proof_artifact_digest(established_proof)
    @test declaration_ref(axiom) in axiom_dependencies(dependent_theory,
        dependent_theorem)
    @test isempty(dependencies(established_theorem))
    @test !isempty(explain(dependent_theory, dependent_theorem).axioms)
    @test isempty(explain(established_theory, established_theorem).axioms)
    @test isempty(explain(established_theory, established_theorem).admission_assumptions)

    @test_throws ArgumentError checked_proof(axiom_theory, bottom,
        (TopLevelAxiomPremise(declaration_ref(axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    @test_throws UnknownDeclarationReferenceError checked_proof(root, tautology,
        (TopLevelAxiomPremise(declaration_ref(axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    conjecture_theory, conjecture = declare_conjecture(axiom_theory,
        "hardening.D.conjecture", "Unverified conjecture", tautology)
    @test verification_class(conjecture) === Unverified
    @test_throws ArgumentError checked_proof(conjecture_theory, tautology,
        (conjecture,),
        ProofCertificate((HypothesisNode(1),), 1))
    wrong_candidate = set_candidate(axiom_theory, "hardening.D.wrong-candidate",
        "Wrong candidate", ObjectKind)
    @test_throws ArgumentError checked_proof(axiom_theory, tautology,
        (TopLevelAxiomPremise(declaration_ref(axiom)),),
        ProofCertificate((HypothesisNode(1),), 1);
        candidate=wrong_candidate)

    sibling, sibling_axiom = declare_axiom(root, "hardening.D.sibling-axiom",
        "Sibling axiom", tautology)
    @test declaration_ref(sibling_axiom) != declaration_ref(axiom)
    @test_throws UnknownDeclarationReferenceError checked_proof(axiom_theory, tautology,
        (TopLevelAxiomPremise(declaration_ref(sibling_axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    @test_throws UnknownDeclarationReferenceError lookup(dependent_theory,
        declaration_ref(sibling_axiom))
    @test theory_digest(sibling) != theory_digest(axiom_theory)
    @test lookup(dependent_theory, declaration_ref(axiom)) === axiom

    axiom_bytes = encode_bundle(TheoryBundle(axiom_theory))
    theorem_bytes = encode_bundle(TheoryBundle(dependent_theory))
    replayed_axiom = replay_bundle(axiom_bytes)
    replayed_theorem = replay_bundle(theorem_bytes)
    @test theory_digest(replayed_axiom.theory) == theory_digest(axiom_theory)
    @test theory_digest(replayed_theorem.theory) == theory_digest(dependent_theory)
    @test encode_bundle(replayed_axiom) == axiom_bytes
    @test encode_bundle(replayed_theorem) == theorem_bytes
    @test encode_bundle(TheoryBundle(established_theory)) ==
        encode_bundle(TheoryBundle(replay_bundle(encode_bundle(
            TheoryBundle(established_theory))).theory))
    @test encode_bundle(TheoryBundle(left_child)) ==
        encode_bundle(TheoryBundle(replay_bundle(encode_bundle(
            TheoryBundle(left_child))).theory))

    malformed = (
        UInt8[],
        axiom_bytes[1:1],
        axiom_bytes[1:length(SetSemantics._PORTABLE_MAGIC)],
        axiom_bytes[1:end-1],
        vcat(axiom_bytes, UInt8[0x00]),
        vcat(axiom_bytes[1:length(SetSemantics._PORTABLE_MAGIC)], UInt8[0xff],
            axiom_bytes[length(SetSemantics._PORTABLE_MAGIC)+2:end]))
    @test_throws PortableArtifactParseError replay_bundle(malformed[1])
    @test_throws PortableArtifactParseError replay_bundle(malformed[2])
    @test_throws PortableArtifactParseError replay_bundle(malformed[3])
    @test_throws PortableArtifactParseError replay_bundle(malformed[4])
    @test_throws PortableArtifactParseError replay_bundle(malformed[5])
    @test_throws PortableArtifactVersionError replay_bundle(malformed[6])

    boundary_bytes = encode_bundle(TheoryBundle(dependent_theory))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_bytes=length(boundary_bytes)-1))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_string_bytes=0))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_nodes=1))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_declarations=1))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_proof_nodes=0))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_collection=0))
    @test_throws PortableArtifactLimitError replay_bundle(boundary_bytes;
        limits=ReplayLimits(max_depth=0))

    for invalid_tag in (UInt8(0), UInt8(38), UInt8(0xff))
        reader = SetSemantics._reader(UInt8[invalid_tag], ReplayLimits())
        @test_throws PortableArtifactParseError SetSemantics._rformal(reader)
    end
    for invalid_kind in (UInt8(0), UInt8(5), UInt8(0xff))
        reader = SetSemantics._reader(UInt8[invalid_kind], ReplayLimits())
        @test_throws PortableArtifactParseError SetSemantics._rkind(reader)
    end
    @test_throws PortableArtifactParseError SetSemantics._rproofnode(
        SetSemantics._reader(UInt8[0xff], ReplayLimits()))
    @test_throws PortableArtifactParseError SetSemantics._robligation(
        SetSemantics._reader(UInt8[0xff], ReplayLimits()))

    name_changed = _mutate_text(axiom_bytes, display_name(axiom))
    replayed_name_change = replay_bundle(name_changed)
    replayed_axiom_decl = lookup(replayed_name_change.theory, semantic_id(axiom))
    @test semantic_id(replayed_axiom_decl) == semantic_id(axiom)
    @test semantic_digest(replayed_axiom_decl) == semantic_digest(axiom)
    @test theory_digest(replayed_name_change.theory) == theory_digest(axiom_theory)
    @test display_name(replayed_axiom_decl) != display_name(axiom)
end

@testset "Phase D deterministic portable formula and proof properties" begin
    seed = UInt64(0x9d7a24c86b135ef1)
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
        depth = 2 + Int(mod(next_word!(), UInt64(8)))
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

    theory = TheorySnapshot()
    semantic_ids = String[]
    axiom_ids = String[]
    statement_digests = SemanticDigest[]
    for index in 1:64
        formula = generated_formula()
        canonical = canonicalize(formula)
        axiom_key = "hardening.D.property-axiom.$index"
        theorem_key = "hardening.D.property-theorem.$index"
        theory, axiom = declare_axiom(theory, axiom_key,
            "Generated portable axiom $index", formula)
        push!(axiom_ids, semantic_id(axiom))
        target = implies_formula(formula, formula)
        certificate = ProofCertificate((HypothesisNode(1),
            ImplicationIntroNode(formula, 1)), 2)
        proof = checked_proof(theory, target, (), certificate)
        theory, theorem = declare_theorem(theory, theorem_key,
            "Generated checked theorem $index", target, proof)
        push!(semantic_ids, semantic_id(theorem))
        push!(statement_digests, semantic_digest(statement(theorem)))

        @test is_portable(formula)
        @test canonical == formula
        @test semantic_digest(canonical) == semantic_digest(formula)
        @test proof_accepted(check_certificate(certificate; goal=target))
        @test verification_class(axiom) === Assumed
        @test verification_class(theorem) === KernelChecked
        @test statement(theorem) == target
        @test isempty(dependencies(theorem))
    end

    bytes = encode_bundle(TheoryBundle(theory))
    replayed = replay_bundle(bytes)
    @test length(semantic_ids) == 64
    @test length(statement_digests) == 64
    @test length(unique(semantic_ids)) == 64
    @test theory_digest(replayed.theory) == theory_digest(theory)
    @test encode_bundle(replayed) == bytes
    @test length(declarations(replayed.theory)) == 128
    for index in 1:64
        theorem = lookup(replayed.theory, semantic_ids[index])
        axiom = lookup(replayed.theory, axiom_ids[index])
        @test semantic_id(theorem) == semantic_ids[index]
        @test semantic_digest(statement(theorem)) == statement_digests[index]
        @test verification_class(theorem) === KernelChecked
        @test verification_class(axiom) === Assumed
        @test isempty(dependencies(theorem))
    end
end
