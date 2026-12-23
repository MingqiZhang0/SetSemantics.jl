@testset "A-I cross-phase constitutional boundaries" begin
    # Semantic set syntax is not automatically a formation domain.
    powerset = power_set(_BRIDGE.X_sym)
    @test formal_kind(powerset) === SetKind
    @test_throws ArgumentError empty_set(powerset)
    @test_throws ArgumentError formal_map("constitutional.bad-domain",
        powerset, _BRIDGE.X_sym, _BRIDGE.X_sym)
    wrapped_semantic = product_set(powerset, _BRIDGE.X_sym)
    @test !SetSemantics._is_core_formation_domain(wrapped_semantic)
    @test_throws ArgumentError empty_set(wrapped_semantic)
    @test_throws ArgumentError formal_map("constitutional.wrapped-domain",
        wrapped_semantic, _BRIDGE.X_sym, _BRIDGE.X_sym)
    core_product = product_set(_BRIDGE.X_sym, _BRIDGE.Y_sym)
    @test SetSemantics._is_core_formation_domain(core_product)
    @test formal_map("constitutional.core-product", core_product,
        core_product, core_product) isa FormalMapSymbol

    # Runtime observations carry judgments, but they are not proofs or portable.
    observation = observe(_bridge_good_interpretation(), _BRIDGE.p)
    @test observation isa RuntimeObservation
    @test is_affirmed(judgment(observation))
    @test !is_portable(observation)
    @test portability(observation) === SessionLocal
    @test_throws ArgumentError apply_term(_BRIDGE.f_sym, _BRIDGE.a_sym)

    # A finite run can be complete without deciding its target.
    corpus = PhaseIResearchCorpus.build_corpus()
    finite = corpus.finite.decision
    @test finite isa FiniteDecisionResult
    @test finite.search_complete
    @test finite.proof isa CheckedProofArtifact
    @test finite.refutation isa CheckedProofArtifact
    @test finite.trace isa FiniteDecisionTrace
    @test !(finite.trace isa CheckedProofArtifact)
    undecided = finite_decide_formula(_BRIDGE.p,
        FiniteDecisionEnvironment(_BRIDGE.theory))
    @test undecided.search_complete
    @test undecided.proof === nothing
    @test undecided.refutation === nothing
    @test finite_counterexample(undecided) === nothing

    # A session-local proposition may be kernel-checked in a supplied context,
    # while portable proof artifacts continue to require portable syntax.
    runtime_term = RuntimeConstantTerm(:constitutional_runtime, ObjectKind)
    runtime_set = DeclaredConstantTerm("constitutional.runtime-set", SetKind)
    runtime_fact = membership_formula(runtime_term, runtime_set)
    runtime_kernel = check_certificate(ProofCertificate((HypothesisNode(1),), 1);
        context=ProofContext((runtime_fact,)), goal=runtime_fact)
    @test proof_accepted(runtime_kernel)
    @test !is_portable(runtime_fact)
    @test_throws ArgumentError checked_proof(TheorySnapshot(), runtime_fact,
        (), ProofCertificate((HypothesisNode(1),), 1))

    # Syntactic identity and Julia identity do not replace contextual math equality.
    runtime_left = RuntimeConstantTerm(:same_payload, ObjectKind)
    runtime_right = RuntimeConstantTerm(:same_payload, ObjectKind)
    @test runtime_left !== runtime_right
    @test !SetSemantics._ir_equal(runtime_left, runtime_right)
    @test !is_portable(runtime_left)
    runtime_equality = element_equality_formula(_BRIDGE.X_sym, runtime_left,
        runtime_right; formation_context=FormationContext(
            membership_formula(runtime_left, _BRIDGE.X_sym),
            membership_formula(runtime_right, _BRIDGE.X_sym)))
    equality_observation = observe(_bridge_good_interpretation(),
        runtime_equality)
    @test is_unknown(judgment(equality_observation))

    # The map declaration exposes respectfulness as an explicit obligation.
    map_obligation_names = first.(required_obligations(_BRIDGE.theory,
        _BRIDGE.f_decl))
    @test "map.domain_inclusion" in map_obligation_names
    @test "map.respectfulness" in map_obligation_names

    # Partial map agreement on its actual domain is distinct from full
    # extensional equivalence across different source signatures.
    X = _BRIDGE.X_sym
    Y = _BRIDGE.Y_sym
    partial_a = formal_map("constitutional.partial-a", X, X, Y)
    partial_b = formal_map("constitutional.partial-b", Y, X, Y)
    @test map_action_equivalence_formula(partial_a, partial_b) isa ForAllInFormula
    @test_throws ArgumentError map_extensional_equivalence_formula(
        partial_a, partial_b)

    # Fresh replay verifies the serialized artifact; it does not rerun Julia code.
    bytes = encode_bundle(TheoryBundle(corpus.theory))
    replayed = replay_bundle(bytes)
    @test theory_digest(replayed.theory) == theory_digest(corpus.theory)
    @test encode_bundle(replayed) == bytes

    # A finite checked artifact crosses the Phase H → I boundary only as a
    # normal exact-target kernel premise in the same theory.
    imported = begin_structured_proof(corpus.theory, finite.proof.target;
        premises=[:finite => finite.proof])
    exact!(imported, :finite)
    imported_result = finish_structured_proof(imported)
    @test verification_class(imported_result.artifact) === KernelChecked
    @test imported_result.artifact.target == finite.proof.target
    @test is_portable(imported_result.artifact)
    @test_throws StructuredProofError begin_structured_proof(TheorySnapshot(),
        finite.proof.target; premises=[:foreign => finite.proof])
end
