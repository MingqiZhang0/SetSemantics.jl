@testset "Phase I deep context, branch isolation, and external artifact hardening" begin
    bottom = BottomFormula()
    implication_identity = implies_formula(bottom, bottom)
    atoms = (bottom, implication_identity, and_formula(bottom, implication_identity),
        or_formula(bottom, implication_identity))

    for depth in 13:36
        antecedents = FormalFormula[bottom]
        for index in 2:depth
            push!(antecedents, atoms[mod1(index + depth, length(atoms))])
        end
        target = bottom
        for antecedent in reverse(antecedents)
            target = implies_formula(antecedent, target)
        end

        session = begin_structured_proof(TheorySnapshot(), target)
        intro!(session, :outer_fact)
        for index in 2:depth
            intro!(session, Symbol("context_$(depth)_$(index)"))
        end
        @test count(==(:implication), current_goal(session).path) == depth
        @test length(current_goal(session).hypotheses) == depth
        @test session.step_count == depth
        exact!(session, :outer_fact)
        result = _phase_i_checked(session)
        @test isempty(open_goals(session))
        @test result.step_count == depth + 1
        @test PSI._structured_same(result.target, target)
        @test semantic_digest(result.artifact.target) == semantic_digest(target)
    end

    set_theory, set_declaration = _phase_i_assumed_set(TheorySnapshot(),
        "hardening.I.branch-X")
    X = formal_symbol(set_declaration)
    existential = exists_in(X) do _
        BottomFormula()
    end
    nested_target = implies_formula(bottom,
        implies_formula(or_formula(existential, bottom), bottom))
    nested = begin_structured_proof(set_theory, nested_target)
    intro!(nested, :source_bottom)
    have!(nested, :saved_outer, bottom)
    exact!(nested, :source_bottom)
    intro!(nested, :split)
    cases!(nested, :split; left_name=:exists_case, right_name=:direct_case)
    exists_cases!(nested, :exists_case; eigen_name=:witness,
        membership_name=:witness_member, body_name=:witness_body)
    have!(nested, :branch_local, bottom)
    exact!(nested, :witness_body)
    exact!(nested, :branch_local)
    before_escape = (current_goal(nested).id, nested.step_count,
        length(open_goals(nested)), render_goal(nested), render_context(nested))
    _phase_i_error(() -> exact!(nested, :branch_local), :unknown_hypothesis)
    @test (current_goal(nested).id, nested.step_count,
        length(open_goals(nested)), render_goal(nested), render_context(nested)) ==
        before_escape
    exact!(nested, :saved_outer)
    nested_result = _phase_i_checked(nested)
    @test PSI._structured_same(nested_result.target, nested_target)
    @test isempty(open_goals(nested))

    # An invalid edit leaves the same goal, tree, and valid continuation.
    transaction = begin_structured_proof(TheorySnapshot(), implication_identity)
    intro!(transaction, :h)
    function structured_snapshot(session)
        return (current_goal(session).id, session.step_count,
            length(open_goals(session)), render_goal(session),
            render_context(session))
    end
    for (operation, expected_code) in (
            (() -> and_intro!(transaction), :goal_shape_mismatch),
            (() -> or_left!(transaction), :goal_shape_mismatch),
            (() -> fix!(transaction, :x), :goal_shape_mismatch),
            (() -> and_left!(transaction, :h), :goal_shape_mismatch),
            (() -> exact!(transaction, :missing), :unknown_hypothesis))
        before = structured_snapshot(transaction)
        _phase_i_error(operation, expected_code)
        @test structured_snapshot(transaction) == before
    end
    exact!(transaction, :h)
    @test PSI._structured_same(_phase_i_checked(transaction).target,
        implication_identity)

    duplicate_target = implies_formula(bottom,
        implies_formula(implication_identity, bottom))
    duplicate = begin_structured_proof(TheorySnapshot(), duplicate_target)
    intro!(duplicate, :outer)
    before_duplicate = structured_snapshot(duplicate)
    _phase_i_error(() -> intro!(duplicate, :outer), :duplicate_name)
    @test structured_snapshot(duplicate) == before_duplicate
    intro!(duplicate, :inner)
    exact!(duplicate, :outer)
    @test PSI._structured_same(_phase_i_checked(duplicate).target,
        duplicate_target)

    corpus = PhaseIResearchCorpus.build_corpus()
    finite_proof = corpus.finite.decision.proof
    finite_refutation = corpus.finite.decision.refutation
    @test finite_proof isa CheckedProofArtifact
    @test finite_refutation isa CheckedProofArtifact
    @test finite_proof.target == corpus.finite.decision.target
    @test finite_refutation.target == not_formula(corpus.finite.decision.target)
    @test verification_class(finite_proof) === KernelChecked
    @test verification_class(finite_refutation) === KernelChecked
    @test is_portable(finite_proof) && is_portable(finite_refutation)
    h_proof_session = begin_structured_proof(corpus.theory,
        finite_proof.target; premises=[:finite_proof => finite_proof])
    exact!(h_proof_session, :finite_proof)
    imported_h_proof = _phase_i_checked(h_proof_session)
    @test PSI._structured_same(imported_h_proof.target, finite_proof.target)
    h_refutation_session = begin_structured_proof(corpus.theory,
        finite_refutation.target; premises=[:finite_refutation => finite_refutation])
    exact!(h_refutation_session, :finite_refutation)
    imported_h_refutation = _phase_i_checked(h_refutation_session)
    @test PSI._structured_same(imported_h_refutation.target,
        finite_refutation.target)
    _phase_i_error(() -> begin_structured_proof(TheorySnapshot(),
        finite_proof.target; premises=[:foreign => finite_proof]), :wrong_theory)

    wrong_target = begin_structured_proof(corpus.theory, implication_identity;
        premises=[:finite_proof => finite_proof])
    wrong_before = structured_snapshot(wrong_target)
    _phase_i_error(() -> exact!(wrong_target, :finite_proof),
        :goal_target_mismatch)
    @test structured_snapshot(wrong_target) == wrong_before
    @test_throws StructuredProofError finish_structured_proof(wrong_target)

    # One H-generated checked artifact is reused in both branches.
    branch_target = implies_formula(or_formula(finite_proof.target,
        finite_proof.target), finite_proof.target)
    branch = begin_structured_proof(corpus.theory, branch_target;
        premises=[:finite => finite_proof])
    intro!(branch, :split)
    cases!(branch, :split; left_name=:left, right_name=:right)
    exact!(branch, :finite)
    exact!(branch, :finite)
    branch_result = _phase_i_checked(branch)
    @test branch_result.artifact.checking_theory_digest == theory_digest(corpus.theory)
    @test PSI._structured_same(branch_result.target, branch_target)
end
