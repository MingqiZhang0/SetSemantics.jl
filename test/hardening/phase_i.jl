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

@testset "Phase I composed quantifier, application, and branch workflows" begin
    set_theory, set_declaration = _phase_i_assumed_set(TheorySnapshot(),
        "hardening.I.composed-domain")
    X = formal_symbol(set_declaration)
    point_theory, point_declaration = declare_object(set_theory,
        "hardening.I.composed-point", "a")
    a = formal_symbol(point_declaration)
    member = membership_formula(a, X)
    point_theory, member_axiom = declare_axiom(point_theory,
        "hardening.I.composed-member", "a belongs to X", member)

    all_members = forall_in(X) do x
        membership_formula(x, X)
    end
    universal = begin_structured_proof(point_theory, all_members)
    fix!(universal, :x)
    @test only(current_goal(universal).eigenvariables).first === :x
    @test current_goal(universal).hypotheses[1].first === :x
    @test current_goal(universal).hypotheses[1].second == membership_formula(
        only(current_goal(universal).eigenvariables).second, X)
    exact!(universal, :x)
    universal_result = _phase_i_checked(universal)
    @test universal_result.target == all_members
    @test universal_result.artifact.certificate.nodes[end] isa ForAllIntroNode
    @test theory_digest(universal_result.artifact.checking_theory) ==
        theory_digest(point_theory)

    some_member = exists_in(X) do x
        membership_formula(x, X)
    end
    quantified = begin_structured_proof(point_theory, some_member;
        premises=[:all_members => universal_result.artifact,
            :a_member => member_axiom])
    specialize!(quantified, :specialized, :all_members, a)
    @test current_goal(quantified).target == some_member
    @test :specialized in Tuple(first(pair) for pair in
        current_goal(quantified).hypotheses)
    exists_intro!(quantified, a)
    @test current_goal(quantified).target == member
    exact!(quantified, :specialized)
    quantified_result = _phase_i_checked(quantified)
    @test quantified_result.target == some_member
    @test quantified_result.artifact.checking_theory_digest ==
        theory_digest(point_theory)

    invalid_witness = begin_structured_proof(point_theory, some_member;
        premises=[:all_members => universal_result.artifact,
            :a_member => member_axiom])
    specialize!(invalid_witness, :specialized, :all_members, a)
    invalid_snapshot = (current_goal(invalid_witness).id,
        invalid_witness.step_count, length(open_goals(invalid_witness)),
        render_goal(invalid_witness), render_context(invalid_witness))
    _phase_i_error(() -> exists_intro!(invalid_witness,
        ParameterTerm("hardening.I.unqualified-witness", ObjectKind)),
        :invalid_witness)
    @test (current_goal(invalid_witness).id, invalid_witness.step_count,
        length(open_goals(invalid_witness)), render_goal(invalid_witness),
        render_context(invalid_witness)) == invalid_snapshot
    exists_intro!(invalid_witness, a)
    exact!(invalid_witness, :specialized)
    @test _phase_i_checked(invalid_witness).target == some_member

    invalid_specialization = begin_structured_proof(point_theory, member;
        premises=[:all_members => universal_result.artifact,
            :a_member => member_axiom])
    invalid_specialization_snapshot = (current_goal(invalid_specialization).id,
        invalid_specialization.step_count, length(open_goals(invalid_specialization)),
        render_goal(invalid_specialization), render_context(invalid_specialization))
    _phase_i_error(() -> specialize!(invalid_specialization, :all_members,
        ParameterTerm("hardening.I.unqualified-specialization", ObjectKind)),
        :invalid_specialization)
    @test (current_goal(invalid_specialization).id,
        invalid_specialization.step_count, length(open_goals(invalid_specialization)),
        render_goal(invalid_specialization), render_context(invalid_specialization)) ==
            invalid_specialization_snapshot
    specialize!(invalid_specialization, :all_members, a)
    @test _phase_i_checked(invalid_specialization).target == member
end

@testset "Phase I failed application recovery and nested Or/Exists elimination" begin
    P = BottomFormula()
    Q = implies_formula(P, P)
    theory, p_axiom = declare_axiom(TheorySnapshot(),
        "hardening.I.apply-P", "P", P)
    theory, q_axiom = declare_axiom(theory,
        "hardening.I.apply-Q", "Q", Q)
    theory, implication_axiom = declare_axiom(theory,
        "hardening.I.apply-P-implies-Q", "P implies Q", implies_formula(P, Q))

    recovered = begin_structured_proof(theory, Q;
        premises=[:implication => implication_axiom, :wrong => q_axiom,
            :p => p_axiom])
    recovered_snapshot = (current_goal(recovered).id, recovered.step_count,
        length(open_goals(recovered)), render_goal(recovered),
        render_context(recovered))
    _phase_i_error(() -> apply!(recovered, :implication, :wrong),
        :goal_target_mismatch)
    @test (current_goal(recovered).id, recovered.step_count,
        length(open_goals(recovered)), render_goal(recovered),
        render_context(recovered)) == recovered_snapshot
    apply!(recovered, :implication, :p)
    recovered_result = _phase_i_checked(recovered)
    @test recovered_result.target == Q
    @test recovered_result.artifact.checking_theory_digest == theory_digest(theory)

    derived = begin_structured_proof(theory, Q;
        premises=[:implication => implication_axiom, :p => p_axiom])
    apply!(derived, :derived_q, :implication, :p)
    @test :derived_q in Tuple(first(pair) for pair in
        current_goal(derived).hypotheses)
    exact!(derived, :derived_q)
    @test _phase_i_checked(derived).target == Q

    set_theory, set_declaration = _phase_i_assumed_set(TheorySnapshot(),
        "hardening.I.or-exists-domain")
    X = formal_symbol(set_declaration)
    existential_bottom = exists_in(X) do _
        BottomFormula()
    end
    left_exists_target = implies_formula(or_formula(existential_bottom, P), P)
    left_exists = begin_structured_proof(set_theory, left_exists_target)
    intro!(left_exists, :split)
    cases!(left_exists, :split; left_name=:exists_case, right_name=:right_case)
    @test length(open_goals(left_exists)) == 2
    exists_cases!(left_exists, :exists_case; eigen_name=:witness,
        membership_name=:witness_member, body_name=:witness_body)
    have!(left_exists, :left_local, BottomFormula())
    exact!(left_exists, :witness_body)
    exact!(left_exists, :left_local)
    @test length(open_goals(left_exists)) == 1
    leakage_snapshot = (current_goal(left_exists).id, left_exists.step_count,
        length(open_goals(left_exists)), render_goal(left_exists),
        render_context(left_exists))
    _phase_i_error(() -> exact!(left_exists, :left_local), :unknown_hypothesis)
    @test (current_goal(left_exists).id, left_exists.step_count,
        length(open_goals(left_exists)), render_goal(left_exists),
        render_context(left_exists)) == leakage_snapshot
    exact!(left_exists, :right_case)
    @test _phase_i_checked(left_exists).target == left_exists_target

    right_exists_target = implies_formula(or_formula(P, existential_bottom), P)
    right_exists = begin_structured_proof(set_theory, right_exists_target)
    intro!(right_exists, :split)
    cases!(right_exists, :split; left_name=:left_case,
        right_name=:exists_case)
    exact!(right_exists, :left_case)
    @test length(open_goals(right_exists)) == 1
    exists_cases!(right_exists, :exists_case; eigen_name=:witness,
        membership_name=:witness_member, body_name=:witness_body)
    @test current_goal(right_exists).path[end] === :exists_case
    exact!(right_exists, :witness_body)
    @test isempty(open_goals(right_exists))
    right_exists_result = _phase_i_checked(right_exists)
    @test right_exists_result.target == right_exists_target
    @test right_exists_result.artifact.checking_theory_digest ==
        theory_digest(set_theory)

    closed_session = begin_structured_proof(theory, implies_formula(P, P))
    intro!(closed_session, :h)
    exact!(closed_session, :h)
    @test isempty(open_goals(closed_session))
    finish_structured_proof(closed_session)
    closed_steps = closed_session.step_count
    _phase_i_error(() -> intro!(closed_session, :late), :closed_session)
    @test closed_session.step_count == closed_steps
end

@testset "Phase I checked theorem reuse under nested assumptions" begin
    corpus = PhaseIResearchCorpus.build_corpus()
    external = corpus.finite.decision.proof
    inner = external.target
    target = implies_formula(BottomFormula(), implies_formula(inner, inner))
    session = begin_structured_proof(corpus.theory, target;
        premises=[:external => external])
    intro!(session, :irrelevant_outer)
    intro!(session, :nested_copy)
    @test current_goal(session).target == inner
    @test :nested_copy in Tuple(first(pair) for pair in
        current_goal(session).hypotheses)
    exact!(session, :external)
    result = _phase_i_checked(session)
    @test result.target == target
    @test result.artifact.checking_theory_digest == theory_digest(corpus.theory)
    @test !isempty(result.artifact.premises)
    @test all(premise -> premise isa TopLevelAxiomPremise,
        result.artifact.premises)
end
