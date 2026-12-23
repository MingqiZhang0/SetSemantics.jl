using Test
using SetSemantics
include(joinpath(@__DIR__, "..", "examples", "phase_i_research_corpus.jl"))

const PSI = SetSemantics

function _phase_i_assumed_set(theory::TheorySnapshot, key::String)
    candidate = set_candidate(theory, key, key, ObjectKind)
    obligations = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return admit_mathematical(theory, candidate, obligations)
end

function _phase_i_assumed_map(theory::TheorySnapshot, key::String,
        source::SetDeclaration, domain::SetDeclaration, target::SetDeclaration)
    candidate = map_candidate(theory, key, key, source, domain, target)
    obligations = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return declare_map(theory, key, key, source, domain, target, obligations)
end

function _phase_i_error(f::Function, code::Symbol)
    caught = try
        f()
        nothing
    catch error
        error
    end
    @test caught isa StructuredProofError
    @test caught isa StructuredProofError && caught.code === code
    return nothing
end

function _phase_i_checked(session::StructuredProofSession)
    result = finish_structured_proof(session)
    @test result isa StructuredProofResult
    @test proof_accepted(check_certificate(result.artifact.certificate;
        context=ProofContext(Tuple(PSI._resolve_proof_premise(
            result.artifact.checking_theory, premise)
            for premise in result.artifact.premises)), goal=result.target))
    @test verification_class(result.artifact) === KernelChecked
    @test is_portable(result.artifact)
    return result
end

function _phase_i_fresh_replay(corpus)
    mktempdir() do directory
        paths = String[]
        bundles = (TheoryBundle(corpus.theory),
            TheoryBundle(first(corpus.finite.positive)),
            TheoryBundle(first(corpus.finite.negative)))
        for (index, bundle) in enumerate(bundles)
            path = joinpath(directory, "bundle-$(index).ssb")
            write(path, encode_bundle(bundle))
            push!(paths, path)
        end
        script_path = joinpath(directory, "replay.jl")
        paths_literal = repr(paths)
        set_theorem_id = repr(semantic_id(corpus.set[2]))
        set_theorem_statement = repr(string(semantic_digest(
            statement(corpus.set[2]))))
        write(script_path, "using SetSemantics\n" *
            "for path in $(paths_literal)\n" *
            "    bytes = read(path)\n" *
            "    bundle = replay_bundle(bytes)\n" *
            "    @assert encode_bundle(bundle) == bytes\n" *
            "end\n" *
            "theory_bundle = replay_bundle(read($(repr(paths[1]))))\n" *
            "set_theorem = lookup(theory_bundle.theory, $(set_theorem_id))\n" *
            "@assert set_theorem isa Theorem\n" *
            "@assert verification_class(set_theorem) === KernelChecked\n" *
            "@assert string(semantic_digest(statement(set_theorem))) == $(set_theorem_statement)\n")
        project = dirname(@__DIR__)
        depot = joinpath(directory, "depot")
        mkpath(depot)
        command = `$(Base.julia_cmd()) --compiled-modules=no --startup-file=no --project=$(project) $(script_path)`
        run(addenv(command, "JULIA_DEPOT_PATH" => depot))
        return true
    end
end

@testset "Phase I structured proof UX" begin
    falsehood = BottomFormula()
    identity_false = implies_formula(falsehood, falsehood)
    theory = TheorySnapshot()

    @testset "I1 implication identity and session lifecycle" begin
        session = begin_structured_proof(theory, identity_false)
        @test session isa StructuredProofSession
        @test length(open_goals(session)) == 1
        @test current_goal(session).id == 1
        @test PSI._structured_same(current_goal(session).target, identity_false)
        @test occursin("Goal 1", render_goal(session))
    end

    # P → P; labels remain outside the theorem statement.
    p_identity = begin_structured_proof(theory, identity_false)
    intro!(p_identity, :h)
    @test current_goal(p_identity).hypotheses == (:h => falsehood,)
    exact!(p_identity, :h)
    id_result = _phase_i_checked(p_identity)
    @test PSI._structured_same(id_result.target, identity_false)
    @test isempty(open_goals(p_identity))
    _phase_i_error(() -> exact!(p_identity, :h), :closed_session)
    @test id_result.step_count == 2
    @test occursin("Kernel-checked", proof_summary(id_result))

    @testset "exact evidence and assumptions" begin
        t, axiom_p = declare_axiom(theory, "phase-i-P", "P", falsehood)
        t, axiom_q = declare_axiom(t, "phase-i-Q", "Q", identity_false)
        exact_session = begin_structured_proof(t, falsehood;
            premises=[:hp => axiom_p])
        @test occursin(":hp", render_context(exact_session))
        exact!(exact_session, :hp)
        exact_result = _phase_i_checked(exact_session)
        @test length(exact_result.artifact.premises) == 1
        @test exact_result.premise_names == (:hp,)

        assumption_session = begin_structured_proof(t, falsehood;
            premises=[:hp => axiom_p])
        assumption!(assumption_session)
        @test PSI._structured_same(finish_structured_proof(assumption_session).target,
            falsehood)

        wrong = begin_structured_proof(t, falsehood;
            premises=[:hq => axiom_q])
        _phase_i_error(() -> exact!(wrong, :hq), :goal_target_mismatch)
        _phase_i_error(() -> exact!(wrong, :missing), :unknown_hypothesis)
        _phase_i_error(() -> assumption!(wrong), :goal_target_mismatch)
        @test length(open_goals(wrong)) == 1

        _phase_i_error(() -> begin_structured_proof(t, falsehood;
            premises=[:same => axiom_p, :same => axiom_q]), :duplicate_name)
        _phase_i_error(() -> begin_structured_proof(t, falsehood;
            premises=[:conj => declare_conjecture(t, "phase-i-conj",
                "Conjecture", falsehood)[2]]), :invalid_evidence)
        _phase_i_error(() -> exact!(begin_structured_proof(t, falsehood), true),
            :invalid_evidence)
        _phase_i_error(() -> exact!(begin_structured_proof(t, falsehood),
            falsehood), :invalid_evidence)
        _phase_i_error(() -> exact!(begin_structured_proof(t, falsehood),
            Judgment(Affirmed)), :invalid_evidence)
        @test axiom_q isa Axiom
    end

    @testset "theorem and checked-artifact evidence" begin
        t, axiom_p = declare_axiom(theory, "phase-i-source-P", "P", falsehood)
        proving = begin_structured_proof(t, falsehood; premises=[:hp => axiom_p])
        exact!(proving, :hp)
        checked = finish_structured_proof(proving).artifact

        artifact_session = begin_structured_proof(t, falsehood;
            premises=[:checked => checked])
        @test occursin(":checked", render_context(artifact_session))
        exact!(artifact_session, :checked)
        inlined = _phase_i_checked(artifact_session)
        @test length(inlined.artifact.premises) == 1
        @test proof_accepted(check_certificate(inlined.artifact.certificate;
            context=ProofContext((falsehood,)), goal=falsehood))

        scoped_artifact_proof = begin_structured_proof(t, identity_false;
            premises=(:unused_root => axiom_p,))
        intro!(scoped_artifact_proof, :inner)
        exact!(scoped_artifact_proof, :inner)
        scoped_artifact = finish_structured_proof(scoped_artifact_proof).artifact
        under_context = begin_structured_proof(t,
            implies_formula(falsehood, identity_false);
            premises=(:scoped => scoped_artifact,))
        intro!(under_context, :outer)
        exact!(under_context, :scoped)
        @test proof_accepted(check_certificate(
            finish_structured_proof(under_context).artifact.certificate;
            context=ProofContext((falsehood,)),
            goal=implies_formula(falsehood, identity_false)))

        theorem_session = begin_structured_proof(t, falsehood;
            premises=[:source => axiom_p])
        exact!(theorem_session, :source)
        theorem_parent, theorem, theorem_result = declare_structured_theorem(
            theorem_session, "phase-i-derived-P", "Derived P")
        @test theorem isa Theorem
        @test verification_class(theorem) === KernelChecked
        @test is_portable(theorem)
        @test theorem_result.artifact.checking_theory_digest == theory_digest(t)

        theorem_use = begin_structured_proof(theorem_parent, falsehood;
            premises=[:derived => theorem])
        exact!(theorem_use, :derived)
        theorem_use_result = _phase_i_checked(theorem_use)
        @test any(premise -> premise isa TheoremPremise,
            theorem_use_result.artifact.premises)

        unrelated = TheorySnapshot()
        _phase_i_error(() -> begin_structured_proof(unrelated, falsehood;
            premises=[:old => checked]), :wrong_theory)
        _phase_i_error(() -> begin_structured_proof(t, falsehood;
            premises=[:trace => FiniteDecisionTrace(())]), :invalid_evidence)
        _phase_i_error(() -> begin_structured_proof(t, falsehood;
            premises=[:result => FiniteDecisionResult(falsehood, checked,
                nothing, true, FiniteDecisionTrace(()))]), :invalid_evidence)
        @test theorem_result.artifact.checking_theory_digest == theory_digest(t)

        set_theory, set_decl = _phase_i_assumed_set(TheorySnapshot(),
            "phase-i-assumption-set")
        set_symbol = formal_symbol(set_decl)
        reflexivity = only(filter(ref -> ref.label === "setoid.reflexivity",
            admission_assumption_refs(set_theory, set_decl)))
        reflexivity_target = setoid_law_formulas(set_symbol).reflexive
        assumption_premise = AdmissionAssumptionPremise(reflexivity)
        assumption_use = begin_structured_proof(set_theory, reflexivity_target;
            premises=[:setoid => assumption_premise])
        exact!(assumption_use, :setoid)
        assumption_artifact = _phase_i_checked(assumption_use).artifact
        @test only(assumption_artifact.premises) isa AdmissionAssumptionPremise
        _phase_i_error(() -> begin_structured_proof(TheorySnapshot(),
            reflexivity_target; premises=[:setoid => assumption_premise]),
            :wrong_theory)
    end

    @testset "goal order, focus, and session ownership" begin
        target = implies_formula(and_formula(falsehood, identity_false),
            and_formula(falsehood, identity_false))
        session = begin_structured_proof(theory, target)
        intro!(session, :h)
        and_intro!(session)
        goals = open_goals(session)
        @test Tuple(goal.id for goal in goals) == (3, 4)
        @test current_goal(session).id == 3
        @test focus_goal!(session, goals[2]).id == 4
        _phase_i_error(() -> focus_goal!(session,
            current_goal(begin_structured_proof(theory, target))), :foreign_goal)
        and_right!(session, :h)
        @test current_goal(session).id == 3
        and_left!(session, :h)
        @test isempty(open_goals(session))
        result = finish_structured_proof(session)
        @test proof_accepted(check_certificate(result.artifact.certificate;
            goal=target))
        @test_throws StructuredProofError current_goal(session)
        _phase_i_error(() -> finish_structured_proof(begin_structured_proof(
            theory, identity_false)), :unfinished_goals)
        @test next_goal!(begin_structured_proof(theory, falsehood)).id == 1

        fact_source = begin_structured_proof(theory, identity_false)
        intro!(fact_source, :session_only)
        copied_fact_summary = only(current_goal(fact_source).hypotheses)
        fact_destination = begin_structured_proof(theory, falsehood)
        _phase_i_error(() -> exact!(fact_destination, :session_only),
            :unknown_hypothesis)
        _phase_i_error(() -> exact!(fact_destination, copied_fact_summary),
            :invalid_evidence)
    end

    @testset "conjunction, disjunction, application, and Bottom" begin
        q = identity_false
        swap_and = implies_formula(and_formula(falsehood, q),
            and_formula(q, falsehood))
        session = begin_structured_proof(theory, swap_and)
        intro!(session, :both)
        and_elim!(session, :hp, :hq, :both)
        @test length(current_goal(session).hypotheses) == 3
        and_intro!(session)
        exact!(session, :hq)
        next_goal!(session)
        exact!(session, :hp)
        result = _phase_i_checked(session)
        @test proof_accepted(check_certificate(result.artifact.certificate;
            goal=swap_and))

        swap_or = implies_formula(or_formula(falsehood, q), or_formula(q, falsehood))
        cases = begin_structured_proof(theory, swap_or)
        intro!(cases, :disj)
        cases!(cases, :disj; left_name=:left_p, right_name=:right_q)
        @test length(open_goals(cases)) == 2
        or_right!(cases)
        exact!(cases, :left_p)
        focus_goal!(cases, open_goals(cases)[1])
        or_left!(cases)
        exact!(cases, :right_q)
        @test proof_accepted(check_certificate(finish_structured_proof(cases).artifact.certificate;
            goal=swap_or))

        have_across_cases_target = implies_formula(falsehood,
            implies_formula(or_formula(falsehood, q), falsehood))
        have_across_cases = begin_structured_proof(theory,
            have_across_cases_target)
        intro!(have_across_cases, :source)
        have!(have_across_cases, :saved_before_cases, falsehood)
        exact!(have_across_cases, :source)
        intro!(have_across_cases, :split)
        cases!(have_across_cases, :split; left_name=:left_case,
            right_name=:right_case)
        exact!(have_across_cases, :saved_before_cases)
        focus_goal!(have_across_cases, open_goals(have_across_cases)[1])
        _phase_i_error(() -> exact!(have_across_cases, :left_case),
            :unknown_hypothesis)
        exact!(have_across_cases, :saved_before_cases)
        @test PSI._structured_same(_phase_i_checked(have_across_cases).target,
            have_across_cases_target)

        or_theory, bottom_axiom = declare_axiom(theory,
            "phase-i-or-bottom", "Bottom premise", falsehood)
        intro_left = begin_structured_proof(or_theory,
            or_formula(falsehood, q); premises=[:hp => bottom_axiom])
        or_left!(intro_left)
        exact!(intro_left, :hp)
        @test PSI._structured_same(finish_structured_proof(intro_left).target,
            or_formula(falsehood, q))

        t, hp = declare_axiom(theory, "phase-i-apply-P", "P", falsehood)
        t, himp = declare_axiom(t, "phase-i-apply-imp", "P implies Q",
            implies_formula(falsehood, q))
        applied = begin_structured_proof(t, q; premises=[:hp => hp, :himp => himp])
        apply!(applied, :himp, :hp)
        @test PSI._structured_same(finish_structured_proof(applied).target, q)

        exfalso = begin_structured_proof(theory,
            implies_formula(falsehood, q))
        intro!(exfalso, :absurd)
        exfalso!(exfalso, :absurd)
        @test PSI._structured_same(finish_structured_proof(exfalso).target,
            implies_formula(falsehood, q))

        contradiction_target = implies_formula(falsehood,
            implies_formula(implies_formula(falsehood, BottomFormula()), BottomFormula()))
        contradiction = begin_structured_proof(theory, contradiction_target)
        intro!(contradiction, :hp)
        intro!(contradiction, :hnotp)
        contradiction!(contradiction, :hp, :hnotp)
        @test PSI._structured_same(finish_structured_proof(contradiction).target,
            contradiction_target)
        _phase_i_error(() -> intro!(begin_structured_proof(theory, falsehood), :h),
            :goal_shape_mismatch)
        _phase_i_error(() -> and_intro!(begin_structured_proof(theory, falsehood)),
            :goal_shape_mismatch)
        _phase_i_error(() -> or_left!(begin_structured_proof(theory, falsehood)),
            :goal_shape_mismatch)
    end

    @testset "bounded quantifiers and eigenvariable scope" begin
        set_theory, set_decl = _phase_i_assumed_set(theory, "phase-i-X")
        X = formal_symbol(set_decl)
        point_theory, point_decl = declare_object(set_theory,
            "phase-i-point", "a")
        a = formal_symbol(point_decl)
        member = membership_formula(a, X)
        point_theory, membership_axiom = declare_axiom(point_theory,
            "phase-i-a-member", "a belongs to X", member)

        forall_id = forall_in(X) do x
            membership_formula(x, X)
        end
        universal = begin_structured_proof(point_theory, forall_id)
        fix!(universal, :x)
        @test current_goal(universal).eigenvariables[1].first === :x
        @test current_goal(universal).eigenvariables[1].second isa ParameterTerm
        @test current_goal(universal).hypotheses[1].first === :x
        exact!(universal, :x)
        universal_result = _phase_i_checked(universal)
        @test universal_result.artifact.certificate.nodes[end] isa ForAllIntroNode

        alpha_x = begin_structured_proof(point_theory, forall_id)
        fix!(alpha_x, :x)
        exact!(alpha_x, :x)
        alpha_y = begin_structured_proof(point_theory, forall_id)
        fix!(alpha_y, :y)
        exact!(alpha_y, :y)
        @test semantic_digest(finish_structured_proof(alpha_x).artifact.target) ==
            semantic_digest(finish_structured_proof(alpha_y).artifact.target)

        all_members = forall_in(X) do x
            membership_formula(x, X)
        end
        point_theory, all_axiom = declare_axiom(point_theory,
            "phase-i-all-members", "all members are members", all_members)
        specialize = begin_structured_proof(point_theory, member;
            premises=[:all => all_axiom, :member => membership_axiom])
        specialize!(specialize, :all, a)
        @test PSI._structured_same(finish_structured_proof(specialize).target, member)

        existential = exists_in(X) do x
            membership_formula(x, X)
        end
        witness = begin_structured_proof(point_theory, existential;
            premises=[:member => membership_axiom])
        exists_intro!(witness, a)
        exact!(witness, :member)
        witness_result = _phase_i_checked(witness)
        @test any(premise -> premise isa TopLevelAxiomPremise,
            witness_result.artifact.premises)
        _phase_i_error(() -> exists_intro!(begin_structured_proof(point_theory,
            existential), a), :invalid_witness)
        _phase_i_error(() -> specialize!(begin_structured_proof(point_theory,
            member; premises=[:all => all_axiom, :member => membership_axiom]),
            :all, DeclaredConstantTerm("phase-i-wrong-kind", SetKind)),
            :invalid_specialization)
        _phase_i_error(() -> exists_intro!(begin_structured_proof(point_theory,
            existential; premises=[:member => membership_axiom]),
            DeclaredConstantTerm("phase-i-wrong-witness-kind", SetKind)),
            :invalid_witness)

        ex_bottom = exists_in(X) do x
            BottomFormula()
        end
        ex_elim_target = implies_formula(ex_bottom, BottomFormula())
        elim = begin_structured_proof(point_theory, ex_elim_target)
        intro!(elim, :hex)
        exists_cases!(elim, :hex; eigen_name=:w, membership_name=:wm,
            body_name=:body)
        @test length(current_goal(elim).hypotheses) == 3
        exact!(elim, :body)
        @test proof_accepted(check_certificate(finish_structured_proof(elim).artifact.certificate;
            goal=ex_elim_target))
    end

    @testset "kernel-faithful bounded formation prevalidation" begin
        formation_theory, domain_decl = _phase_i_assumed_set(theory,
            "phase-i-formation-D")
        formation_theory, other_decl = _phase_i_assumed_set(formation_theory,
            "phase-i-formation-other")
        D, Other = formal_symbol(domain_decl), formal_symbol(other_decl)
        formation_theory, point_decl = declare_object(formation_theory,
            "phase-i-formation-a", "a")
        a = formal_symbol(point_decl)
        member = membership_formula(a, D)
        other_member = membership_formula(a, Other)
        formation_theory, member_axiom = declare_axiom(formation_theory,
            "phase-i-formation-member", "a belongs to D", member)
        formation_theory, other_member_axiom = declare_axiom(formation_theory,
            "phase-i-formation-other-member", "a belongs to Other", other_member)
        all_D = forall_in(D) do x
            membership_formula(x, D)
        end
        formation_theory, all_D_axiom = declare_axiom(formation_theory,
            "phase-i-formation-all-D", "Every member of D belongs to D", all_D)
        formation_theory, bottom_axiom = declare_axiom(formation_theory,
            "phase-i-formation-bottom", "Bottom", BottomFormula())
        existential = exists_in(D) do x
            membership_formula(x, D)
        end
        unqualified = begin_structured_proof(formation_theory, member;
            premises=[:all => all_D_axiom])
        unqualified_before = (current_goal(unqualified).id,
            length(open_goals(unqualified)), unqualified.step_count,
            render_goal(unqualified))
        _phase_i_error(() -> specialize!(unqualified, :all, a),
            :invalid_specialization)
        @test (current_goal(unqualified).id, length(open_goals(unqualified)),
            unqualified.step_count, render_goal(unqualified)) == unqualified_before

        wrong_domain_specialize = begin_structured_proof(formation_theory,
            BottomFormula(); premises=[:all => all_D_axiom,
                :member_of_other => other_member_axiom])
        before_wrong_domain_specialize = (current_goal(wrong_domain_specialize).id,
            wrong_domain_specialize.step_count,
            length(open_goals(wrong_domain_specialize)))
        _phase_i_error(() -> specialize!(wrong_domain_specialize, :qualified,
            :all, a),
            :invalid_specialization)
        @test (current_goal(wrong_domain_specialize).id,
            wrong_domain_specialize.step_count,
            length(open_goals(wrong_domain_specialize))) ==
                before_wrong_domain_specialize

        wrong_domain_witness = begin_structured_proof(formation_theory,
            existential; premises=[:member_of_other => other_member_axiom])
        before_wrong_domain_witness = (current_goal(wrong_domain_witness).id,
            wrong_domain_witness.step_count,
            length(open_goals(wrong_domain_witness)))
        _phase_i_error(() -> exists_intro!(wrong_domain_witness, a),
            :invalid_witness)
        @test (current_goal(wrong_domain_witness).id,
            wrong_domain_witness.step_count,
            length(open_goals(wrong_domain_witness))) == before_wrong_domain_witness

        root_specialize = begin_structured_proof(formation_theory, member;
            premises=[:all => all_D_axiom, :member => member_axiom])
        specialize!(root_specialize, :all, a)
        @test PSI._structured_same(_phase_i_checked(root_specialize).target, member)

        root_witness = begin_structured_proof(formation_theory, existential;
            premises=[:member => member_axiom])
        exists_intro!(root_witness, a)
        exact!(root_witness, :member)
        @test PSI._structured_same(_phase_i_checked(root_witness).target,
            existential)

        bounded_specialize = begin_structured_proof(formation_theory, all_D;
            premises=[:all => all_D_axiom])
        fix!(bounded_specialize, :x)
        x = only(current_goal(bounded_specialize).eigenvariables).second
        specialize!(bounded_specialize, :result, :all, x)
        exact!(bounded_specialize, :result)
        @test PSI._structured_same(_phase_i_checked(bounded_specialize).target,
            all_D)

        bounded_witness_target = forall_in(D) do _x
            exists_in(D) do _y
                BottomFormula()
            end
        end
        bounded_witness = begin_structured_proof(formation_theory,
            bounded_witness_target; premises=[:absurd => bottom_axiom])
        fix!(bounded_witness, :x)
        bounded_x = only(current_goal(bounded_witness).eigenvariables).second
        exists_intro!(bounded_witness, bounded_x)
        exact!(bounded_witness, :absurd)
        @test PSI._structured_same(_phase_i_checked(bounded_witness).target,
            bounded_witness_target)

        derived_specialize = begin_structured_proof(formation_theory, member;
            premises=[:all => all_D_axiom, :absurd => bottom_axiom])
        have!(derived_specialize, :derived_member, member)
        exfalso!(derived_specialize, :absurd)
        before_derived_specialize = (current_goal(derived_specialize).id,
            derived_specialize.step_count, length(open_goals(derived_specialize)))
        _phase_i_error(() -> specialize!(derived_specialize, :all, a),
            :invalid_specialization)
        @test (current_goal(derived_specialize).id, derived_specialize.step_count,
            length(open_goals(derived_specialize))) == before_derived_specialize
        exact!(derived_specialize, :derived_member)
        @test PSI._structured_same(_phase_i_checked(derived_specialize).target,
            member)

        formation_theory, existential_axiom = declare_axiom(formation_theory,
            "phase-i-formation-exists", "An existential proposition", existential)
        derived_witness = begin_structured_proof(formation_theory, existential;
            premises=[:absurd => bottom_axiom, :target => existential_axiom])
        have!(derived_witness, :derived_member, member)
        exfalso!(derived_witness, :absurd)
        before_derived_witness = (current_goal(derived_witness).id,
            derived_witness.step_count, length(open_goals(derived_witness)))
        _phase_i_error(() -> exists_intro!(derived_witness, a), :invalid_witness)
        @test (current_goal(derived_witness).id, derived_witness.step_count,
            length(open_goals(derived_witness))) == before_derived_witness
        exact!(derived_witness, :target)
        @test PSI._structured_same(_phase_i_checked(derived_witness).target,
            existential)

        formation_theory, source_decl = _phase_i_assumed_set(formation_theory,
            "phase-i-formation-source")
        formation_theory, target_decl = _phase_i_assumed_set(formation_theory,
            "phase-i-formation-target")
        formation_theory, map_decl = _phase_i_assumed_map(formation_theory,
            "phase-i-formation-map", source_decl, domain_decl, target_decl)
        f, Y = formal_symbol(map_decl), formal_symbol(target_decl)
        all_Y = forall_in(Y) do y
            membership_formula(y, Y)
        end
        formation_theory, all_Y_axiom = declare_axiom(formation_theory,
            "phase-i-formation-all-Y", "Every member of Y belongs to Y", all_Y)
        map_specialize_target = forall_in(D) do x, context
            membership_formula(map_apply_term(f, x; context), Y)
        end
        map_specialize = begin_structured_proof(formation_theory,
            map_specialize_target; premises=[:all_Y => all_Y_axiom])
        fix!(map_specialize, :x)
        map_x = only(current_goal(map_specialize).eigenvariables).second
        map_x_value = map_apply_term(f, map_x;
            context=FormationContext(membership_formula(map_x, D)))
        specialize!(map_specialize, :map_result_member, :all_Y, map_x_value)
        exact!(map_specialize, :map_result_member)
        @test PSI._structured_same(_phase_i_checked(map_specialize).target,
            map_specialize_target)

        map_witness_target = forall_in(D) do _x
            exists_in(Y) do _y
                BottomFormula()
            end
        end
        map_witness = begin_structured_proof(formation_theory,
            map_witness_target; premises=[:absurd => bottom_axiom])
        fix!(map_witness, :x)
        map_witness_x = only(current_goal(map_witness).eigenvariables).second
        map_witness_value = map_apply_term(f, map_witness_x;
            context=FormationContext(membership_formula(map_witness_x, D)))
        exists_intro!(map_witness, map_witness_value)
        exact!(map_witness, :absurd)
        @test PSI._structured_same(_phase_i_checked(map_witness).target,
            map_witness_target)
    end

    @testset "named have proofs and deep context lifting" begin
        target = identity_false
        session = begin_structured_proof(theory, target)
        intro!(session, :h)
        have!(session, :copy, falsehood)
        _phase_i_error(() -> exact!(session, :copy), :unknown_hypothesis)
        exact!(session, :h)
        exact!(session, :copy)
        result = _phase_i_checked(session)
        @test result.step_count == 4

        repeated_target = implies_formula(falsehood,
            and_formula(falsehood, falsehood))
        repeated = begin_structured_proof(theory, repeated_target)
        intro!(repeated, :h)
        have!(repeated, :saved, falsehood)
        exact!(repeated, :h)
        and_intro!(repeated)
        exact!(repeated, :saved)
        next_goal!(repeated)
        exact!(repeated, :saved)
        @test PSI._structured_same(finish_structured_proof(repeated).target,
            repeated_target)

        nested_target = implies_formula(falsehood,
            implies_formula(identity_false, falsehood))
        nested = begin_structured_proof(theory, nested_target)
        intro!(nested, :outer)
        intro!(nested, :inner)
        have!(nested, :outer_fact, falsehood)
        exact!(nested, :outer)
        exact!(nested, :outer_fact)
        @test proof_accepted(check_certificate(finish_structured_proof(nested).artifact.certificate;
            goal=nested_target))

        deep_tail = falsehood
        for _ in 1:11
            deep_tail = implies_formula(falsehood, deep_tail)
        end
        deep_target = implies_formula(falsehood, deep_tail)
        deep = begin_structured_proof(theory, deep_target)
        intro!(deep, :outer)
        have!(deep, :outer_fact, falsehood)
        exact!(deep, :outer)
        for index in 1:11
            intro!(deep, Symbol("deep_", index))
        end
        @test count(==(:implication), current_goal(deep).path) == 12
        @test length(current_goal(deep).hypotheses) == 13
        exact!(deep, :outer_fact)
        @test PSI._structured_same(_phase_i_checked(deep).target, deep_target)

        duplicate = begin_structured_proof(theory, identity_false)
        intro!(duplicate, :h)
        _phase_i_error(() -> have!(duplicate, :h, falsehood), :duplicate_name)
        @test length(open_goals(duplicate)) == 1
    end

    @testset "structured theorem identity and portable replay" begin
        first_proof = begin_structured_proof(theory, identity_false)
        intro!(first_proof, :first_label)
        exact!(first_proof, :first_label)
        first_theory, first_theorem, _ = declare_structured_theorem(
            first_proof, "phase-i-identity", "Identity")

        second_proof = begin_structured_proof(theory, identity_false)
        intro!(second_proof, :renamed_label)
        have!(second_proof, :copy, falsehood)
        exact!(second_proof, :renamed_label)
        exact!(second_proof, :copy)
        second_theory, second_theorem, _ = declare_structured_theorem(
            second_proof, "phase-i-identity", "Identity")
        @test semantic_digest(first_theorem) == semantic_digest(second_theorem)
        @test verification_class(first_theorem) === KernelChecked
        @test first_theory.digest == second_theory.digest
        bytes = encode_bundle(TheoryBundle(first_theory))
        replayed = replay_bundle(bytes)
        @test encode_bundle(replayed) == bytes
        @test theory_digest(replayed.theory) == theory_digest(first_theory)
        @test any(entry -> entry.declaration isa Theorem,
            theory_entries(replayed.theory))
        @test PSI._structured_same(first_theorem.statement, identity_false)
        rendered = begin_structured_proof(theory, identity_false)
        intro!(rendered, :h)
        exact!(rendered, :h)
        finish_structured_proof(rendered)
        @test render_proof_state(rendered) == "Proof finalized."
    end

    @testset "public API research corpus and fresh replay" begin
        corpus = PhaseIResearchCorpus.build_corpus()
        all_theorems = (corpus.logic..., corpus.set..., corpus.map...,
            corpus.relation..., corpus.descent...,
            corpus.finite.positive[2], corpus.finite.negative[2])
        @test length(all_theorems) == 14
        @test all(theorem -> theorem isa Theorem, all_theorems)
        @test all(theorem -> verification_class(theorem) === KernelChecked,
            all_theorems)
        @test all(theorem -> is_portable(theorem), all_theorems)
        @test PSI._structured_same(statement(corpus.set[2]),
            corpus.meaningful_set_target)
        @test corpus.meaningful_set_target isa ForAllInFormula
        @test corpus.meaningful_set_target.body isa ImpliesFormula
        @test corpus.meaningful_set_target.body.antecedent isa AndFormula
        @test corpus.relation[2] isa Theorem
        @test corpus.descent[1] isa Theorem
        @test declaration_ref(corpus.descent[1]) in
            PSI.theorem_dependencies(corpus.theory, corpus.descent[2])
        @test any(ref -> ref.label === "setoid.reflexivity",
            explain(corpus.theory, corpus.descent[2]).admission_assumptions)
        corpus_source = read(joinpath(@__DIR__, "..", "examples",
            "phase_i_research_corpus.jl"), String)
        @test !any(token -> occursin(token, corpus_source),
            ("ProofCertificate(", "HypothesisNode(", "ForAllIntroNode(",
                "ExistsIntroNode(", "checked_proof("))
        @test corpus.partial_map_full_right_identity ===
            :rejected_for_different_full_sources
        @test corpus.finite.decision.search_complete
        @test corpus.finite.decision.proof !== nothing
        @test corpus.finite.decision.refutation !== nothing
        @test PSI._structured_same(statement(corpus.finite.negative[2]),
            not_formula(statement(corpus.finite.positive[2])))
        @test any(ref -> ref.label === "setoid.reflexivity",
            explain(corpus.theory, corpus.map[1]).admission_assumptions)
        @test any(entry -> entry.declaration isa Theorem,
            theory_entries(corpus.theory))
        rebuilt = PhaseIResearchCorpus.build_corpus()
        @test rebuilt.theory.digest == corpus.theory.digest
        @test PSI._structured_same(statement(rebuilt.set[2]),
            corpus.meaningful_set_target)
        @test _phase_i_fresh_replay(corpus)
    end
end
