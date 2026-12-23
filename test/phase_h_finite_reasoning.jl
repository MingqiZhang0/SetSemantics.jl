using Test
using SetSemantics

const PH = SetSemantics

function _phase_h_assumed_set(theory::TheorySnapshot, key::String)
    candidate = set_candidate(theory, key, key, ObjectKind)
    obligations = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return admit_mathematical(theory, candidate, obligations)
end

function _phase_h_replay(proof::CheckedProofArtifact)
    premises = Tuple(PH._resolve_proof_premise(proof.checking_theory, premise)
        for premise in proof.premises)
    return proof_accepted(check_certificate(proof.certificate;
        context=ProofContext(premises), goal=proof.target))
end

function _phase_h_expand_atoms(formula::FormalFormula,
        presentations::Tuple)
    result = FormalFormula[]
    function visit(node::FormalFormula)
        if node isa Union{ForAllInFormula,ExistsInFormula}
            presentation = findfirst(item -> PH._ir_equal(
                item.formation_ambient, node.domain), presentations)
            presentation === nothing && return
            finite = presentations[presentation]
            for representative in finite.representatives
                visit(substitute_bound(node.body, representative))
            end
        elseif node isa AndFormula || node isa OrFormula
            visit(node.left)
            visit(node.right)
        elseif node isa ImpliesFormula
            visit(node.antecedent)
            visit(node.consequent)
        elseif node isa ElementEqualityFormula || node isa RelationFormula ||
                node isa MembershipFormula || node isa SubsetFormula
            any(old -> PH._ir_equal(old, node), result) || push!(result, node)
        end
        return nothing
    end
    visit(formula)
    return Tuple(result)
end

function _phase_h_respectfulness_obligations(formula::FormalFormula,
        presentations::Tuple)
    result = FormalFormula[]
    function visit(node::FormalFormula)
        if node isa Union{ForAllInFormula,ExistsInFormula}
            presentation_index = findfirst(item -> PH._ir_equal(
                item.formation_ambient, node.domain), presentations)
            presentation_index === nothing && return
            presentation = presentations[presentation_index]
            schema = PH._finite_schema_from_body(node.domain,
                node.binder_kind, node.body)
            obligation = finite_predicate_respectfulness_formula(
                presentation, schema)
            any(old -> PH._ir_equal(old, obligation), result) ||
                push!(result, obligation)
            for representative in presentation.representatives
                visit(substitute_bound(node.body, representative))
            end
        elseif node isa AndFormula || node isa OrFormula
            visit(node.left)
            visit(node.right)
        elseif node isa ImpliesFormula
            visit(node.antecedent)
            visit(node.consequent)
        end
        return nothing
    end
    visit(formula)
    return Tuple(result)
end

function _phase_h_map_atom_truth(atom::FormalFormula, map::FormalTerm;
        constant::Bool=false)
    atom isa ElementEqualityFormula || return nothing
    left, right = atom.left, atom.right
    left_application = left isa PH.MapApplicationTerm
    right_application = right isa PH.MapApplicationTerm
    if left_application && right_application
        PH._ir_equal(left.map, map) && PH._ir_equal(right.map, map) ||
            return nothing
        return constant || PH._ir_equal(left.argument, right.argument)
    elseif left_application
        PH._ir_equal(left.map, map) || return nothing
        return PH._ir_equal(left.argument, right)
    elseif right_application
        PH._ir_equal(right.map, map) || return nothing
        return PH._ir_equal(left, right.argument)
    end
    return PH._ir_equal(left, right)
end

function _phase_h_add_atom_axioms(theory::TheorySnapshot,
        atoms::Tuple, truth::Function, key_prefix::String;
        formation_evidence::Tuple=())
    evidence = FiniteAtomicEvidence[]
    serial = 0
    for atom in atoms
        value = truth(atom)
        value === nothing && continue
        proposition = value ? atom : not_formula(atom)
        any(item -> PH._ir_equal(item.proposition, proposition), evidence) &&
            continue
        serial += 1
        theory, axiom = declare_axiom(theory,
            "$(key_prefix)-$(serial)", "finite case evidence $(serial)",
            proposition)
        push!(evidence, FiniteAtomicEvidence(axiom; formation_evidence))
    end
    return theory, Tuple(evidence)
end

function _phase_h_add_respectfulness_axioms(theory::TheorySnapshot,
        obligations::Tuple, key_prefix::String)
    evidence = Axiom[]
    serial = 0
    for obligation in obligations
        serial += 1
        theory, axiom = declare_axiom(theory,
            "$(key_prefix)-$(serial)", "finite respectfulness $(serial)",
            obligation)
        push!(evidence, axiom)
    end
    return theory, Tuple(evidence)
end

function _phase_h_admit_map(theory::TheorySnapshot, key::String,
        source::SetDeclaration, actual_domain::SetDeclaration,
        target::SetDeclaration)
    candidate = map_candidate(theory, key, key, source, actual_domain, target)
    obligations = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return declare_map(theory, key, key, source, actual_domain, target,
        obligations)
end

function _phase_h_admit_relation(theory::TheorySnapshot, key::String,
        left::SetDeclaration, right::SetDeclaration)
    candidate = relation_candidate(theory, key, key, left, right)
    obligations = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return declare_relation(theory, key, key, left, right, obligations)
end

@testset "Phase H certified finite reasoning" begin
    theory = TheorySnapshot()
    theory, X_decl = _phase_h_assumed_set(theory, "phase-h-X")
    theory, Y_decl = _phase_h_assumed_set(theory, "phase-h-Y")
    theory, a_decl = declare_object(theory, "phase-h-a", "a")
    theory, b_decl = declare_object(theory, "phase-h-b", "b")
    X, Y = formal_symbol(X_decl), formal_symbol(Y_decl)
    a, b = formal_symbol(a_decl), formal_symbol(b_decl)

    qa, qb = membership_formula(a, X), membership_formula(b, X)
    theory, qa_axiom = declare_axiom(theory, "phase-h-a-in-X", "a in X", qa)
    theory, qb_axiom = declare_axiom(theory, "phase-h-b-in-X", "b in X", qb)
    enumerator = finite_set(X, a, b; context=FormationContext(qa, qb))
    presentation_formula = finite_presentation_formula(X, enumerator)
    theory, presentation_axiom = declare_axiom(theory, "phase-h-X-presentation",
        "X has the listed finite presentation", presentation_formula)
    presentation = certify_finite_presentation(theory, X, enumerator,
        presentation_axiom; qualification_evidence=(qa_axiom, qb_axiom))

    builder_calls = Ref(0)
    schema = finite_predicate_schema((x, _) -> begin
        builder_calls[] += 1
        membership_formula(x, Y)
    end, X)
    @test builder_calls[] == 1
    @test finite_predicate_case_obligations(presentation, schema) ==
        (finite_predicate_case_formula(schema, a),
            finite_predicate_case_formula(schema, b))

    respectfulness_formula = finite_predicate_respectfulness_formula(
        presentation, schema)
    case_a, case_b = finite_predicate_case_obligations(presentation, schema)
    theory, respectfulness = declare_axiom(theory, "phase-h-respectfulness",
        "P respects contextual equality", respectfulness_formula)
    theory, positive_a = declare_axiom(theory, "phase-h-positive-a", "P(a)",
        case_a)
    theory, positive_b = declare_axiom(theory, "phase-h-positive-b", "P(b)",
        case_b)
    theory, negative_a = declare_axiom(theory, "phase-h-negative-a", "not P(a)",
        not_formula(case_a))
    theory, negative_b = declare_axiom(theory, "phase-h-negative-b", "not P(b)",
        not_formula(case_b))
    theory, bottom_axiom = declare_axiom(theory, "phase-h-bottom", "Bottom",
        BottomFormula())
    presentation = certify_finite_presentation(theory, X, enumerator,
        presentation_axiom; qualification_evidence=(qa_axiom, qb_axiom))

    @test_throws ArgumentError certify_finite_presentation(theory, X,
        enumerator, qa_axiom; qualification_evidence=(qa_axiom, qb_axiom))
    @test_throws Exception certify_finite_presentation(TheorySnapshot(), X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    @test_throws ArgumentError finite_compile_exists(presentation, schema, a,
        positive_b)
    @test_throws ArgumentError finite_compile_forall_exhaustive(presentation,
        schema, (positive_a, positive_b), negative_a)

    duplicate_enumerator = finite_set(X, a, a; context=FormationContext(qa))
    duplicate_formula = finite_presentation_formula(X, duplicate_enumerator)
    theory, duplicate_axiom = declare_axiom(theory, "phase-h-duplicate-presentation",
        "duplicate representatives are permitted", duplicate_formula)
    presentation = certify_finite_presentation(theory, X, enumerator,
        presentation_axiom; qualification_evidence=(qa_axiom, qb_axiom))
    duplicate_presentation = certify_finite_presentation(theory, X,
        duplicate_enumerator, duplicate_axiom;
        qualification_evidence=(qa_axiom,))
    @test duplicate_presentation.representatives == (a, a)
    @test finite_presentation_formula(X, enumerator).right isa ForAllInFormula

    exists_proof = finite_compile_exists(presentation, schema, a, positive_a)
    forall_counterexample = finite_compile_forall_refutation(presentation,
        schema, a, negative_a)
    forall_proof = finite_compile_forall_exhaustive(presentation, schema,
        (positive_a, positive_b), respectfulness)
    exists_refutation = finite_compile_exists_refutation(presentation, schema,
        (negative_a, negative_b), respectfulness)
    @test _phase_h_replay(exists_proof)
    @test _phase_h_replay(forall_counterexample)
    @test _phase_h_replay(forall_proof)
    @test _phase_h_replay(exists_refutation)
    @test forall_counterexample.target == not_formula(
        PH._finite_quantified_formula(presentation, schema, true))
    @test exists_refutation.target == not_formula(
        PH._finite_quantified_formula(presentation, schema, false))

    env = FiniteDecisionEnvironment(theory; presentations=(presentation,),
        atomic_evidence=(FiniteAtomicEvidence(positive_a),
            FiniteAtomicEvidence(positive_b), FiniteAtomicEvidence(negative_a),
            FiniteAtomicEvidence(negative_b), FiniteAtomicEvidence(bottom_axiom)),
        respectfulness_evidence=(respectfulness,))
    universal_result = finite_decide_forall(presentation, schema, env)
    existential_result = finite_decide_exists(presentation, schema, env)
    @test PH._finite_status(universal_result) === :both
    @test PH._finite_status(existential_result) === :both
    @test universal_result.search_complete
    @test existential_result.search_complete
    @test PH._ir_equal(first(finite_counterexample(universal_result)), a)
    @test PH._ir_equal(first(finite_witness(existential_result)), a)

    positive_theory, positive_theorem = finite_declare_theorem(theory,
        universal_result, "phase-h-finite-positive", "Finite positive theorem")
    negative_theory, negative_theorem = finite_declare_theorem(theory,
        universal_result, "phase-h-finite-negative", "Finite refutation theorem";
        direction=:refutation)
    @test statement(positive_theorem) == universal_result.target
    @test statement(negative_theorem) == not_formula(universal_result.target)
    positive_bundle = encode_bundle(TheoryBundle(positive_theory))
    negative_bundle = encode_bundle(TheoryBundle(negative_theory))
    @test encode_bundle(replay_bundle(positive_bundle)) == positive_bundle
    @test encode_bundle(replay_bundle(negative_bundle)) == negative_bundle

    no_respectfulness = FiniteDecisionEnvironment(theory;
        presentations=(presentation,),
        atomic_evidence=(FiniteAtomicEvidence(positive_a),
            FiniteAtomicEvidence(positive_b), FiniteAtomicEvidence(negative_a),
            FiniteAtomicEvidence(negative_b)))
    no_respect_universal = finite_decide_forall(presentation, schema,
        no_respectfulness)
    no_respect_existential = finite_decide_exists(presentation, schema,
        no_respectfulness)
    @test no_respect_universal.proof === nothing
    @test no_respect_universal.refutation !== nothing
    @test no_respect_existential.proof !== nothing
    @test no_respect_existential.refutation === nothing

    universal_formula = forall_in(X; kind=ObjectKind) do x, _
        membership_formula(x, Y)
    end
    existential_formula = exists_in(X; kind=ObjectKind) do x, _
        membership_formula(x, Y)
    end
    partial_env = FiniteDecisionEnvironment(theory; atomic_evidence=(
        FiniteAtomicEvidence(qa_axiom), FiniteAtomicEvidence(qb_axiom),
        FiniteAtomicEvidence(positive_a), FiniteAtomicEvidence(positive_b),
        FiniteAtomicEvidence(negative_a), FiniteAtomicEvidence(negative_b)))
    partial_universal = finite_decide_formula(universal_formula, partial_env)
    partial_existential = finite_decide_formula(existential_formula, partial_env)
    @test partial_universal.proof === nothing
    @test partial_universal.refutation !== nothing
    @test partial_existential.proof !== nothing
    @test partial_existential.refutation === nothing
    @test !partial_universal.search_complete
    @test !partial_existential.search_complete

    no_witness_env = FiniteDecisionEnvironment(theory; atomic_evidence=(
        FiniteAtomicEvidence(qa_axiom), FiniteAtomicEvidence(qb_axiom),
        FiniteAtomicEvidence(negative_a), FiniteAtomicEvidence(negative_b)))
    no_witness = finite_decide_formula(existential_formula, no_witness_env)
    @test no_witness.proof === nothing
    @test no_witness.refutation === nothing
    @test !no_witness.search_complete

    budget_witness = finite_decide_formula(existential_formula, partial_env;
        budget=FiniteReasoningBudget(max_cases=1))
    budget_counterexample = finite_decide_formula(universal_formula, partial_env;
        budget=FiniteReasoningBudget(max_cases=1))
    @test budget_witness.proof !== nothing
    @test !budget_witness.search_complete
    @test budget_counterexample.refutation !== nothing
    @test !budget_counterexample.search_complete
    exhausted = finite_decide_formula(universal_formula, partial_env;
        budget=FiniteReasoningBudget(max_cases=0))
    @test exhausted.proof === nothing && exhausted.refutation === nothing
    @test !exhausted.search_complete

    bottom_result = finite_decide_formula(BottomFormula(), env)
    @test PH._finite_status(bottom_result) === :both
    unknown_atom = finite_decide_formula(subset_formula(X, Y), env)
    @test PH._finite_status(unknown_atom) === :unknown

    both_and = finite_decide_formula(and_formula(case_a, case_b), env)
    both_or = finite_decide_formula(or_formula(case_a, case_b), env)
    both_implication = finite_decide_formula(implies_formula(case_a, case_b), env)
    @test PH._finite_status(both_and) === :both
    @test PH._finite_status(both_or) === :both
    @test PH._finite_status(both_implication) === :both
    free_term = ParameterTerm("phase-h-open", ObjectKind)
    @test_throws ArgumentError finite_decide_formula(
        membership_formula(free_term, Y), env)

    empty_enumerator = empty_set(X)
    empty_presentation = certify_structural_finite_set(theory, empty_enumerator)
    empty_universal = finite_compile_forall_exhaustive(empty_presentation, schema, ())
    empty_exists_refutation = finite_compile_exists_refutation(
        empty_presentation, schema, ())
    @test _phase_h_replay(empty_universal)
    @test _phase_h_replay(empty_exists_refutation)
    empty_env = FiniteDecisionEnvironment(theory;
        presentations=(empty_presentation,))
    @test finite_decide_forall(empty_presentation, schema, empty_env).proof !== nothing
    @test finite_decide_exists(empty_presentation, schema, empty_env).refutation !== nothing

    bounded_set = singleton_set(X, a; context=FormationContext(qa))
    bounded_enumerator = finite_set(X, a; context=FormationContext(qa))
    bounded_formula = finite_presentation_formula(bounded_set, bounded_enumerator)
    theory, bounded_axiom = declare_axiom(theory, "phase-h-bounded-presentation",
        "bounded finite presentation", bounded_formula)
    bounded_presentation = certify_finite_presentation(theory, bounded_set,
        bounded_enumerator, bounded_axiom; qualification_evidence=(qa_axiom,))
    bounded_respectfulness_formula = finite_predicate_respectfulness_formula(
        bounded_presentation, schema)
    theory, bounded_respectfulness = declare_axiom(theory,
        "phase-h-bounded-respectfulness", "bounded P respects equality",
        bounded_respectfulness_formula)
    bounded_presentation = certify_finite_presentation(theory, bounded_set,
        bounded_enumerator, bounded_axiom; qualification_evidence=(qa_axiom,))
    bounded_forall = finite_compile_forall_exhaustive(bounded_presentation,
        schema, (positive_a,), bounded_respectfulness)
    bounded_exists = finite_compile_exists(bounded_presentation, schema, a,
        positive_a)
    bounded_forall_refutation = finite_compile_forall_refutation(
        bounded_presentation, schema, a, negative_a)
    bounded_exists_refutation = finite_compile_exists_refutation(
        bounded_presentation, schema, (negative_a,), bounded_respectfulness)
    @test _phase_h_replay(bounded_forall)
    @test _phase_h_replay(bounded_exists)
    @test _phase_h_replay(bounded_forall_refutation)
    @test _phase_h_replay(bounded_exists_refutation)

    @test_throws ArgumentError FiniteDecisionEnvironment(TheorySnapshot();
        presentations=(presentation,))
    @test_throws MethodError finite_decide_formula(case_a, true)
    map = formal_map("phase-h-map", X, X, Y)
    @test finite_decide_map_injective(map, env).target == map_injective_formula(map)
    relation = formal_relation("phase-h-relation", X, X)
    @test finite_decide_relation_symmetric(relation, env).target ==
        relation_symmetric_formula(relation)

    # Exact presentation/evidence mutation checks.
    theory, a_in_Y = declare_axiom(theory, "phase-h-a-in-Y",
        "a is in Y", membership_formula(a, Y))
    theory, b_in_Y = declare_axiom(theory, "phase-h-b-in-Y",
        "b is in Y", membership_formula(b, Y))
    y_enumerator = finite_set(Y, a, b; context=FormationContext(
        statement(a_in_Y), statement(b_in_Y)))
    y_presentation_formula = finite_presentation_formula(Y, y_enumerator)
    theory, y_presentation_axiom = declare_axiom(theory,
        "phase-h-Y-presentation", "Y has the listed finite presentation",
        y_presentation_formula)
    @test_throws ArgumentError certify_finite_presentation(theory, X,
        y_enumerator, y_presentation_axiom;
        qualification_evidence=(a_in_Y, b_in_Y))
    @test_throws ArgumentError certify_finite_presentation(theory, Y,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    @test_throws ArgumentError certify_finite_presentation(theory, X,
        finite_set(Y, a, b; context=FormationContext(statement(a_in_Y),
            statement(b_in_Y))), y_presentation_axiom;
        qualification_evidence=(a_in_Y, b_in_Y))
    theory, soundness_only = declare_axiom(theory,
        "phase-h-soundness-only", "listed elements are members",
        presentation_formula.left)
    theory, coverage_only = declare_axiom(theory,
        "phase-h-coverage-only", "listed elements cover the set",
        presentation_formula.right)
    @test_throws ArgumentError certify_finite_presentation(theory, X,
        enumerator, soundness_only;
        qualification_evidence=(qa_axiom, qb_axiom))
    @test_throws ArgumentError certify_finite_presentation(theory, X,
        enumerator, coverage_only;
        qualification_evidence=(qa_axiom, qb_axiom))
    @test_throws ArgumentError FiniteAtomicEvidence(case_b, positive_a)
    @test_throws MethodError FiniteAtomicEvidence(true)
    @test_throws ArgumentError FiniteDecisionEnvironment(theory;
        atomic_evidence=(true,))

    current_presentation = certify_finite_presentation(theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    wrong_schema = finite_predicate_schema((x, _) -> membership_formula(x, X), X)
    wrong_respect_formula = finite_predicate_respectfulness_formula(
        current_presentation, wrong_schema)
    theory, wrong_respect = declare_axiom(theory,
        "phase-h-wrong-respectfulness", "different predicate is respectful",
        wrong_respect_formula)
    current_presentation = certify_finite_presentation(theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    @test_throws ArgumentError finite_compile_forall_exhaustive(
        current_presentation, schema, (positive_a, positive_b), wrong_respect)

    # A full, finite search can still finish with neither direction known.
    undecided_env = FiniteDecisionEnvironment(theory;
        presentations=(current_presentation,))
    undecided_finite = finite_decide_formula(universal_formula, undecided_env)
    @test undecided_finite.proof === nothing
    @test undecided_finite.refutation === nothing
    @test undecided_finite.search_complete

    # Duplicates and presentation order remain visible to deterministic search.
    current_duplicate = certify_finite_presentation(theory, X,
        duplicate_enumerator, duplicate_axiom;
        qualification_evidence=(qa_axiom,))
    duplicate_env = FiniteDecisionEnvironment(theory;
        presentations=(current_duplicate,),
        atomic_evidence=(FiniteAtomicEvidence(positive_a),),
        respectfulness_evidence=(respectfulness,))
    duplicate_search = finite_decide_exists(current_duplicate, schema,
        duplicate_env)
    @test duplicate_search.search_complete
    @test count(event -> event.kind === :case, duplicate_search.trace.events) == 2
    @test PH._ir_equal(first(finite_witness(duplicate_search)), a)

    reverse_enumerator = finite_set(X, b, a; context=FormationContext(qb, qa))
    reverse_formula = finite_presentation_formula(X, reverse_enumerator)
    theory, reverse_axiom = declare_axiom(theory,
        "phase-h-reversed-presentation", "reversed presentation", reverse_formula)
    reversed_presentation = certify_finite_presentation(theory, X,
        reverse_enumerator, reverse_axiom;
        qualification_evidence=(qb_axiom, qa_axiom))
    reversed_env = FiniteDecisionEnvironment(theory;
        presentations=(reversed_presentation,),
        atomic_evidence=(FiniteAtomicEvidence(positive_a),
            FiniteAtomicEvidence(positive_b)),
        respectfulness_evidence=(respectfulness,))
    reversed_search = finite_decide_exists(reversed_presentation, schema,
        reversed_env)
    @test reversed_search.search_complete
    @test PH._ir_equal(first(finite_witness(reversed_search)), b)

    deeper = case_a
    for _ in 1:20
        deeper = and_formula(deeper, case_b)
    end
    deep_budget_result = finite_decide_formula(deeper, env;
        budget=FiniteReasoningBudget(max_formula_nodes=8, max_depth=6))
    @test deep_budget_result.proof === nothing
    @test !deep_budget_result.search_complete
    size_budget_result = finite_decide_forall(reversed_presentation, schema,
        FiniteDecisionEnvironment(theory;
            presentations=(reversed_presentation,));
        budget=FiniteReasoningBudget(max_presentation_size=1))
    @test !size_budget_result.search_complete

    # Generate exact atom and respectfulness evidence for Phase G properties.
    theory, identity_map_declaration = _phase_h_admit_map(theory,
        "phase-h-identity-map", X_decl, X_decl, X_decl)
    identity_map = formal_symbol(identity_map_declaration)
    theory, identity_relation_declaration = _phase_h_admit_relation(theory,
        "phase-h-identity-relation", X_decl, X_decl)
    identity_relation = formal_symbol(identity_relation_declaration)
    map_injective_target = map_injective_formula(identity_map)
    map_surjective_target = map_surjective_formula(identity_map)
    equivalence_target = equivalence_relation_formula(identity_relation)
    property_targets = (map_injective_target, map_surjective_target,
        equivalence_target)
    property_atoms = FormalFormula[]
    property_respectfulness = FormalFormula[]
    for target in property_targets
        append!(property_atoms, _phase_h_expand_atoms(target,
            (current_presentation,)))
        append!(property_respectfulness,
            _phase_h_respectfulness_obligations(target,
                (current_presentation,)))
    end
    property_atoms_tuple = Tuple(property_atoms)
    property_truth = atom -> begin
        atom isa ElementEqualityFormula &&
            return _phase_h_map_atom_truth(atom, identity_map)
        atom isa RelationFormula && PH._ir_equal(atom.relation,
            identity_relation) && return PH._ir_equal(atom.left, atom.right)
        return nothing
    end
    theory, property_atomic_evidence = _phase_h_add_atom_axioms(theory,
        property_atoms_tuple, property_truth, "phase-h-property-atom";
        formation_evidence=(qa_axiom, qb_axiom))
    theory, property_respectfulness_evidence =
        _phase_h_add_respectfulness_axioms(theory,
            Tuple(property_respectfulness), "phase-h-property-respect")
    current_presentation = certify_finite_presentation(theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))

    base_atomic_evidence = (FiniteAtomicEvidence(positive_a),
        FiniteAtomicEvidence(positive_b), FiniteAtomicEvidence(negative_a),
        FiniteAtomicEvidence(negative_b), FiniteAtomicEvidence(bottom_axiom),
        property_atomic_evidence...)
    base_respectfulness_evidence = (respectfulness,
        property_respectfulness_evidence...)
    property_environment = FiniteDecisionEnvironment(theory;
        presentations=(current_presentation,),
        atomic_evidence=base_atomic_evidence,
        respectfulness_evidence=base_respectfulness_evidence)
    identity_injective = finite_decide_map_injective(identity_map,
        property_environment)
    identity_surjective = finite_decide_map_surjective(identity_map,
        property_environment)
    identity_equivalence = finite_decide_equivalence_relation(identity_relation,
        property_environment)
    @test identity_injective.proof !== nothing
    @test identity_surjective.proof !== nothing
    @test identity_equivalence.proof !== nothing
    @test PH._ir_equal(identity_injective.target, map_injective_target)
    @test PH._ir_equal(identity_equivalence.target, equivalence_target)

    theory, constant_map_declaration = _phase_h_admit_map(theory,
        "phase-h-constant-map", X_decl, X_decl, X_decl)
    constant_map = formal_symbol(constant_map_declaration)
    constant_target = map_injective_formula(constant_map)
    constant_atoms = _phase_h_expand_atoms(constant_target,
        (current_presentation,))
    constant_truth = atom -> _phase_h_map_atom_truth(atom, constant_map;
        constant=true)
    theory, constant_evidence = _phase_h_add_atom_axioms(theory,
        constant_atoms, constant_truth, "phase-h-constant-atom";
        formation_evidence=(qa_axiom, qb_axiom))
    current_presentation = certify_finite_presentation(theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    constant_env = FiniteDecisionEnvironment(theory;
        presentations=(current_presentation,),
        atomic_evidence=(base_atomic_evidence..., constant_evidence...),
        respectfulness_evidence=base_respectfulness_evidence)
    constant_noninjective = finite_decide_map_injective(constant_map,
        constant_env)
    @test constant_noninjective.refutation !== nothing
    @test finite_counterexample(constant_noninjective) !== nothing

    theory, asymmetric_relation_declaration = _phase_h_admit_relation(theory,
        "phase-h-asymmetric-relation", X_decl, X_decl)
    asymmetric_relation = formal_symbol(asymmetric_relation_declaration)
    asymmetric_target = relation_symmetric_formula(asymmetric_relation)
    asymmetric_atoms = _phase_h_expand_atoms(asymmetric_target,
        (current_presentation,))
    asymmetric_truth = atom -> begin
        atom isa RelationFormula && PH._ir_equal(atom.relation,
            asymmetric_relation) || return nothing
        PH._ir_equal(atom.left, a) && PH._ir_equal(atom.right, b) &&
            return true
        PH._ir_equal(atom.left, b) && PH._ir_equal(atom.right, a) &&
            return false
        return nothing
    end
    theory, asymmetric_evidence = _phase_h_add_atom_axioms(theory,
        asymmetric_atoms, asymmetric_truth, "phase-h-asymmetric-atom";
        formation_evidence=(qa_axiom, qb_axiom))
    current_presentation = certify_finite_presentation(theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    asymmetric_env = FiniteDecisionEnvironment(theory;
        presentations=(current_presentation,),
        atomic_evidence=(base_atomic_evidence..., asymmetric_evidence...),
        respectfulness_evidence=base_respectfulness_evidence)
    asymmetric_result = finite_decide_relation_symmetric(asymmetric_relation,
        asymmetric_env)
    @test asymmetric_result.refutation !== nothing
    @test PH._ir_equal(asymmetric_result.target, asymmetric_target)

    # Chain ordinary H-generated theorems so one portable bundle contains both
    # positive and negative finite results, plus map and relation properties.
    theorem_theory = theory
    theorem_ids = String[]
    function theorem_environment(snapshot)
        exact_presentation = certify_finite_presentation(snapshot, X,
            enumerator, presentation_axiom;
            qualification_evidence=(qa_axiom, qb_axiom))
        return FiniteDecisionEnvironment(snapshot;
            presentations=(exact_presentation,),
            atomic_evidence=(base_atomic_evidence..., constant_evidence...,
                asymmetric_evidence...),
            respectfulness_evidence=base_respectfulness_evidence)
    end
    env_for_theorem = theorem_environment(theorem_theory)
    theorem_presentation = certify_finite_presentation(theorem_theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    decision = finite_decide_forall(theorem_presentation, schema,
        env_for_theorem)
    theorem_theory, theorem = finite_declare_theorem(theorem_theory, decision,
        "phase-h-replay-universal", "H universal theorem")
    push!(theorem_ids, semantic_id(theorem))

    env_for_theorem = theorem_environment(theorem_theory)
    theorem_presentation = certify_finite_presentation(theorem_theory, X,
        enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom))
    decision = finite_decide_exists(theorem_presentation, schema,
        env_for_theorem)
    theorem_theory, theorem = finite_declare_theorem(theorem_theory, decision,
        "phase-h-replay-existential", "H existential theorem")
    push!(theorem_ids, semantic_id(theorem))

    env_for_theorem = theorem_environment(theorem_theory)
    decision = finite_decide_forall(certify_finite_presentation(theorem_theory,
        X, enumerator, presentation_axiom;
        qualification_evidence=(qa_axiom, qb_axiom)), schema, env_for_theorem)
    theorem_theory, theorem = finite_declare_theorem(theorem_theory, decision,
        "phase-h-replay-refutation", "H universal refutation theorem";
        direction=:refutation)
    push!(theorem_ids, semantic_id(theorem))

    env_for_theorem = theorem_environment(theorem_theory)
    decision = finite_decide_map_injective(identity_map, env_for_theorem)
    theorem_theory, theorem = finite_declare_theorem(theorem_theory, decision,
        "phase-h-replay-map", "H map injectivity theorem")
    push!(theorem_ids, semantic_id(theorem))

    env_for_theorem = theorem_environment(theorem_theory)
    decision = finite_decide_relation_symmetric(asymmetric_relation,
        env_for_theorem)
    theorem_theory, theorem = finite_declare_theorem(theorem_theory, decision,
        "phase-h-replay-relation", "H relation symmetry refutation";
        direction=:refutation)
    push!(theorem_ids, semantic_id(theorem))

    replay_bytes = encode_bundle(TheoryBundle(theorem_theory))
    replay_bundle_in_process = replay_bundle(replay_bytes)
    @test theory_digest(replay_bundle_in_process.theory) ==
        theory_digest(theorem_theory)
    @test encode_bundle(replay_bundle_in_process) == replay_bytes
    expected_metadata = join((begin
        declaration = lookup(theorem_theory, id)
        direct_refs = sort([ref.semantic_id for ref in dependencies(declaration)])
        join((id, string(semantic_digest(statement(declaration))),
            join(direct_refs, ",")), "|")
    end for id in theorem_ids), ";")
    mktempdir() do directory
        artifact_path = joinpath(directory, "phase-h.bundle")
        write(artifact_path, replay_bytes)
        isolated_depot = joinpath(directory, "depot")
        expected_theory_digest = string(theory_digest(theorem_theory))
        script = "using SetSemantics; bytes=read(ARGS[1]); result=replay_bundle(bytes); " *
            "string(theory_digest(result.theory))==ARGS[2] || error(\"theory digest mismatch\"); " *
            "items=split(ARGS[3], ';'); all(item -> begin fields=split(item, '|'; keepempty=true); " *
            "d=lookup(result.theory,fields[1]); d !== nothing && " *
            "verification_class(d) === KernelChecked && " *
            "string(semantic_digest(statement(d)))==fields[2] && " *
            "join(sort([r.semantic_id for r in dependencies(d)]), ',')==fields[3] end, items) || " *
            "error(\"H theorem replay mismatch\"); encode_bundle(result)==bytes || " *
            "error(\"noncanonical replay\")"
        command = `$(Base.julia_cmd()) --project=$(dirname(@__DIR__)) --startup-file=no -e $script $artifact_path $expected_theory_digest $expected_metadata`
        @test success(addenv(command, "JULIA_DEPOT_PATH" => isolated_depot,
            "JULIA_PKG_PRECOMPILE_AUTO" => "0"))
    end
end
