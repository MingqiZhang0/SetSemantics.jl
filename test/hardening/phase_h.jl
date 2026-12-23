@testset "Phase H trace extraction is bound to the top-level target" begin
    witness = ParameterTerm("trace-child-witness", ObjectKind)
    counterexample = ParameterTerm("trace-child-counterexample", ObjectKind)
    child_witness_target = BottomFormula()
    parent_witness_target = and_formula(child_witness_target,
        not_formula(child_witness_target))
    child_witness = FiniteTraceEvent(:witness, child_witness_target, witness,
        (witness,))
    parent_with_child_witness = FiniteDecisionResult(parent_witness_target,
        nothing, nothing, true, FiniteDecisionTrace((child_witness,)))
    @test finite_witness(parent_with_child_witness) === nothing

    top_level_witness = FiniteTraceEvent(:witness, parent_witness_target,
        witness, (:top_level, witness))
    parent_with_own_witness = FiniteDecisionResult(parent_witness_target,
        nothing, nothing, true,
        FiniteDecisionTrace((child_witness, top_level_witness)))
    @test finite_witness(parent_with_own_witness) == (:top_level, witness)

    child_counterexample = FiniteTraceEvent(:counterexample,
        child_witness_target, counterexample, (counterexample,))
    parent_counterexample_target = or_formula(child_witness_target,
        not_formula(child_witness_target))
    parent_with_child_counterexample = FiniteDecisionResult(
        parent_counterexample_target, nothing, nothing, true,
        FiniteDecisionTrace((child_counterexample,)))
    @test finite_counterexample(parent_with_child_counterexample) === nothing

    top_level_counterexample = FiniteTraceEvent(:counterexample,
        parent_counterexample_target, counterexample,
        (:top_level, counterexample))
    parent_with_own_counterexample = FiniteDecisionResult(
        parent_counterexample_target, nothing, nothing, true,
        FiniteDecisionTrace((child_counterexample, top_level_counterexample)))
    @test finite_counterexample(parent_with_own_counterexample) ==
        (:top_level, counterexample)
end

@testset "Phase H eight representative compiler and replay stress" begin
    theory = TheorySnapshot()
    theory, X_declaration = _phase_h_assumed_set(theory,
        "hardening.H.eight-X")
    theory, Y_declaration = _phase_h_assumed_set(theory,
        "hardening.H.eight-Y")
    X = formal_symbol(X_declaration)
    Y = formal_symbol(Y_declaration)

    representatives = FormalTerm[]
    qualifications = Axiom[]
    for index in 1:8
        theory, declaration = declare_object(theory,
            "hardening.H.eight-point.$index", "h$(index)")
        representative = formal_symbol(declaration)
        qualification = membership_formula(representative, X)
        theory, axiom = declare_axiom(theory,
            "hardening.H.eight-membership.$index", "h$(index) belongs to X",
            qualification)
        push!(representatives, representative)
        push!(qualifications, axiom)
    end
    representative_tuple = Tuple(representatives)
    qualification_tuple = Tuple(qualifications)
    enumerator = finite_set(X, representative_tuple...;
        context=FormationContext(Tuple(statement(item) for item in qualifications)))
    presentation_formula = finite_presentation_formula(X, enumerator)
    theory, presentation_axiom = declare_axiom(theory,
        "hardening.H.eight-presentation", "eight representatives",
        presentation_formula)
    predicate = finite_predicate_schema((point, _) ->
        membership_formula(point, Y), X)
    presentation = certify_finite_presentation(theory, X, enumerator,
        presentation_axiom; qualification_evidence=qualification_tuple)
    cases = finite_predicate_case_obligations(presentation, predicate)
    positive = Axiom[]
    negative = Axiom[]
    for index in eachindex(cases)
        theory, positive_axiom = declare_axiom(theory,
            "hardening.H.eight-positive.$index", "P(h$(index))", cases[index])
        theory, negative_axiom = declare_axiom(theory,
            "hardening.H.eight-negative.$index", "not P(h$(index))",
            not_formula(cases[index]))
        push!(positive, positive_axiom)
        push!(negative, negative_axiom)
        @test statement(positive_axiom) == cases[index]
        @test statement(negative_axiom) == not_formula(cases[index])
        @test is_portable(statement(positive_axiom))
        @test is_portable(statement(negative_axiom))
    end
    respectfulness_formula = finite_predicate_respectfulness_formula(
        presentation, predicate)
    theory, respectfulness = declare_axiom(theory,
        "hardening.H.eight-respectfulness", "P respects equality",
        respectfulness_formula)
    presentation = certify_finite_presentation(theory, X, enumerator,
        presentation_axiom; qualification_evidence=qualification_tuple)
    @test presentation.representatives == representative_tuple
    @test length(presentation.representatives) == 8
    @test length(unique(semantic_digest.(presentation.representatives))) == 8
    @test finite_predicate_case_obligations(presentation, predicate) == cases

    existential_proof = finite_compile_exists(presentation, predicate,
        first(representative_tuple), first(positive))
    universal_counterexample = finite_compile_forall_refutation(presentation,
        predicate, last(representative_tuple), last(negative))
    universal_proof = finite_compile_forall_exhaustive(presentation, predicate,
        Tuple(positive), respectfulness)
    existential_refutation = finite_compile_exists_refutation(presentation,
        predicate, Tuple(negative), respectfulness)
    @test _phase_h_replay(existential_proof)
    @test _phase_h_replay(universal_counterexample)
    @test _phase_h_replay(universal_proof)
    @test _phase_h_replay(existential_refutation)
    @test existential_proof.target ==
        PH._finite_quantified_formula(presentation, predicate, false)
    @test universal_proof.target ==
        PH._finite_quantified_formula(presentation, predicate, true)
    @test existential_refutation.target == not_formula(existential_proof.target)
    @test universal_counterexample.target == not_formula(universal_proof.target)

    environment = FiniteDecisionEnvironment(theory;
        presentations=(presentation,),
        atomic_evidence=(FiniteAtomicEvidence.(positive)...,
            FiniteAtomicEvidence.(negative)...),
        respectfulness_evidence=(respectfulness,))
    universal_search = finite_decide_forall(presentation, predicate, environment)
    existential_search = finite_decide_exists(presentation, predicate, environment)
    @test universal_search.search_complete
    @test universal_search.proof !== nothing
    @test universal_search.refutation !== nothing
    @test existential_search.search_complete
    @test existential_search.proof !== nothing
    @test existential_search.refutation !== nothing
    @test _phase_h_replay(universal_search.proof)
    @test _phase_h_replay(universal_search.refutation)
    @test _phase_h_replay(existential_search.proof)
    @test _phase_h_replay(existential_search.refutation)

    reverse_enumerator = finite_set(X, reverse(representative_tuple)...;
        context=FormationContext(Tuple(statement(item) for item in qualifications)))
    reverse_formula = finite_presentation_formula(X, reverse_enumerator)
    @test reverse_enumerator.elements == reverse(representative_tuple)
    @test semantic_digest(reverse_formula) != semantic_digest(presentation_formula)
    @test finite_presentation_formula(X, enumerator) == presentation_formula
end

function _hardening_h_domain(theory::TheorySnapshot, key::String, count::Int)
    theory, declaration = _phase_h_assumed_set(theory, "$(key).set")
    set_term = formal_symbol(declaration)
    representatives = FormalTerm[]
    qualifications = Axiom[]
    for index in 1:count
        theory, object = declare_object(theory, "$(key).point.$index",
            "$(key)_$(index)")
        representative = formal_symbol(object)
        formula = membership_formula(representative, set_term)
        theory, axiom = declare_axiom(theory, "$(key).member.$index",
            "$(key)_$(index) membership", formula)
        push!(representatives, representative)
        push!(qualifications, axiom)
    end
    reps = Tuple(representatives)
    qas = Tuple(qualifications)
    enumerator = finite_set(set_term, reps...;
        context=FormationContext(Tuple(statement(axiom) for axiom in qas)))
    formula = finite_presentation_formula(set_term, enumerator)
    theory, evidence = declare_axiom(theory, "$(key).presentation",
        "$(key) finite presentation", formula)
    presentation = certify_finite_presentation(theory, set_term, enumerator,
        evidence; qualification_evidence=qas)
    return theory, (declaration=declaration, set=set_term, representatives=reps,
        qualifications=qas, enumerator=enumerator, evidence=evidence,
        presentation=presentation)
end

function _hardening_h_refresh(theory::TheorySnapshot, finite_domain)
    return certify_finite_presentation(theory, finite_domain.set,
        finite_domain.enumerator, finite_domain.evidence;
        qualification_evidence=finite_domain.qualifications)
end

function _hardening_h_respect_axioms(theory::TheorySnapshot,
        obligations::Tuple, key::String)
    axioms = Axiom[]
    for (index, obligation) in enumerate(obligations)
        theory, axiom = declare_axiom(theory, "$(key).respect.$index",
            "$(key) finite respectfulness $index", obligation)
        push!(axioms, axiom)
    end
    return theory, Tuple(axioms)
end

@testset "Phase H wrapper dogfood and negative property evidence" begin
    theory = TheorySnapshot()
    theory, finite_X = _hardening_h_domain(theory, "hardening.H.wrapper-X", 2)
    presentation_X = _hardening_h_refresh(theory, finite_X)

    identity_map_term = identity_map(finite_X.set)
    identity_relation_term = identity_relation(finite_X.set)
    descent_target = quotient_descent_requirements_formula(identity_map_term,
        identity_relation_term, identity_relation_term)
    property_atoms = _phase_h_expand_atoms(descent_target, (presentation_X,))
    property_truth = atom -> begin
        if atom isa RelationFormula &&
                PH._ir_equal(atom.relation, identity_relation_term)
            return PH._ir_equal(atom.left, atom.right)
        elseif atom isa ElementEqualityFormula
            return _phase_h_map_atom_truth(atom, identity_map_term)
        end
        return nothing
    end
    theory, property_evidence = _phase_h_add_atom_axioms(theory,
        property_atoms, property_truth, "hardening.H.identity-property";
        formation_evidence=finite_X.qualifications)
    respectfulness = _phase_h_respectfulness_obligations(descent_target,
        (presentation_X,))
    theory, respectfulness_evidence = _hardening_h_respect_axioms(theory,
        respectfulness, "hardening.H.identity-property")
    presentation_X = _hardening_h_refresh(theory, finite_X)
    property_environment = FiniteDecisionEnvironment(theory;
        presentations=(presentation_X,), atomic_evidence=property_evidence,
        respectfulness_evidence=respectfulness_evidence)

    reflexive = finite_decide_relation_reflexive(identity_relation_term,
        property_environment)
    bijective_target = map_bijective_formula(identity_map_term)
    bijective_atoms = _phase_h_expand_atoms(bijective_target, (presentation_X,))
    bijective_truth = atom -> _phase_h_map_atom_truth(atom, identity_map_term)
    theory, bijective_evidence = _phase_h_add_atom_axioms(theory,
        bijective_atoms, bijective_truth, "hardening.H.identity-bijective";
        formation_evidence=finite_X.qualifications)
    bijective_respectfulness = _phase_h_respectfulness_obligations(
        bijective_target, (presentation_X,))
    theory, bijective_respectfulness_evidence = _hardening_h_respect_axioms(
        theory, bijective_respectfulness, "hardening.H.identity-bijective")
    presentation_X = _hardening_h_refresh(theory, finite_X)
    bijective_environment = FiniteDecisionEnvironment(theory;
        presentations=(presentation_X,),
        atomic_evidence=(property_evidence..., bijective_evidence...),
        respectfulness_evidence=(respectfulness_evidence...,
            bijective_respectfulness_evidence...))
    bijective = finite_decide_map_bijective(identity_map_term,
        bijective_environment)
    descent_environment = FiniteDecisionEnvironment(theory;
        presentations=(presentation_X,))
    descent = finite_decide_quotient_descent(identity_map_term,
        identity_relation_term, identity_relation_term, descent_environment)
    @test reflexive.search_complete
    @test reflexive.proof !== nothing
    @test _phase_h_replay(reflexive.proof)
    @test reflexive.target == relation_reflexive_formula(identity_relation_term)
    @test verification_class(reflexive.proof) === KernelChecked
    @test is_portable(reflexive.proof)
    @test SetSemantics._finite_status(reflexive) === :proved
    @test bijective.search_complete
    @test bijective.proof !== nothing
    @test _phase_h_replay(bijective.proof)
    @test bijective.target == map_bijective_formula(identity_map_term)
    @test descent.proof === nothing
    @test descent.refutation === nothing
    @test descent.search_complete
    @test descent.target == descent_target
    @test SetSemantics._finite_status(descent) === :unknown
    @test finite_witness(descent) === nothing
    @test finite_counterexample(descent) === nothing

    theory, non_surjective_map = _phase_h_admit_map(theory,
        "hardening.H.non-surjective", finite_X.declaration,
        finite_X.declaration, finite_X.declaration)
    non_surjective_term = formal_symbol(non_surjective_map)
    surjective_target = map_surjective_formula(non_surjective_term)
    surjective_atoms = _phase_h_expand_atoms(surjective_target,
        (presentation_X,))
    all_unhit = atom -> begin
        atom isa ElementEqualityFormula || return nothing
        atom.left isa PH.MapApplicationTerm || return nothing
        PH._ir_equal(atom.left.map, non_surjective_term) || return nothing
        return PH._ir_equal(atom.right, first(finite_X.representatives))
    end
    theory, non_surjective_evidence = _phase_h_add_atom_axioms(theory,
        surjective_atoms, all_unhit, "hardening.H.non-surjective-atom";
        formation_evidence=finite_X.qualifications)
    surjective_respectfulness = _phase_h_respectfulness_obligations(
        surjective_target, (presentation_X,))
    theory, surjective_respectfulness_evidence = _hardening_h_respect_axioms(
        theory, surjective_respectfulness, "hardening.H.non-surjective")
    presentation_X = _hardening_h_refresh(theory, finite_X)
    non_surjective_environment = FiniteDecisionEnvironment(theory;
        presentations=(presentation_X,),
        atomic_evidence=non_surjective_evidence,
        respectfulness_evidence=surjective_respectfulness_evidence)
    non_surjective = finite_decide_map_surjective(non_surjective_term,
        non_surjective_environment)
    @test non_surjective.search_complete
    @test non_surjective.proof === nothing
    @test non_surjective.refutation !== nothing
    @test non_surjective.target == surjective_target
    @test _phase_h_replay(non_surjective.refutation)
    @test finite_counterexample(non_surjective) !== nothing
    @test SetSemantics._finite_status(non_surjective) === :refuted

    theory, non_transitive_declaration = _phase_h_admit_relation(theory,
        "hardening.H.non-transitive", finite_X.declaration,
        finite_X.declaration)
    non_transitive_term = formal_symbol(non_transitive_declaration)
    transitive_target = relation_transitive_formula(non_transitive_term)
    a, b = finite_X.representatives
    theory, c_declaration = declare_object(theory,
        "hardening.H.non-transitive-c", "non-transitive-c")
    c = formal_symbol(c_declaration)
    c_membership_formula = membership_formula(c, finite_X.set)
    theory, c_membership = declare_axiom(theory,
        "hardening.H.non-transitive-c-member", "c belongs to X",
        c_membership_formula)
    representatives3 = (a, b, c)
    enumerator3 = finite_set(finite_X.set, representatives3...;
        context=FormationContext((statement(first(finite_X.qualifications)),
            statement(last(finite_X.qualifications)), statement(c_membership))))
    presentation_formula3 = finite_presentation_formula(finite_X.set,
        enumerator3)
    theory, presentation3_axiom = declare_axiom(theory,
        "hardening.H.non-transitive-presentation", "three-point presentation",
        presentation_formula3)
    presentation3 = certify_finite_presentation(theory, finite_X.set,
        enumerator3, presentation3_axiom;
        qualification_evidence=(first(finite_X.qualifications),
            last(finite_X.qualifications), c_membership))
    transitive_atoms = _phase_h_expand_atoms(transitive_target,
        (presentation3,))
    transitive_truth = atom -> begin
        atom isa RelationFormula &&
            PH._ir_equal(atom.relation, non_transitive_term) || return nothing
        return (PH._ir_equal(atom.left, a) && PH._ir_equal(atom.right, b)) ||
            (PH._ir_equal(atom.left, b) && PH._ir_equal(atom.right, c))
    end
    theory, transitive_evidence = _phase_h_add_atom_axioms(theory,
        transitive_atoms, transitive_truth, "hardening.H.non-transitive-atom";
        formation_evidence=(finite_X.qualifications..., c_membership))
    transitive_respectfulness = _phase_h_respectfulness_obligations(
        transitive_target, (presentation3,))
    theory, transitive_respectfulness_evidence = _hardening_h_respect_axioms(
        theory, transitive_respectfulness, "hardening.H.non-transitive")
    presentation3 = certify_finite_presentation(theory, finite_X.set,
        enumerator3, presentation3_axiom;
        qualification_evidence=(first(finite_X.qualifications),
            last(finite_X.qualifications), c_membership))
    transitive_environment = FiniteDecisionEnvironment(theory;
        presentations=(presentation3,), atomic_evidence=transitive_evidence,
        respectfulness_evidence=transitive_respectfulness_evidence)
    non_transitive = finite_decide_relation_transitive(non_transitive_term,
        transitive_environment)
    @test length(presentation3.representatives) == 3
    @test non_transitive.search_complete
    @test non_transitive.proof === nothing
    @test non_transitive.refutation !== nothing
    @test non_transitive.target == transitive_target
    @test _phase_h_replay(non_transitive.refutation)
    @test finite_counterexample(non_transitive) !== nothing
end
