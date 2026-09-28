module PhaseIResearchCorpus

using SetSemantics

function _assumed_set(theory::TheorySnapshot, key::String)
    candidate = set_candidate(theory, key, key, ObjectKind)
    assumptions = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return admit_mathematical(theory, candidate, assumptions)
end

function _assumed_map(theory::TheorySnapshot, key::String,
        source::SetDeclaration, actual_domain::SetDeclaration,
        target::SetDeclaration)
    candidate = map_candidate(theory, key, key, source, actual_domain, target)
    assumptions = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return declare_map(theory, key, key, source, actual_domain, target,
        assumptions)
end

function _assumed_relation(theory::TheorySnapshot, key::String,
        left::SetDeclaration, right::SetDeclaration)
    candidate = relation_candidate(theory, key, key, left, right)
    assumptions = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return declare_relation(theory, key, key, left, right, assumptions)
end

function _proved_from(theory::TheorySnapshot, key::String, title::String,
        target::FormalFormula, name::Symbol, evidence)
    session = begin_structured_proof(theory, target;
        premises=(name => evidence,))
    exact!(session, name)
    return declare_structured_theorem(session, key, title)
end

"""Build deterministic logic, set, map, relation, descent, and finite examples."""
function build_corpus()
    theory = TheorySnapshot()
    bottom = BottomFormula()
    identity = implies_formula(bottom, bottom)

    # A pure logical proof and two explicit theorem-reuse steps.
    identity_session = begin_structured_proof(theory, identity)
    intro!(identity_session, :assumption)
    exact!(identity_session, :assumption)
    theory, identity_theorem, identity_result = declare_structured_theorem(
        identity_session, "corpus-implication-identity", "Implication identity")
    theory, identity_alias, identity_alias_result = _proved_from(theory,
        "corpus-identity-alias", "Identity from checked theorem", identity,
        :identity, identity_theorem)
    theory, identity_alias_2, identity_alias_2_result = _proved_from(theory,
        "corpus-identity-alias-2", "Identity dependency chain", identity,
        :identity_alias, identity_alias)

    # A bounded set theorem, with its membership fact introduced by fix!.
    theory, X_decl = _assumed_set(theory, "corpus-X")
    theory, D_decl = _assumed_set(theory, "corpus-D")
    theory, Y_decl = _assumed_set(theory, "corpus-Y")
    X, D, Y = formal_symbol(X_decl), formal_symbol(D_decl), formal_symbol(Y_decl)
    bounded_identity = forall_in(X) do x
        membership_formula(x, X)
    end
    set_session = begin_structured_proof(theory, bounded_identity)
    fix!(set_session, :x)
    exact!(set_session, :x)
    theory, set_theorem, set_result = declare_structured_theorem(set_session,
        "corpus-bounded-membership", "Bounded membership identity")

    # A theorem assembled with named implication application.
    P, Q, R = bottom, identity, or_formula(identity, bottom)
    theory, pq = declare_axiom(theory, "corpus-P-implies-Q", "P implies Q",
        implies_formula(P, Q))
    theory, qr = declare_axiom(theory, "corpus-Q-implies-R", "Q implies R",
        implies_formula(Q, R))
    implication_chain = implies_formula(statement(pq),
        implies_formula(statement(qr), implies_formula(P, R)))
    chain = begin_structured_proof(theory, implication_chain;
        premises=(:pq => pq, :qr => qr))
    intro!(chain, :hpq)
    intro!(chain, :hqr)
    intro!(chain, :hp)
    apply!(chain, :hq, :hpq, :hp)
    apply!(chain, :hr, :hqr, :hq)
    exact!(chain, :hr)
    theory, chain_theorem, chain_result = declare_structured_theorem(chain,
        "corpus-implication-chain", "Implication dependency chain")

    # Partial maps agree with the identity action on their declared domain.
    theory, f_decl = _assumed_map(theory, "corpus-partial-map", X_decl,
        D_decl, Y_decl)
    f = formal_symbol(f_decl)
    partial_right_identity = compose_maps(f, identity_map(D))
    action_identity = map_action_equivalence_formula(partial_right_identity, f)
    reflexivity_ref = only(filter(ref -> ref.label === "setoid.reflexivity",
        admission_assumption_refs(theory, Y_decl)))
    action = begin_structured_proof(theory, action_identity;
        premises=(:target_set_reflexivity =>
            AdmissionAssumptionPremise(reflexivity_ref),))
    fix!(action, :x)
    pointwise_goal = current_goal(action).target
    specialize!(action, :target_set_reflexivity, pointwise_goal.left)
    theory, action_theorem, action_result = declare_structured_theorem(action,
        "corpus-partial-map-action-identity",
        "Partial map right action identity")
    full_right_identity = try
        map_extensional_equivalence_formula(partial_right_identity, f)
        :formed
    catch error
        error isa ArgumentError || rethrow()
        :rejected_for_different_full_sources
    end

    # A declared relation and its explicit reflexivity axiom.
    theory, relation_decl = _assumed_relation(theory, "corpus-relation",
        D_decl, D_decl)
    relation = formal_symbol(relation_decl)
    relation_reflexivity = relation_reflexive_formula(relation)
    theory, relation_axiom = declare_axiom(theory,
        "corpus-relation-reflexivity", "Relation is reflexive",
        relation_reflexivity)
    theory, relation_theorem, relation_result = _proved_from(theory,
        "corpus-declared-relation-reflexivity",
        "Declared relation reflexivity", relation_reflexivity,
        :reflexivity, relation_axiom)

    # Respectfulness is retained as an explicit admission assumption.
    map_respectfulness = map_respectfulness_formula(f)
    respectfulness_ref = only(filter(ref -> ref.label === "map.respectfulness",
        admission_assumption_refs(theory, f_decl)))
    respectfulness_session = begin_structured_proof(theory, map_respectfulness;
        premises=(:respectfulness =>
            AdmissionAssumptionPremise(respectfulness_ref),))
    exact!(respectfulness_session, :respectfulness)
    theory, respectfulness_theorem, respectfulness_result =
        declare_structured_theorem(respectfulness_session,
            "corpus-map-respectfulness", "Map respectfulness obligation")

    # The descent criterion is stated and named as an explicit research axiom.
    identity_on_D = identity_map(D)
    identity_relation_on_D = identity_relation(D)
    descent = quotient_descent_requirements_formula(identity_on_D,
        identity_relation_on_D, identity_relation_on_D)
    theory, descent_axiom = declare_axiom(theory, "corpus-descent-criterion",
        "Identity map descent criterion", descent)
    theory, descent_theorem, descent_result = _proved_from(theory,
        "corpus-descent-theorem", "Quotient descent criterion", descent,
        :descent_criterion, descent_axiom)

    # Phase H produces two checked artifacts. The UX accepts each artifact only
    # after rechecking and inlines its existing certificate and dependencies.
    theory, bottom_axiom = declare_axiom(theory, "corpus-finite-bottom",
        "Finite case evidence for Bottom", bottom)
    environment = FiniteDecisionEnvironment(theory;
        atomic_evidence=(FiniteAtomicEvidence(bottom_axiom),))
    finite_result = finite_decide_formula(bottom, environment)
    finite_result.proof === nothing && error("finite corpus search did not prove Bottom")
    finite_result.refutation === nothing &&
        error("finite corpus search did not refute Bottom constructively")
    finite_positive = begin_structured_proof(theory, finite_result.target;
        premises=(:finite_proof => finite_result.proof,))
    exact!(finite_positive, :finite_proof)
    positive_theory, positive_theorem, positive_result =
        declare_structured_theorem(finite_positive,
            "corpus-finite-positive", "Finite positive proof artifact")
    negative_target = not_formula(finite_result.target)
    finite_negative = begin_structured_proof(theory, negative_target;
        premises=(:finite_refutation => finite_result.refutation,))
    exact!(finite_negative, :finite_refutation)
    negative_theory, negative_theorem, negative_result =
        declare_structured_theorem(finite_negative,
            "corpus-finite-negative", "Finite refutation artifact")

    return (
        theory=theory,
        logic=(identity_theorem, identity_alias, identity_alias_2, chain_theorem),
        set=(set_theorem,),
        map=(action_theorem, respectfulness_theorem),
        relation=(relation_theorem,),
        descent=(descent_theorem,),
        finite=(positive=(positive_theory, positive_theorem, positive_result),
            negative=(negative_theory, negative_theorem, negative_result),
            decision=finite_result),
        partial_map_full_right_identity=full_right_identity,
        provenance=(
            logic=explain(theory, chain_theorem),
            set=explain(theory, set_theorem),
            map=explain(theory, action_theorem),
            relation=explain(theory, relation_theorem),
            respectfulness=explain(theory, respectfulness_theorem),
            descent=explain(theory, descent_theorem),
            finite_positive=explain(positive_theory, positive_theorem),
            finite_negative=explain(negative_theory, negative_theorem)),
        results=(identity_result, identity_alias_result,
            identity_alias_2_result, set_result, chain_result, action_result,
            relation_result, respectfulness_result, descent_result))
end

end # module PhaseIResearchCorpus
