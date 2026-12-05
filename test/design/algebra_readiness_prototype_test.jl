using Test
using SetSemantics

@testset "Campaign 5 — Algebra.jl Readiness Prototype (Tier A Public API: Equality Transport & Map Composition)" begin
    # Helper: admit a set with explicit setoid assumptions (pure Tier A public API)
    function _admit_algebra_set(theory, key, name)
        cand = set_candidate(theory, key, name, ObjectKind)
        obs = Tuple(assume_obligation(theory, cand, first(o)) for o in required_obligations(cand))
        t_new, decl = admit_mathematical(theory, cand, obs)
        return t_new, decl
    end

    # Helper: admit a total map with explicit respectfulness assumption (pure Tier A public API)
    function _admit_algebra_map(theory, key, name, src_decl, tgt_decl)
        cand = map_candidate(theory, key, name, src_decl, src_decl, tgt_decl)
        obs = Tuple(assume_obligation(theory, cand, first(o)) for o in required_obligations(theory, cand))
        t_new, decl = admit_mathematical(theory, cand, obs)
        return t_new, decl
    end

    # 1. Build a minimal carrier/map theory: sets G, H, K and ordinary total maps phi : G -> H, psi : H -> K
    # Note: No binary operation, group axioms, or multiplication-preservation laws are declared here.
    # True group structures and group-theoretic theorems live in Algebra.jl.
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G = _admit_algebra_set(t0, "Alg.G", "Carrier set G")
    t2, H = _admit_algebra_set(t1, "Alg.H", "Carrier set H")
    t3, K = _admit_algebra_set(t2, "Alg.K", "Carrier set K")
    t4, phi = _admit_algebra_map(t3, "Alg.phi", "Total map phi : G -> H", G, H)
    t5, psi = _admit_algebra_map(t4, "Alg.psi", "Total map psi : H -> K", H, K)

    G_sym = formal_symbol(G)
    H_sym = formal_symbol(H)
    K_sym = formal_symbol(K)
    phi_sym = formal_symbol(phi)
    psi_sym = formal_symbol(psi)

    # Prototype Lemma 1 (Interface/Equality-Transport Readiness; formal key retained as "Alg.identity_uniqueness"):
    # forall e1 in G, forall e2 in G, forall m in G, (m =_G e1 -> m =_G e2 -> e1 =_G e2)
    # Scope note: This proves setoid equality transport via symmetry + transitivity only.
    # It does NOT declare a binary operation or identity axioms; true identity uniqueness belongs in Algebra.jl.
    id_uniq_target = forall_in(G_sym, e1 ->
        forall_in(G_sym, e2 ->
            forall_in(G_sym, m ->
                implies_formula(
                    element_equality_formula(G_sym, m, e1),
                    implies_formula(
                        element_equality_formula(G_sym, m, e2),
                        element_equality_formula(G_sym, e1, e2)
                    )
                )
            )
        )
    )

    G_assump = admission_assumption_refs(t5, G)
    sym_G_ref = only(filter(r -> r.label == "setoid.symmetry", G_assump))
    trans_G_ref = only(filter(r -> r.label == "setoid.transitivity", G_assump))

    e1_p = ParameterTerm("Alg.e1", ObjectKind)
    e2_p = ParameterTerm("Alg.e2", ObjectKind)
    m_p = ParameterTerm("Alg.m", ObjectKind)
    ctx_g = FormationContext(membership_formula(e1_p, G_sym), membership_formula(e2_p, G_sym), membership_formula(m_p, G_sym))
    m_eq_e1 = element_equality_formula(G_sym, m_p, e1_p; formation_context=ctx_g)
    m_eq_e2 = element_equality_formula(G_sym, m_p, e2_p; formation_context=ctx_g)

    inner_e2 = substitute_bound(id_uniq_target.body, e1_p)
    inner_m = substitute_bound(inner_e2.body, e2_p)

    # Context inside forall e1, e2, m, m=_G e1, m=_G e2:
    # 1: sym_G, 2: trans_G, 3: e1 in G, 4: e2 in G, 5: m in G, 6: m=_G e1, 7: m=_G e2
    id_uniq_cert = ProofCertificate((
        HypothesisNode(1),                        # 1: sym_G
        HypothesisNode(2),                        # 2: trans_G
        HypothesisNode(6),                        # 3: m =_G e1
        HypothesisNode(7),                        # 4: m =_G e2
        ForAllElimNode(1, m_p),                   # 5
        ForAllElimNode(5, e1_p),                  # 6: m =_G e1 -> e1 =_G m
        ImplicationElimNode(6, 3),                # 7: e1 =_G m
        ForAllElimNode(2, e1_p),                  # 8
        ForAllElimNode(8, m_p),                   # 9
        ForAllElimNode(9, e2_p),                  # 10: (e1 =_G m ∧ m =_G e2) -> e1 =_G e2
        AndIntroNode(7, 4),                       # 11: e1 =_G m ∧ m =_G e2
        ImplicationElimNode(10, 11),              # 12: e1 =_G e2
        ImplicationIntroNode(m_eq_e2, 12),        # 13
        ImplicationIntroNode(m_eq_e1, 13),        # 14
        ForAllIntroNode(inner_m, m_p, 14),        # 15
        ForAllIntroNode(inner_e2, e2_p, 15),      # 16
        ForAllIntroNode(id_uniq_target, e1_p, 16),# 17
    ), 17)

    id_prems = (AdmissionAssumptionPremise(sym_G_ref), AdmissionAssumptionPremise(trans_G_ref))
    checked_id = checked_proof(t5, id_uniq_target, id_prems, id_uniq_cert)
    @test verification_class(checked_id) === KernelChecked
    t6, thm_id_uniq = declare_theorem(t5, "Alg.identity_uniqueness",
        "Setoid equality transport lemma (readiness prototype; not binary-operation identity uniqueness)", id_uniq_target, checked_id)

    # Prototype Lemma 2 (Map Respectfulness & Composition Transport; formal key retained as "Alg.hom_composition_identity"):
    # forall eG in G, forall eH in H, forall eK in K,
    #   (phi(eG) =_H eH -> psi(eH) =_K eK -> psi(phi(eG)) =_K eK)
    # Scope note: This uses ordinary map respectfulness and setoid transitivity only.
    # It does NOT assert group structure or multiplication preservation; true homomorphism theorems belong in Algebra.jl.
    hom_comp_target = forall_in(G_sym, eG ->
        forall_in(H_sym, eH ->
            forall_in(K_sym, eK ->
                implies_formula(
                    element_equality_formula(H_sym, apply_term(phi_sym, eG), eH),
                    implies_formula(
                        element_equality_formula(K_sym, apply_term(psi_sym, eH), eK),
                        element_equality_formula(K_sym, apply_term(psi_sym, apply_term(phi_sym, eG)), eK)
                    )
                )
            )
        )
    )

    psi_assump = admission_assumption_refs(t6, psi)
    psi_resp_ref = only(filter(r -> r.label == "map.respectfulness", psi_assump))
    K_assump = admission_assumption_refs(t6, K)
    trans_K_ref = only(filter(r -> r.label == "setoid.transitivity", K_assump))

    eG_p = ParameterTerm("Alg.eG", ObjectKind)
    eH_p = ParameterTerm("Alg.eH", ObjectKind)
    eK_p = ParameterTerm("Alg.eK", ObjectKind)
    ctx_ghk = FormationContext(membership_formula(eG_p, G_sym), membership_formula(eH_p, H_sym), membership_formula(eK_p, K_sym))
    phi_eG = apply_term(phi_sym, eG_p; context=ctx_ghk)
    psi_eH = apply_term(psi_sym, eH_p; context=ctx_ghk)
    psi_phi_eG = apply_term(psi_sym, phi_eG; context=ctx_ghk)
    hyp_phi = element_equality_formula(H_sym, phi_eG, eH_p; formation_context=ctx_ghk)
    hyp_psi = element_equality_formula(K_sym, psi_eH, eK_p; formation_context=ctx_ghk)

    hc_inner_eH = substitute_bound(hom_comp_target.body, eG_p)
    hc_inner_eK = substitute_bound(hc_inner_eH.body, eH_p)

    # Context: 1: psi_resp, 2: trans_K, 3: eG in G, 4: eH in H, 5: eK in K, 6: phi(eG)=_H eH, 7: psi(eH)=_K eK
    hc_cert = ProofCertificate((
        HypothesisNode(1),                        # 1: psi_resp
        HypothesisNode(2),                        # 2: trans_K
        HypothesisNode(6),                        # 3: phi(eG) =_H eH
        HypothesisNode(7),                        # 4: psi(eH) =_K eK
        ForAllElimNode(1, phi_eG),                # 5
        ForAllElimNode(5, eH_p),                  # 6: phi(eG) =_H eH -> psi(phi(eG)) =_K psi(eH)
        ImplicationElimNode(6, 3),                # 7: psi(phi(eG)) =_K psi(eH)
        ForAllElimNode(2, psi_phi_eG),            # 8
        ForAllElimNode(8, psi_eH),                # 9
        ForAllElimNode(9, eK_p),                  # 10: (psi(phi(eG))=_K psi(eH) ∧ psi(eH)=_K eK) -> psi(phi(eG))=_K eK
        AndIntroNode(7, 4),                       # 11: psi(phi(eG))=_K psi(eH) ∧ psi(eH)=_K eK
        ImplicationElimNode(10, 11),              # 12: psi(phi(eG)) =_K eK
        ImplicationIntroNode(hyp_psi, 12),        # 13
        ImplicationIntroNode(hyp_phi, 13),        # 14
        ForAllIntroNode(hc_inner_eK, eK_p, 14),   # 15
        ForAllIntroNode(hc_inner_eH, eH_p, 15),   # 16
        ForAllIntroNode(hom_comp_target, eG_p, 16),# 17
    ), 17)

    hc_prems = (AdmissionAssumptionPremise(psi_resp_ref), AdmissionAssumptionPremise(trans_K_ref))
    checked_hc = checked_proof(t6, hom_comp_target, hc_prems, hc_cert)
    @test verification_class(checked_hc) === KernelChecked
    t7, thm_hom_comp = declare_theorem(t6, "Alg.hom_composition_identity",
        "Ordinary map composition equality transport (readiness prototype; not group homomorphism preservation)", hom_comp_target, checked_hc)

    # 3. In-process portable serialization & defensive replay (Tags 1-9, zero Tag 10 needed)
    # Note: replay_bundle(bytes) here is in-process replay; fresh-process replay requires a separate Julia subprocess.
    bundle = TheoryBundle(t7)
    bytes = encode_bundle(bundle)
    replayed = replay_bundle(bytes).theory
    @test theory_digest(replayed) == theory_digest(t7)
    @test verification_class(lookup(replayed, declaration_ref(thm_id_uniq))) === KernelChecked
    @test verification_class(lookup(replayed, declaration_ref(thm_hom_comp))) === KernelChecked

    # 4. Provenance accounting
    replayed_hc = lookup(replayed, declaration_ref(thm_hom_comp))
    rep = explain(replayed, replayed_hc)
    @test rep isa ProvenanceReport
    @test length(admission_assumption_dependencies(replayed, replayed_hc)) >= 2
    @test isempty(axiom_dependencies(replayed, replayed_hc))
end
