@testset "PC-004 preimage intersection kernel admission proof chain and fresh replay" begin
    fx = pc004_preimage_fixture()
    x = ParameterTerm("PC004.proof.x", ObjectKind)
    y = ParameterTerm("PC004.proof.y", ObjectKind)
    ctx_x = FormationContext(membership_formula(x, fx.X))
    f_x = map_apply_term(fx.f, x; context=ctx_x)

    # 1. Lemma: Preimage monotonicity (A <= B -> f^{-1}(A) <= f^{-1}(B))
    # Context when inside forall x in X, f(x) in A:
    #   1: forall y in Y, y in A -> y in B
    #   2: x in X
    #   3: f(x) in A
    mono_concl = fx.mono_target.consequent
    mono_cert = ProofCertificate((
        HypothesisNode(1),                                           # 1: forall y in Y, y in A -> y in B
        ForAllElimNode(1, f_x),                                      # 2: f(x) in A -> f(x) in B
        HypothesisNode(3),                                           # 3: f(x) in A
        ImplicationElimNode(2, 3),                                   # 4: f(x) in B
        ImplicationIntroNode(membership_formula(f_x, fx.A), 4),      # 5: f(x) in A -> f(x) in B
        ForAllIntroNode(mono_concl, x, 5),                           # 6: forall x in X, f(x) in A -> f(x) in B
        ImplicationIntroNode(fx.mono_target.antecedent, 6),          # 7: mono_target
    ), 7)
    checked_mono = checked_proof(fx.theory, fx.mono_target, (), mono_cert)
    @test verification_class(checked_mono) === KernelChecked
    t1, thm_mono = declare_theorem(fx.theory, "PC004.preimage_monotonicity",
        "Preimage monotonicity", fx.mono_target, checked_mono)

    # 2. Theorem: Preimage preserves binary intersection
    # Premise 1: cap_ax; inside forall x in X: fact 1 = cap_ax, fact 2 = x in X
    cap_prem = (TopLevelAxiomPremise(declaration_ref(fx.cap_ax)),)
    cap_cert = ProofCertificate((
        HypothesisNode(1),                                           # 1: forall y in Y, y in Cap <-> (y in A and y in B)
        ForAllElimNode(1, f_x),                                      # 2: f(x) in Cap <-> (f(x) in A and f(x) in B)
        ForAllIntroNode(fx.target, x, 2),                            # 3: forall x in X, f(x) in Cap <-> (f(x) in A and f(x) in B)
    ), 3)
    checked_cap = checked_proof(t1, fx.target, cap_prem, cap_cert)
    @test verification_class(checked_cap) === KernelChecked
    t2, thm_cap = declare_theorem(t1, "PC004.preimage_intersection",
        "Preimage preserves binary intersection", fx.target, checked_cap)

    # Independent negative oracle: wrong goal (Or instead of And) must be rejected
    bad_goal = forall_in(fx.X; name=:x) do xv, xc
        fxv = map_apply_term(fx.f, xv; context=xc)
        iff_formula(
            membership_formula(fxv, fx.Cap),
            or_formula(membership_formula(fxv, fx.A), membership_formula(fxv, fx.B)))
    end
    @test !proof_accepted(check_certificate(cap_cert;
        context=ProofContext((statement(fx.cap_ax),)), goal=bad_goal))

    # 3. Tier 2 Proof Chain: Definition -> Lemma (Cap <= A & monotonicity) -> Theorem (f^{-1}(Cap) <= f^{-1}(A))
    # Inside forall y in Y, y in Cap: fact 1 = cap_ax, fact 2 = y in Y, fact 3 = y in Cap
    cap_sub_A_cert = ProofCertificate((
        HypothesisNode(1),                                           # 1: cap_def
        ForAllElimNode(1, y),                                        # 2: y in Cap <-> (y in A and y in B)
        AndElimLeftNode(2),                                          # 3: y in Cap -> (y in A and y in B)
        HypothesisNode(3),                                           # 4: y in Cap
        ImplicationElimNode(3, 4),                                   # 5: y in A and y in B
        AndElimLeftNode(5),                                          # 6: y in A
        ImplicationIntroNode(membership_formula(y, fx.Cap), 6),      # 7: y in Cap -> y in A
        ForAllIntroNode(fx.cap_sub_A_target, y, 7),                  # 8: forall y in Y, y in Cap -> y in A
    ), 8)
    checked_cap_sub_A = checked_proof(t2, fx.cap_sub_A_target, cap_prem, cap_sub_A_cert)
    t3, thm_cap_sub_A = declare_theorem(t2, "PC004.cap_subset_left",
        "Intersection is subset of left operand", fx.cap_sub_A_target, checked_cap_sub_A)

    mono_cap_cert = ProofCertificate((
        HypothesisNode(1),                                           # 1: forall y in Y, y in Cap -> y in A
        ForAllElimNode(1, f_x),                                      # 2: f(x) in Cap -> f(x) in A
        HypothesisNode(3),                                           # 3: f(x) in Cap
        ImplicationElimNode(2, 3),                                   # 4: f(x) in A
        ImplicationIntroNode(membership_formula(f_x, fx.Cap), 4),    # 5: f(x) in Cap -> f(x) in A
        ForAllIntroNode(fx.chain_target, x, 5),                      # 6: forall x in X, f(x) in Cap -> f(x) in A
        ImplicationIntroNode(fx.cap_sub_A_target, 6),                # 7: mono_cap_A_target
    ), 7)
    checked_mono_cap = checked_proof(t3, fx.mono_cap_A_target, (), mono_cap_cert)
    t4, thm_mono_cap = declare_theorem(t3, "PC004.preimage_mono_cap_A",
        "Preimage monotonicity specialized to A_cap_B and A", fx.mono_cap_A_target, checked_mono_cap)

    chain_cert = ProofCertificate((
        HypothesisNode(1),                                           # 1: mono_cap_A_target
        HypothesisNode(2),                                           # 2: cap_sub_A_target
        ImplicationElimNode(1, 2),                                   # 3: chain_target
    ), 3)
    chain_prems = (TheoremPremise(declaration_ref(thm_mono_cap)),
                   TheoremPremise(declaration_ref(thm_cap_sub_A)))
    checked_chain = checked_proof(t4, fx.chain_target, chain_prems, chain_cert)
    @test verification_class(checked_chain) === KernelChecked
    t5, thm_chain = declare_theorem(t4, "PC004.preimage_cap_subset_left",
        "Preimage of intersection is subset of left preimage", fx.chain_target, checked_chain)

    @test verification_class(thm_cap) === KernelChecked
    @test verification_class(thm_chain) === KernelChecked
    verify_replay(t5, thm_cap; expected_axiom=fx.cap_ax)
    verify_replay(t5, thm_chain; expected_axiom=fx.cap_ax)
    global PC004_ASSUMPTIONS = length(explain(t5, thm_cap).admission_assumptions)
end
(tier1="PASS", authority="KERNEL_CHECKED", replay="PASS", kernel_targets=1,
    assumptions=2, admission_assumptions=PC004_ASSUMPTIONS,
    proof_steps=4, kernel_steps=4, statement_steps=0)
