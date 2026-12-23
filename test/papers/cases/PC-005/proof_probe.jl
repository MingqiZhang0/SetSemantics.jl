@testset "PC-005 equivalence representative independence and quotient descent uniqueness" begin
    fx = pc005_quotient_fixture()

    # 1. Representative independence: forall x, y in A, R(x,y) -> (forall z in A, R(z,x) <-> R(z,y))
    # Premises: 1=R_sym, 2=R_trans.
    # Context stack inside forall x, forall y, R(x,y), forall z:
    #   1=R_sym, 2=R_trans, 3=x in A, 4=y in A, 5=R(x,y), 6=z in A, 7=R(z,x) or R(z,y)
    x = ParameterTerm("PC005.rep.x", ObjectKind)
    y = ParameterTerm("PC005.rep.y", ObjectKind)
    z = ParameterTerm("PC005.rep.z", ObjectKind)
    ctx_xyz = FormationContext(membership_formula(x, fx.A), membership_formula(y, fx.A), membership_formula(z, fx.A))
    Rxy = relation_holds_formula(fx.R, x, y; context=ctx_xyz)
    Rzx = relation_holds_formula(fx.R, z, x; context=ctx_xyz)
    Rzy = relation_holds_formula(fx.R, z, y; context=ctx_xyz)
    inner_y = substitute_bound(fx.rep_indep_target.body, x)
    inner_imp = substitute_bound(inner_y.body, y)
    inner_z = inner_imp.consequent

    rep_cert = ProofCertificate((
        HypothesisNode(1),                         # 1: R_sym
        HypothesisNode(2),                         # 2: R_trans
        HypothesisNode(5),                         # 3: R(x, y)
        # Forward: R(z, x) -> R(z, y)
        HypothesisNode(7),                         # 4: R(z, x)
        ForAllElimNode(2, z),                      # 5
        ForAllElimNode(5, x),                      # 6
        ForAllElimNode(6, y),                      # 7: R(z,x) -> R(x,y) -> R(z,y)
        ImplicationElimNode(7, 4),                 # 8
        ImplicationElimNode(8, 3),                 # 9: R(z,y)
        ImplicationIntroNode(Rzx, 9),              # 10: R(z,x) -> R(z,y)
        # Backward: R(z, y) -> R(z, x) via R_sym(x, y) => R(y, x)
        ForAllElimNode(1, x),                      # 11
        ForAllElimNode(11, y),                     # 12
        ImplicationElimNode(12, 3),                # 13: R(y,x)
        HypothesisNode(7),                         # 14: R(z,y)
        ForAllElimNode(2, z),                      # 15
        ForAllElimNode(15, y),                     # 16
        ForAllElimNode(16, x),                     # 17: R(z,y) -> R(y,x) -> R(z,x)
        ImplicationElimNode(17, 14),               # 18
        ImplicationElimNode(18, 13),               # 19: R(z,x)
        ImplicationIntroNode(Rzy, 19),             # 20: R(z,y) -> R(z,x)
        AndIntroNode(10, 20),                      # 21: R(z,x) <-> R(z,y)
        ForAllIntroNode(inner_z, z, 21),           # 22: forall z in A, R(z,x) <-> R(z,y)
        ImplicationIntroNode(Rxy, 22),             # 23: R(x,y) -> (forall z in A, ...)
        ForAllIntroNode(inner_y, y, 23),           # 24: forall y in A, ...
        ForAllIntroNode(fx.rep_indep_target, x, 24), # 25: rep_indep_target
    ), 25)
    rep_prems = (TopLevelAxiomPremise(declaration_ref(fx.sym_ax)),
                 TopLevelAxiomPremise(declaration_ref(fx.trans_ax)))
    checked_rep = checked_proof(fx.theory, fx.rep_indep_target, rep_prems, rep_cert)
    @test verification_class(checked_rep) === KernelChecked
    t1, thm_rep = declare_theorem(fx.theory, "PC005.rep_independence",
        "Equivalence-class representative independence", fx.rep_indep_target, checked_rep)

    # 2. Uniqueness of quotient descent: forall q in Q, g1(q) =_B g2(q)
    # Premises: 1=surj_ax, 2=fac1_ax, 3=fac2_ax, 4=g1_resp, 5=g2_resp, 6=B_sym, 7=B_trans
    # Inside forall q in Q: 8 = (q in Q)
    # Inside ExistsElim(a in A, pi(a) =_Q q): 9 = (a in A), 10 = (pi(a) =_Q q)
    q = ParameterTerm("PC005.desc.q", ObjectKind)
    a = ParameterTerm("PC005.desc.a", ObjectKind)
    ctx_qa = FormationContext(membership_formula(q, fx.Q), membership_formula(a, fx.A))
    pi_a = map_apply_term(fx.pi_m, a; context=ctx_qa)
    f_a = map_apply_term(fx.f, a; context=ctx_qa)
    g1_q = map_apply_term(fx.g1, q; context=ctx_qa)
    g2_q = map_apply_term(fx.g2, q; context=ctx_qa)
    g1_pia = map_apply_term(fx.g1, pi_a; context=ctx_qa)
    g2_pia = map_apply_term(fx.g2, pi_a; context=ctx_qa)

    desc_cert = ProofCertificate((
        HypothesisNode(1),                         # 1: surj_pi
        HypothesisNode(2),                         # 2: fac_g1
        HypothesisNode(3),                         # 3: fac_g2
        HypothesisNode(4),                         # 4: g1_resp
        HypothesisNode(5),                         # 5: g2_resp
        HypothesisNode(6),                         # 6: B_sym
        HypothesisNode(7),                         # 7: B_trans
        ForAllElimNode(1, q),                      # 8: exists x in A, pi(x) =_Q q
        HypothesisNode(10),                        # 9: pi(a) =_Q q
        # g1(pi(a)) =_B g1(q) => g1(q) =_B g1(pi(a))
        ForAllElimNode(4, pi_a),                   # 10
        ForAllElimNode(10, q),                     # 11
        ImplicationElimNode(11, 9),                # 12: g1(pi(a)) =_B g1(q)
        ForAllElimNode(6, g1_pia),                 # 13
        ForAllElimNode(13, g1_q),                  # 14
        ImplicationElimNode(14, 12),               # 15: g1(q) =_B g1(pi(a))
        # g1(pi(a)) =_B f(a) => g1(q) =_B f(a)
        ForAllElimNode(2, a),                      # 16: g1(pi(a)) =_B f(a)
        ForAllElimNode(7, g1_q),                   # 17
        ForAllElimNode(17, g1_pia),                # 18
        ForAllElimNode(18, f_a),                   # 19
        ImplicationElimNode(19, 15),               # 20
        ImplicationElimNode(20, 16),               # 21: g1(q) =_B f(a)
        # g2(pi(a)) =_B f(a) => f(a) =_B g2(pi(a))
        ForAllElimNode(3, a),                      # 22: g2(pi(a)) =_B f(a)
        ForAllElimNode(6, g2_pia),                 # 23
        ForAllElimNode(23, f_a),                   # 24
        ImplicationElimNode(24, 22),               # 25: f(a) =_B g2(pi(a))
        # g2(pi(a)) =_B g2(q)
        ForAllElimNode(5, pi_a),                   # 26
        ForAllElimNode(26, q),                     # 27
        ImplicationElimNode(27, 9),                # 28: g2(pi(a)) =_B g2(q)
        # f(a) =_B g2(q)
        ForAllElimNode(7, f_a),                    # 29
        ForAllElimNode(29, g2_pia),                # 30
        ForAllElimNode(30, g2_q),                  # 31
        ImplicationElimNode(31, 25),               # 32
        ImplicationElimNode(32, 28),               # 33: f(a) =_B g2(q)
        # g1(q) =_B g2(q)
        ForAllElimNode(7, g1_q),                   # 34
        ForAllElimNode(34, f_a),                   # 35
        ForAllElimNode(35, g2_q),                  # 36
        ImplicationElimNode(36, 21),               # 37
        ImplicationElimNode(37, 33),               # 38: g1(q) =_B g2(q)
        ExistsElimNode(8, a, 38),                  # 39: g1(q) =_B g2(q) (discharging a)
        ForAllIntroNode(fx.target, q, 39),         # 40: forall q in Q, g1(q) =_B g2(q)
    ), 40)
    desc_prems = (TopLevelAxiomPremise(declaration_ref(fx.surj_ax)),
                  TopLevelAxiomPremise(declaration_ref(fx.fac1_ax)),
                  TopLevelAxiomPremise(declaration_ref(fx.fac2_ax)),
                  TopLevelAxiomPremise(declaration_ref(fx.g1_resp_ax)),
                  TopLevelAxiomPremise(declaration_ref(fx.g2_resp_ax)),
                  TopLevelAxiomPremise(declaration_ref(fx.B_sym_ax)),
                  TopLevelAxiomPremise(declaration_ref(fx.B_trans_ax)))
    checked_desc = checked_proof(t1, fx.target, desc_prems, desc_cert)
    @test verification_class(checked_desc) === KernelChecked
    t2, thm_desc = declare_theorem(t1, "PC005.quotient_descent_uniqueness",
        "Uniqueness of induced quotient map", fx.target, checked_desc)

    # Negative oracle: wrong goal must fail
    @test !proof_accepted(check_certificate(rep_cert;
        context=ProofContext((statement(fx.sym_ax), statement(fx.trans_ax))), goal=fx.target))

    verify_replay(t2, thm_rep; expected_axiom=fx.sym_ax)
    verify_replay(t2, thm_desc; expected_axiom=fx.surj_ax)
    global PC005_ASSUMPTIONS = length(explain(t2, thm_desc).admission_assumptions)
end
(tier1="PASS", authority="KERNEL_CHECKED", replay="PASS", kernel_targets=1,
    assumptions=3, admission_assumptions=PC005_ASSUMPTIONS, external_assumptions=1,
    proof_steps=4, kernel_steps=4, statement_steps=0)
