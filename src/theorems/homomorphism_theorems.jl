# Stage ALG5: Group Homomorphism Theorems.
#
# ALG5-A: `prove_homomorphism_preserves_identity`
# Theorem: For any GroupHomomorphism f : G -> H:
#   ∀x∈S_G, ∀y∈S_H, f(e_G(x)) =_H e_H(y)
# Proved from f(e_G ·_G e_G) =_H f(e_G) ·_H f(e_G) and left cancellation in H.

function homomorphism_preserves_identity_formula(hom::GroupHomomorphism)
    SG = algebra_carrier(hom.domain_group).symbol
    SH = algebra_carrier(hom.codomain_group).symbol
    eG_map = hom.domain_group.monoid.identity_sym
    eH_map = hom.codomain_group.monoid.identity_sym
    f = hom.map_sym
    return forall_in(SG, x ->
        forall_in(SH, y ->
            element_equality_formula(SH, apply_term(f, apply_term(eG_map, x)), apply_term(eH_map, y))
        )
    )
end

"""
    prove_homomorphism_preserves_identity(theory, hom::GroupHomomorphism, left_cancel_H::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

Prove `∀x∈S_G, ∀y∈S_H, f(e_G(x)) =_H e_H(y)` from multiplication preservation and left cancellation in `H`.
"""
function prove_homomorphism_preserves_identity(theory::TheorySnapshot,
        hom::GroupHomomorphism, left_cancel_H::Theorem;
        key::String = "$(hom.map_decl.semantic_key).preserves_identity",
        name::String = "Group homomorphism preserves identity")
    G = hom.domain_group
    H = hom.codomain_group
    opG = operation(G); opH = operation(H)
    SG = algebra_carrier(G).symbol; SH = algebra_carrier(H).symbol
    PG = opG.presentation.product_carrier.symbol
    PH = opH.presentation.product_carrier.symbol
    pG1 = opG.presentation.proj1_sym; pG2 = opG.presentation.proj2_sym; muG = opG.op_sym
    pH1 = opH.presentation.proj1_sym; pH2 = opH.presentation.proj2_sym; muH = opH.op_sym
    eG_map = G.monoid.identity_sym; eH_map = H.monoid.identity_sym
    f = hom.map_sym

    target = homomorphism_preserves_identity_formula(hom)

    x_p   = ParameterTerm("$(key).x", ObjectKind)
    y_p   = ParameterTerm("$(key).y", ObjectKind)
    pG_w  = ParameterTerm("$(key).pG",  ObjectKind)
    pH1_w = ParameterTerm("$(key).pH1", ObjectKind)
    pH2_w = ParameterTerm("$(key).pH2", ObjectKind)

    ctx_all = FormationContext(
        membership_formula(x_p, SG),
        membership_formula(y_p, SH),
        membership_formula(pG_w, PG),
        membership_formula(pH1_w, PH),
        membership_formula(pH2_w, PH)
    )

    inner_y = substitute_bound(target.body, x_p)

    eG  = apply_term(eG_map, x_p; context=ctx_all)
    eH  = apply_term(eH_map, y_p; context=ctx_all)
    feG = apply_term(f, eG; context=ctx_all)

    pG1_pG = apply_term(pG1, pG_w; context=ctx_all)
    pG2_pG = apply_term(pG2, pG_w; context=ctx_all)
    muG_pG = apply_term(muG, pG_w; context=ctx_all)
    f_pG1  = apply_term(f, pG1_pG; context=ctx_all)
    f_pG2  = apply_term(f, pG2_pG; context=ctx_all)
    f_muG  = apply_term(f, muG_pG; context=ctx_all)

    pH1_1 = apply_term(pH1, pH1_w; context=ctx_all); pH1_2 = apply_term(pH2, pH1_w; context=ctx_all); muH_1 = apply_term(muH, pH1_w; context=ctx_all)
    pH2_1 = apply_term(pH1, pH2_w; context=ctx_all); pH2_2 = apply_term(pH2, pH2_w; context=ctx_all); muH_2 = apply_term(muH, pH2_w; context=ctx_all)

    eG_pG2  = apply_term(eG_map, pG2_pG; context=ctx_all)
    eH_pH21 = apply_term(eH_map, pH2_1; context=ctx_all)

    # Premises:
    # 1: G.pair_exists, 2: H.pair_exists, 3: G.e_const, 4: H.e_const,
    # 5: G.left_id, 6: H.right_id, 7: hom.preserves_mul, 8: left_cancel_H,
    # 9: f.resp, 10: SG.sym, 11: SG.trans, 12: SH.sym, 13: SH.trans
    # Binders: 14: x in SG, 15: y in SH
    # Witnesses: 16: pG, 17: pair_pG, 18: pH1, 19: pair_pH1, 20: pH2, 21: pair_pH2
    b = _CertBuilder()
    h_exG    = _hyp!(b, 1)
    h_exH    = _hyp!(b, 2)
    h_eGc    = _hyp!(b, 3)
    h_eHc    = _hyp!(b, 4)
    h_lidG   = _hyp!(b, 5)
    h_ridH   = _hyp!(b, 6)
    h_pmul   = _hyp!(b, 7)
    h_lcanH  = _hyp!(b, 8)
    h_fresp  = _hyp!(b, 9)
    h_symG   = _hyp!(b, 10)
    h_transG = _hyp!(b, 11)
    h_symH   = _hyp!(b, 12)
    h_transH = _hyp!(b, 13)

    ex_pG  = _forall_elim!(b, _forall_elim!(b, h_exG, eG), eG)
    ex_pH1 = _forall_elim!(b, _forall_elim!(b, h_exH, feG), feG)
    ex_pH2 = _forall_elim!(b, _forall_elim!(b, h_exH, feG), eH)

    hpG  = _hyp!(b, 17); pG1_eG = _and_l!(b, hpG);  pG2_eG = _and_r!(b, hpG)
    hpH1 = _hyp!(b, 19); pH1_1_feG = _and_l!(b, hpH1); pH1_2_feG = _and_r!(b, hpH1)
    hpH2 = _hyp!(b, 21); pH2_1_feG = _and_l!(b, hpH2); pH2_2_eH  = _and_r!(b, hpH2)

    # 1. muG(pG) =_G eG -> f(muG(pG)) =_H f(eG)
    eG_eGpG2  = _forall_elim!(b, _forall_elim!(b, h_eGc, x_p), pG2_pG)
    pG1_eGpG2 = _eq_trans!(b, h_transG, pG1_pG, eG, eG_pG2, pG1_eG, eG_eGpG2)
    muG_pG2   = _imp_elim!(b, _forall_elim!(b, h_lidG, pG_w), pG1_eGpG2)
    muG_eG    = _eq_trans!(b, h_transG, muG_pG, pG2_pG, eG, muG_pG2, pG2_eG)
    fmuG_feG  = _map_resp!(b, h_fresp, muG_pG, eG, muG_eG)

    # 2. hom.preserves_mul(pG, pH1) -> f(muG(pG)) =_H muH(pH1)
    eG_pG1     = _eq_sym!(b, h_symG, pG1_pG, eG, pG1_eG)
    feG_fpG1   = _map_resp!(b, h_fresp, eG, pG1_pG, eG_pG1)
    pH1_1_fpG1 = _eq_trans!(b, h_transH, pH1_1, feG, f_pG1, pH1_1_feG, feG_fpG1)

    eG_pG2     = _eq_sym!(b, h_symG, pG2_pG, eG, pG2_eG)
    feG_fpG2   = _map_resp!(b, h_fresp, eG, pG2_pG, eG_pG2)
    pH1_2_fpG2 = _eq_trans!(b, h_transH, pH1_2, feG, f_pG2, pH1_2_feG, feG_fpG2)

    fmuG_muH1 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_pmul, pG_w), pH1_w), _and_intro!(b, pH1_1_fpG1, pH1_2_fpG2))
    muH1_fmuG = _eq_sym!(b, h_symH, f_muG, muH_1, fmuG_muH1)
    muH1_feG  = _eq_trans!(b, h_transH, muH_1, f_muG, feG, muH1_fmuG, fmuG_feG)

    # 3. muH(pH2) =_H f(eG) via H.right_id(pH2)
    eH_eHpH21   = _forall_elim!(b, _forall_elim!(b, h_eHc, y_p), pH2_1)
    pH2_2_eHpH21 = _eq_trans!(b, h_transH, pH2_2, eH, eH_pH21, pH2_2_eH, eH_eHpH21)
    muH2_pH2_1  = _imp_elim!(b, _forall_elim!(b, h_ridH, pH2_w), pH2_2_eHpH21)
    muH2_feG    = _eq_trans!(b, h_transH, muH_2, pH2_1, feG, muH2_pH2_1, pH2_1_feG)

    # 4. muH(pH1) =_H muH(pH2) and pH1_1(pH1) =_H pH2_1(pH2)
    feG_muH2    = _eq_sym!(b, h_symH, muH_2, feG, muH2_feG)
    muH1_muH2   = _eq_trans!(b, h_transH, muH_1, feG, muH_2, muH1_feG, feG_muH2)

    feG_pH2_1   = _eq_sym!(b, h_symH, pH2_1, feG, pH2_1_feG)
    pH1_1_pH2_1 = _eq_trans!(b, h_transH, pH1_1, feG, pH2_1, pH1_1_feG, feG_pH2_1)

    # 5. Apply left_cancel_H(pH1, pH2) -> pH1_2(pH1) =_H pH2_2(pH2)
    pH1_2_pH2_2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lcanH, pH1_w), pH2_w), _and_intro!(b, pH1_1_pH2_1, muH1_muH2))

    # 6. f(eG) =_H pH1_2(pH1) =_H pH2_2(pH2) =_H eH
    feG_pH1_2 = _eq_sym!(b, h_symH, pH1_2, feG, pH1_2_feG)
    feG_pH2_2 = _eq_trans!(b, h_transH, feG, pH1_2, pH2_2, feG_pH1_2, pH1_2_pH2_2)
    feG_eH    = _eq_trans!(b, h_transH, feG, pH2_2, eH, feG_pH2_2, pH2_2_eH)

    el_pH2 = _exists_elim!(b, ex_pH2, pH2_w, feG_eH)
    el_pH1 = _exists_elim!(b, ex_pH1, pH1_w, el_pH2)
    el_pG  = _exists_elim!(b, ex_pG,  pG_w,  el_pH1)
    f_y    = _forall_intro!(b, inner_y, y_p, el_pG)
    f_x    = _forall_intro!(b, target, x_p, f_y)

    cert = _finish(b, f_x)
    prems = (
        TopLevelAxiomPremise(declaration_ref(opG.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(opH.presentation.pair_exists)),
        _premise_for(G.monoid.identity_constant),
        _premise_for(H.monoid.identity_constant),
        _premise_for(G.monoid.left_identity),
        _premise_for(H.monoid.right_identity),
        _premise_for(hom.preserves_multiplication),
        TheoremPremise(declaration_ref(left_cancel_H)),
        AdmissionAssumptionPremise(hom.map_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
        AdmissionAssumptionPremise(algebra_carrier(H).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(H).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# Stage ALG-G2.1: Homomorphism Preserves Inverse
# Theorem: ∀a∈S_G, f(inv_G(a)) =_H inv_H(f(a))
# Reuses `homomorphism_preserves_identity` and `inverse_uniqueness_H` via TheoremPremise.
# ---------------------------------------------------------------------------

function homomorphism_preserves_inverse_formula(hom::GroupHomomorphism)
    SG = algebra_carrier(hom.domain_group).symbol
    SH = algebra_carrier(hom.codomain_group).symbol
    invG = hom.domain_group.inverse_sym
    invH = hom.codomain_group.inverse_sym
    f = hom.map_sym
    return forall_in(SG, a ->
        element_equality_formula(SH, apply_term(f, apply_term(invG, a)), apply_term(invH, apply_term(f, a)))
    )
end

"""
    prove_homomorphism_preserves_inverse(theory, hom::GroupHomomorphism,
        pres_id::Theorem, inv_uniq_H::Theorem; key, name) -> (TheorySnapshot, Theorem)

Prove `∀a∈S_G, f(inv_G(a)) =_H inv_H(f(a))` using multiplication preservation,
`homomorphism_preserves_identity`, and `inverse_uniqueness` in `H`.
"""
function prove_homomorphism_preserves_inverse(theory::TheorySnapshot,
        hom::GroupHomomorphism, pres_id::Theorem, inv_uniq_H::Theorem;
        key::String = "$(hom.map_decl.semantic_key).preserves_inverse",
        name::String = "Group homomorphism preserves inverse")
    G = hom.domain_group
    H = hom.codomain_group
    opG = operation(G); opH = operation(H)
    SG = algebra_carrier(G).symbol; SH = algebra_carrier(H).symbol
    PG = opG.presentation.product_carrier.symbol
    PH = opH.presentation.product_carrier.symbol
    pG1 = opG.presentation.proj1_sym; pG2 = opG.presentation.proj2_sym; muG = opG.op_sym
    pH1 = opH.presentation.proj1_sym; pH2 = opH.presentation.proj2_sym; muH = opH.op_sym
    eG_map = G.monoid.identity_sym; eH_map = H.monoid.identity_sym
    invG = G.inverse_sym; invH = H.inverse_sym
    f = hom.map_sym

    target = homomorphism_preserves_inverse_formula(hom)

    a_p  = ParameterTerm("hinv_a", ObjectKind)
    pH_p = ParameterTerm("hinv_pH", ObjectKind)
    qH_p = ParameterTerm("hinv_qH", ObjectKind)
    pG_w = ParameterTerm("hinv_pG", ObjectKind)

    ctx_a = FormationContext(membership_formula(a_p, SG))
    ctx_apH = FormationContext(membership_formula(a_p, SG), membership_formula(pH_p, PH))
    ctx_apHpG = FormationContext(membership_formula(a_p, SG), membership_formula(pH_p, PH), membership_formula(pG_w, PG))
    ctx_aqH = FormationContext(membership_formula(a_p, SG), membership_formula(qH_p, PH))

    fa_a = apply_term(f, a_p; context=ctx_a)
    finva_a = apply_term(f, apply_term(invG, a_p; context=ctx_a); context=ctx_a)
    invfa_a = apply_term(invH, fa_a; context=ctx_a)
    eH_fa_a = apply_term(eH_map, fa_a; context=ctx_a)

    # Subgoal 1: f(inv_G(a)) is left inverse of f(a) in H
    f_linv_goal = _is_product_eq_formula(opH, finva_a, fa_a, eH_fa_a; formation_context=ctx_a)
    ant_pH = and_formula(
        element_equality_formula(SH, apply_term(pH1, pH_p; context=ctx_apH), apply_term(f, apply_term(invG, a_p; context=ctx_apH); context=ctx_apH); formation_context=ctx_apH),
        element_equality_formula(SH, apply_term(pH2, pH_p; context=ctx_apH), apply_term(f, a_p; context=ctx_apH); formation_context=ctx_apH)
    )

    # Subgoal 2: inv_H(f(a)) is right inverse of f(a) in H
    f_rinv_goal = _is_product_eq_formula(opH, fa_a, invfa_a, eH_fa_a; formation_context=ctx_a)
    ant_qH = and_formula(
        element_equality_formula(SH, apply_term(pH1, qH_p; context=ctx_aqH), apply_term(f, a_p; context=ctx_aqH); formation_context=ctx_aqH),
        element_equality_formula(SH, apply_term(pH2, qH_p; context=ctx_aqH), apply_term(invH, apply_term(f, a_p; context=ctx_aqH); context=ctx_aqH); formation_context=ctx_aqH)
    )

    # Premises:
    # 1: inv_uniq_H, 2: pres_id, 3: hom.preserves_mul, 4: G.pair_exists,
    # 5: G.left_inv, 6: H.right_inv, 7: H.e_const, 8: G.inv.resp, 9: H.inv.resp, 10: f.resp,
    # 11: SG.sym, 12: SG.trans, 13: SH.sym, 14: SH.trans
    # Binder: 15: a∈SG
    # Subgoal 1: 16: pH, 17: ant_pH, 18: pG_w, 19: pair_pG
    # Subgoal 2: 16: qH, 17: ant_qH
    b = _CertBuilder()
    h_uniqH  = _hyp!(b, 1)
    h_presid = _hyp!(b, 2)
    h_pmul   = _hyp!(b, 3)
    h_exG    = _hyp!(b, 4)
    h_linvG  = _hyp!(b, 5)
    h_rinvH  = _hyp!(b, 6)
    h_eHc    = _hyp!(b, 7)
    h_invGr  = _hyp!(b, 8)
    h_invHr  = _hyp!(b, 9)
    h_fresp  = _hyp!(b, 10)
    h_symG   = _hyp!(b, 11)
    h_transG = _hyp!(b, 12)
    h_symH   = _hyp!(b, 13)
    h_transH = _hyp!(b, 14)

    # --- Subgoal 1 ---
    inva_1 = apply_term(invG, a_p; context=ctx_apHpG)
    fa_1   = apply_term(f, a_p; context=ctx_apHpG)
    finva_1 = apply_term(f, inva_1; context=ctx_apHpG)
    pH1_t  = apply_term(pH1, pH_p; context=ctx_apHpG); pH2_t = apply_term(pH2, pH_p; context=ctx_apHpG); muH_t = apply_term(muH, pH_p; context=ctx_apHpG)
    pG1_t  = apply_term(pG1, pG_w; context=ctx_apHpG); pG2_t = apply_term(pG2, pG_w; context=ctx_apHpG); muG_t = apply_term(muG, pG_w; context=ctx_apHpG)

    hpH = _hyp!(b, 17); pH1_finva = _and_l!(b, hpH); pH2_fa = _and_r!(b, hpH)
    ex_pG = _forall_elim!(b, _forall_elim!(b, h_exG, apply_term(invG, a_p; context=ctx_apH)), a_p)
    hpG = _hyp!(b, 19); pG1_inva = _and_l!(b, hpG); pG2_a = _and_r!(b, hpG)

    # muG(pG) = eG(pG2(pG)) via G.left_inv(pG)
    a_pG2 = _eq_sym!(b, h_symG, pG2_t, a_p, pG2_a)
    inva_invpG2 = _map_resp!(b, h_invGr, a_p, pG2_t, a_pG2)
    pG1_invpG2 = _eq_trans!(b, h_transG, pG1_t, inva_1, apply_term(invG, pG2_t; context=ctx_apHpG), pG1_inva, inva_invpG2)
    muG_eGpG2 = _imp_elim!(b, _forall_elim!(b, h_linvG, pG_w), pG1_invpG2)
    fmuG_feGpG2 = _map_resp!(b, h_fresp, muG_t, apply_term(eG_map, pG2_t; context=ctx_apHpG), muG_eGpG2)

    # f(eG(pG2(pG))) = eH(f(a)) via pres_id(pG2(pG), f(a))
    feGpG2_eHfa = _forall_elim!(b, _forall_elim!(b, h_presid, pG2_t), fa_1)

    # f(muG(pG)) = muH(pH) via hom.preserves_mul(pG, pH)
    inva_pG1 = _eq_sym!(b, h_symG, pG1_t, inva_1, pG1_inva)
    finva_fpG1 = _map_resp!(b, h_fresp, inva_1, pG1_t, inva_pG1)
    pH1_fpG1 = _eq_trans!(b, h_transH, pH1_t, finva_1, apply_term(f, pG1_t; context=ctx_apHpG), pH1_finva, finva_fpG1)
    fa_fpG2 = _map_resp!(b, h_fresp, a_p, pG2_t, a_pG2)
    pH2_fpG2 = _eq_trans!(b, h_transH, pH2_t, fa_1, apply_term(f, pG2_t; context=ctx_apHpG), pH2_fa, fa_fpG2)
    fmuG_muH = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_pmul, pG_w), pH_p), _and_intro!(b, pH1_fpG1, pH2_fpG2))

    # muH(pH) = f(muG(pG)) = f(eG(pG2)) = eH(f(a))
    muH_eHfa = _eq_chain!(b, h_transH, h_symH, [
        (muH_t, apply_term(f, muG_t; context=ctx_apHpG), :sym, fmuG_muH),
        (apply_term(f, muG_t; context=ctx_apHpG), apply_term(f, apply_term(eG_map, pG2_t; context=ctx_apHpG); context=ctx_apHpG), fmuG_feGpG2),
        (apply_term(f, apply_term(eG_map, pG2_t; context=ctx_apHpG); context=ctx_apHpG), apply_term(eH_map, fa_1; context=ctx_apHpG), feGpG2_eHfa),
    ])
    el_pG = _exists_elim!(b, ex_pG, pG_w, muH_eHfa)
    sg1 = _forall_intro!(b, f_linv_goal, pH_p, _imp_intro!(b, ant_pH, el_pG))

    # --- Subgoal 2: inv_H(f(a)) is right inverse of f(a) ---
    qH1_t = apply_term(pH1, qH_p; context=ctx_aqH); qH2_t = apply_term(pH2, qH_p; context=ctx_aqH); muqH_t = apply_term(muH, qH_p; context=ctx_aqH)
    fa_2 = apply_term(f, a_p; context=ctx_aqH); invfa_2 = apply_term(invH, fa_2; context=ctx_aqH)

    hqH = _hyp!(b, 17); qH1_fa = _and_l!(b, hqH); qH2_invfa = _and_r!(b, hqH)
    fa_qH1 = _eq_sym!(b, h_symH, qH1_t, fa_2, qH1_fa)
    invfa_invqH1 = _map_resp!(b, h_invHr, fa_2, qH1_t, fa_qH1)
    qH2_invqH1 = _eq_trans!(b, h_transH, qH2_t, invfa_2, apply_term(invH, qH1_t; context=ctx_aqH), qH2_invfa, invfa_invqH1)
    muqH_eHqH1 = _imp_elim!(b, _forall_elim!(b, h_rinvH, qH_p), qH2_invqH1)
    eHqH1_eHfa = _forall_elim!(b, _forall_elim!(b, h_eHc, qH1_t), fa_2)
    muqH_eHfa = _eq_trans!(b, h_transH, muqH_t, apply_term(eH_map, qH1_t; context=ctx_aqH), apply_term(eH_map, fa_2; context=ctx_aqH), muqH_eHqH1, eHqH1_eHfa)
    sg2 = _forall_intro!(b, f_rinv_goal, qH_p, _imp_intro!(b, ant_qH, muqH_eHfa))

    u1 = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_uniqH, fa_a), finva_a), invfa_a)
    res = _imp_elim!(b, _imp_elim!(b, u1, sg1), sg2)
    root = _forall_intro!(b, target, a_p, res)

    cert = _finish(b, root)
    prems = (
        TheoremPremise(declaration_ref(inv_uniq_H)),
        TheoremPremise(declaration_ref(pres_id)),
        _premise_for(hom.preserves_multiplication),
        TopLevelAxiomPremise(declaration_ref(opG.presentation.pair_exists)),
        _premise_for(G.left_inverse),
        _premise_for(H.right_inverse),
        _premise_for(H.monoid.identity_constant),
        AdmissionAssumptionPremise(G.inverse_resp_ref),
        AdmissionAssumptionPremise(H.inverse_resp_ref),
        AdmissionAssumptionPremise(hom.map_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
        AdmissionAssumptionPremise(algebra_carrier(H).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(H).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# Stage ALG-G2.2: Composition of Group Homomorphisms
# Given f : G → H, g : H → K, and h : G → K with explicit composition evidence
# ∀x∈S_G, h(x) =_K g(f(x)), prove `multiplication_preservation_formula(opG, opK, h)`
# and return a qualified `GroupHomomorphism` whose evidence is a `Theorem`!
# ---------------------------------------------------------------------------

"""
    prove_homomorphism_composition(theory, f_hom::GroupHomomorphism, g_hom::GroupHomomorphism,
        h_decl::MapDeclaration, h_resp_ref, comp_ev::AlgebraicEvidence; key, name)
        -> (TheorySnapshot, Theorem, GroupHomomorphism)

Prove that a map `h : G → K` satisfying `∀x∈S_G, h(x) =_K g(f(x))` preserves multiplication,
and return the resulting `Theorem` (`KernelChecked`) and qualified `GroupHomomorphism`.
"""
function prove_homomorphism_composition(theory::TheorySnapshot,
        f_hom::GroupHomomorphism, g_hom::GroupHomomorphism,
        h_decl::MapDeclaration, h_resp_ref, comp_ev::AlgebraicEvidence;
        key::String = "$(h_decl.semantic_key).preserves_mul_composition",
        name::String = "Composition of group homomorphisms preserves multiplication")
    G = f_hom.domain_group
    H = f_hom.codomain_group
    K = g_hom.codomain_group
    structure_identity(H) == structure_identity(g_hom.domain_group) ||
        throw(ArgumentError("Homomorphism composition mismatch: f_hom.codomain_group != g_hom.domain_group"))
    SG_decl = algebra_carrier(G).decl
    SK_decl = algebra_carrier(K).decl
    _verify_total_map_in_theory(theory, h_decl, h_resp_ref, SG_decl, SK_decl, "composite map h")
    h_sym = formal_symbol(h_decl)
    _verify_evidence(theory, comp_ev,
        map_composition_formula(algebra_carrier(G).symbol, algebra_carrier(K).symbol, f_hom.map_sym, g_hom.map_sym, h_sym),
        "map composition")

    opG = operation(G); opH = operation(H); opK = operation(K)
    SH = algebra_carrier(H).symbol; SK = algebra_carrier(K).symbol
    PG = opG.presentation.product_carrier.symbol
    PH = opH.presentation.product_carrier.symbol
    PK = opK.presentation.product_carrier.symbol
    pG1 = opG.presentation.proj1_sym; pG2 = opG.presentation.proj2_sym; muG = opG.op_sym
    pH1 = opH.presentation.proj1_sym; pH2 = opH.presentation.proj2_sym; muH = opH.op_sym
    pK1 = opK.presentation.proj1_sym; pK2 = opK.presentation.proj2_sym; muK = opK.op_sym
    f = f_hom.map_sym; g = g_hom.map_sym

    target = multiplication_preservation_formula(opG, opK, h_sym)

    pG_p = ParameterTerm("hcomp_pG", ObjectKind)
    pK_p = ParameterTerm("hcomp_pK", ObjectKind)
    pH_w = ParameterTerm("hcomp_pH", ObjectKind)

    ctx_GK = FormationContext(membership_formula(pG_p, PG), membership_formula(pK_p, PK))
    ctx_all = FormationContext(membership_formula(pG_p, PG), membership_formula(pK_p, PK), membership_formula(pH_w, PH))

    inner_pK = substitute_bound(target.body, pG_p)
    hyp_GK = and_formula(
        element_equality_formula(SK, apply_term(pK1, pK_p; context=ctx_GK), apply_term(h_sym, apply_term(pG1, pG_p; context=ctx_GK); context=ctx_GK); formation_context=ctx_GK),
        element_equality_formula(SK, apply_term(pK2, pK_p; context=ctx_GK), apply_term(h_sym, apply_term(pG2, pG_p; context=ctx_GK); context=ctx_GK); formation_context=ctx_GK)
    )

    pG1_t = apply_term(pG1, pG_p; context=ctx_all); pG2_t = apply_term(pG2, pG_p; context=ctx_all); muG_t = apply_term(muG, pG_p; context=ctx_all)
    pH1_t = apply_term(pH1, pH_w; context=ctx_all); pH2_t = apply_term(pH2, pH_w; context=ctx_all); muH_t = apply_term(muH, pH_w; context=ctx_all)
    pK1_t = apply_term(pK1, pK_p; context=ctx_all); pK2_t = apply_term(pK2, pK_p; context=ctx_all); muK_t = apply_term(muK, pK_p; context=ctx_all)

    # Premises:
    # 1: f.preserves_mul, 2: g.preserves_mul, 3: comp_ev, 4: H.pair_exists,
    # 5: g.resp, 6: SH.sym, 7: SK.trans
    # Binders: 8: pG, 9: pK, 10: hyp_GK, 11: pH_w, 12: pair_pH
    b = _CertBuilder()
    h_fmul   = _hyp!(b, 1)
    h_gmul   = _hyp!(b, 2)
    h_comp   = _hyp!(b, 3)
    h_exH    = _hyp!(b, 4)
    h_gresp  = _hyp!(b, 5)
    h_symH   = _hyp!(b, 6)
    h_transK = _hyp!(b, 7)
    h_GK     = _hyp!(b, 10); pK1_hpG1 = _and_l!(b, h_GK); pK2_hpG2 = _and_r!(b, h_GK)

    ex_pH = _forall_elim!(b, _forall_elim!(b, h_exH, apply_term(f, apply_term(pG1, pG_p; context=ctx_GK); context=ctx_GK)),
        apply_term(f, apply_term(pG2, pG_p; context=ctx_GK); context=ctx_GK))
    hpH = _hyp!(b, 12); pH1_fpG1 = _and_l!(b, hpH); pH2_fpG2 = _and_r!(b, hpH)

    # 1. f(muG(pG)) =_H muH(pH) -> g(f(muG(pG))) =_K g(muH(pH))
    fmuG_muH = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_fmul, pG_p), pH_w), _and_intro!(b, pH1_fpG1, pH2_fpG2))
    gfmuG_gmuH = _map_resp!(b, h_gresp, apply_term(f, muG_t; context=ctx_all), muH_t, fmuG_muH)

    # 2. g(muH(pH)) =_K muK(pK) via g.preserves_mul(pH, pK)
    hpG1_gfpG1 = _forall_elim!(b, h_comp, pG1_t)
    fpG1_pH1 = _eq_sym!(b, h_symH, pH1_t, apply_term(f, pG1_t; context=ctx_all), pH1_fpG1)
    gfpG1_gpH1 = _map_resp!(b, h_gresp, apply_term(f, pG1_t; context=ctx_all), pH1_t, fpG1_pH1)
    pK1_gpH1 = _eq_chain!(b, h_transK, 0, [
        (pK1_t, apply_term(h_sym, pG1_t; context=ctx_all), pK1_hpG1),
        (apply_term(h_sym, pG1_t; context=ctx_all), apply_term(g, apply_term(f, pG1_t; context=ctx_all); context=ctx_all), hpG1_gfpG1),
        (apply_term(g, apply_term(f, pG1_t; context=ctx_all); context=ctx_all), apply_term(g, pH1_t; context=ctx_all), gfpG1_gpH1),
    ])

    hpG2_gfpG2 = _forall_elim!(b, h_comp, pG2_t)
    fpG2_pH2 = _eq_sym!(b, h_symH, pH2_t, apply_term(f, pG2_t; context=ctx_all), pH2_fpG2)
    gfpG2_gpH2 = _map_resp!(b, h_gresp, apply_term(f, pG2_t; context=ctx_all), pH2_t, fpG2_pH2)
    pK2_gpH2 = _eq_chain!(b, h_transK, 0, [
        (pK2_t, apply_term(h_sym, pG2_t; context=ctx_all), pK2_hpG2),
        (apply_term(h_sym, pG2_t; context=ctx_all), apply_term(g, apply_term(f, pG2_t; context=ctx_all); context=ctx_all), hpG2_gfpG2),
        (apply_term(g, apply_term(f, pG2_t; context=ctx_all); context=ctx_all), apply_term(g, pH2_t; context=ctx_all), gfpG2_gpH2),
    ])
    gmuH_muK = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_gmul, pH_w), pK_p), _and_intro!(b, pK1_gpH1, pK2_gpH2))

    # 3. h(muG(pG)) = g(f(muG(pG))) = g(muH(pH)) = muK(pK)
    hmuG_gfmuG = _forall_elim!(b, h_comp, muG_t)
    hmuG_muK = _eq_chain!(b, h_transK, 0, [
        (apply_term(h_sym, muG_t; context=ctx_all), apply_term(g, apply_term(f, muG_t; context=ctx_all); context=ctx_all), hmuG_gfmuG),
        (apply_term(g, apply_term(f, muG_t; context=ctx_all); context=ctx_all), apply_term(g, muH_t; context=ctx_all), gfmuG_gmuH),
        (apply_term(g, muH_t; context=ctx_all), muK_t, gmuH_muK),
    ])

    el_pH = _exists_elim!(b, ex_pH, pH_w, hmuG_muK)
    root = _forall_intro!(b, target, pG_p, _forall_intro!(b, inner_pK, pK_p, _imp_intro!(b, hyp_GK, el_pH)))

    cert = _finish(b, root)
    prems = (
        _premise_for(f_hom.preserves_multiplication),
        _premise_for(g_hom.preserves_multiplication),
        _premise_for(comp_ev),
        TopLevelAxiomPremise(declaration_ref(opH.presentation.pair_exists)),
        AdmissionAssumptionPremise(g_hom.map_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(H).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(K).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    t_new, thm = declare_theorem(theory, key, name, target, checked)
    hom_comp = group_homomorphism(t_new, G, K, h_decl, h_resp_ref, thm)
    return t_new, thm, hom_comp
end

# ---------------------------------------------------------------------------
# Stage ALG-G2.3: Identity Homomorphism id_G : G → G
# Admits id_G with explicit identity-map axiom `∀x∈S_G, id_G(x) =_G x` and
# PROVES (KernelChecked!) that id_G preserves multiplication.
# ---------------------------------------------------------------------------

"""
    declare_identity_homomorphism(theory::TheorySnapshot, G::Group, prefix::String, name::String)
        -> (TheorySnapshot, Axiom, Theorem, GroupHomomorphism)

Admit an identity map `id_G : S_G → S_G` with explicit axiom `∀x∈S_G, id_G(x) =_G x`,
prove `multiplication_preservation_formula(opG, opG, id_G)` (`KernelChecked`), and return
`(t_new, id_ax, mul_thm, GroupHomomorphism)`.
"""
function declare_identity_homomorphism(theory::TheorySnapshot, G::Group,
        prefix::String, name::String)
    op = operation(G)
    S_decl = algebra_carrier(G).decl
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym

    t1, id_decl, id_sym, id_resp = _admit_total_map(theory, "$(prefix).id", "$(name) identity map", S_decl, S_decl)
    t2, id_ax = declare_axiom(t1, "$(prefix).id_law", "$(name) identity map law", identity_map_formula(S, id_sym))

    target = multiplication_preservation_formula(op, op, id_sym)
    p_p = ParameterTerm("idhom_p", ObjectKind)
    q_p = ParameterTerm("idhom_q", ObjectKind)
    ctx_pq = FormationContext(membership_formula(p_p, P), membership_formula(q_p, P))
    inner_q = substitute_bound(target.body, p_p)
    hyp_pq = and_formula(
        element_equality_formula(S, apply_term(p1, q_p; context=ctx_pq), apply_term(id_sym, apply_term(p1, p_p; context=ctx_pq); context=ctx_pq); formation_context=ctx_pq),
        element_equality_formula(S, apply_term(p2, q_p; context=ctx_pq), apply_term(id_sym, apply_term(p2, p_p; context=ctx_pq); context=ctx_pq); formation_context=ctx_pq)
    )

    p1p = apply_term(p1, p_p; context=ctx_pq); p2p = apply_term(p2, p_p; context=ctx_pq); mup = apply_term(mu, p_p; context=ctx_pq)
    p1q = apply_term(p1, q_p; context=ctx_pq); p2q = apply_term(p2, q_p; context=ctx_pq); muq = apply_term(mu, q_p; context=ctx_pq)

    # Premises: 1: id_ax, 2: pair_unique, 3: mu.resp, 4: S.sym, 5: S.trans
    # Binders: 6: p, 7: q, 8: hyp_pq
    b = _CertBuilder()
    h_id    = _hyp!(b, 1)
    h_uniq  = _hyp!(b, 2)
    h_mu_r  = _hyp!(b, 3)
    h_sym   = _hyp!(b, 4)
    h_trans = _hyp!(b, 5)
    h_pq    = _hyp!(b, 8); p1q_idp1p = _and_l!(b, h_pq); p2q_idp2p = _and_r!(b, h_pq)

    # p1(q) = id(p1(p)) = p1(p) and p2(q) = id(p2(p)) = p2(p) => mu(p) = mu(q)
    p1p_p1q = _eq_chain!(b, h_trans, h_sym, [
        (p1p, apply_term(id_sym, p1p; context=ctx_pq), :sym, _forall_elim!(b, h_id, p1p)),
        (apply_term(id_sym, p1p; context=ctx_pq), p1q, :sym, p1q_idp1p),
    ])
    p2p_p2q = _eq_chain!(b, h_trans, h_sym, [
        (p2p, apply_term(id_sym, p2p; context=ctx_pq), :sym, _forall_elim!(b, h_id, p2p)),
        (apply_term(id_sym, p2p; context=ctx_pq), p2q, :sym, p2q_idp2p),
    ])
    mup_muq = _op_congruence!(b, h_uniq, h_mu_r, p_p, q_p, p1p_p1q, p2p_p2q)
    idmup_muq = _eq_trans!(b, h_trans, apply_term(id_sym, mup; context=ctx_pq), mup, muq, _forall_elim!(b, h_id, mup), mup_muq)
    root = _forall_intro!(b, target, p_p, _forall_intro!(b, inner_q, q_p, _imp_intro!(b, hyp_pq, idmup_muq)))

    cert = _finish(b, root)
    prems = (
        TopLevelAxiomPremise(declaration_ref(id_ax)),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)),
        AdmissionAssumptionPremise(op.op_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(t2, target, prems, cert)
    t3, mul_thm = declare_theorem(t2, "$(prefix).id_preserves_mul", "$(name) identity preserves multiplication", target, checked)
    hom = group_homomorphism(t3, G, G, id_decl, id_resp, mul_thm)
    return t3, id_ax, mul_thm, hom
end
