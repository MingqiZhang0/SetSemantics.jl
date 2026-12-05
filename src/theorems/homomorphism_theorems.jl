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
