# Stage P2A-MT: KernelChecked Heterogeneous Module Theorems (MT1, MT2, MT3).
#
# All proofs operate over genuine two-sorted heterogeneous scalar multiplication
# `λ : R × M → M` with distinct scalar carrier `R` (`=_R`) and vector carrier `M` (`=_M`).

# ---------------------------------------------------------------------------
# MT1: Zero Scalar Action (0_R · m =_M 0_M)
# ---------------------------------------------------------------------------

"""
    prove_module_zero_scalar(theory, lm::LeftModule, add_M_lcancel::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked heterogeneous proof of `0_R · m =_M 0_M` in any `LeftModule`,
using scalar additivity `(0_R + 0_R)·m = 0_R·m + 0_R·m` and `M`'s additive left cancellation.
"""
function prove_module_zero_scalar(theory::TheorySnapshot, lm::LeftModule, add_M_lcancel::Theorem;
        key::String = "$(operation_key(lm.action)).zero_scalar",
        name::String = "LeftModule zero scalar action (0_R · m = 0_M)")
    _verify_left_module_in_theory(theory, lm, "prove_module_zero_scalar")
    addM_G = forget_to_group(lm.additive)
    _verify_evidence(theory, add_M_lcancel, left_cancellation_formula(addM_G), "M additive left cancellation")

    R_ring = lm.scalar_ring.ring
    addR_op = additive_operation(R_ring); addM_op = operation(lm.additive); act = lm.action
    R_car = algebra_carrier(R_ring); M_car = algebra_carrier(lm.additive)
    R_sym = R_car.symbol; M_sym = M_car.symbol
    PR = addR_op.presentation.product_carrier.symbol
    r1 = addR_op.presentation.proj1_sym; r2 = addR_op.presentation.proj2_sym; addR = addR_op.op_sym
    PM = addM_op.presentation.product_carrier.symbol
    a1 = addM_op.presentation.proj1_sym; a2 = addM_op.presentation.proj2_sym; addM = addM_op.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    zR = zero_sym(R_ring); zM = addM_G.monoid.identity_sym

    target = left_action_zero_scalar_formula(zR, zM, act)

    p_p  = ParameterTerm("mzs_p", ObjectKind)
    r_p  = ParameterTerm("mzs_r", ObjectKind)
    s_w  = ParameterTerm("mzs_s", ObjectKind)   # (0_R(r), 0_R(r)) in P_{+R}
    s2_w = ParameterTerm("mzs_s2", ObjectKind)  # (smul(p), smul(p)) in P_{+M}
    s3_w = ParameterTerm("mzs_s3", ObjectKind)  # (smul(p), 0_M(c2(p))) in P_{+M}

    ctx = FormationContext(
        membership_formula(p_p, Pact), membership_formula(r_p, R_sym),
        membership_formula(s_w, PR), membership_formula(s2_w, PM), membership_formula(s3_w, PM)
    )
    c1p = apply_term(c1, p_p; context=ctx); c2p = apply_term(c2, p_p; context=ctx); smulp = apply_term(smul, p_p; context=ctx)
    zRr = apply_term(zR, r_p; context=ctx); zMc2p = apply_term(zM, c2p; context=ctx)
    r1s = apply_term(r1, s_w; context=ctx); r2s = apply_term(r2, s_w; context=ctx); addRs = apply_term(addR, s_w; context=ctx)
    a1s2 = apply_term(a1, s2_w; context=ctx); a2s2 = apply_term(a2, s2_w; context=ctx); addMs2 = apply_term(addM, s2_w; context=ctx)
    a1s3 = apply_term(a1, s3_w; context=ctx); a2s3 = apply_term(a2, s3_w; context=ctx); addMs3 = apply_term(addM, s3_w; context=ctx)

    f_r = substitute_bound(target.body, p_p)
    f_imp = substitute_bound(f_r.body, r_p)

    # Premises:
    # 1: addR.pair_exists, 2: addM.pair_exists, 3: lm.scalar_add, 4: addR.left_id, 5: addR.zero_const,
    # 6: addM.right_id, 7: addM.zero_const, 8: add_M_lcancel,
    # 9: R.sym, 10: R.trans, 11: M.refl, 12: M.sym, 13: M.trans
    # Bound: 14:p, 15:r, 16:c1(p)=0_R(r), 17:s, 18:pair_s, 19:s2, 20:pair_s2, 21:s3, 22:pair_s3
    b = _CertBuilder()
    h_exR = _hyp!(b, 1); h_exM = _hyp!(b, 2); h_sadd = _hyp!(b, 3)
    h_lidR = _hyp!(b, 4); h_zcR = _hyp!(b, 5); h_ridM = _hyp!(b, 6); h_zcM = _hyp!(b, 7)
    h_lcM = _hyp!(b, 8); h_symR = _hyp!(b, 9); h_transR = _hyp!(b, 10)
    h_reflM = _hyp!(b, 11); h_symM = _hyp!(b, 12); h_transM = _hyp!(b, 13)

    c1p_zRr = _hyp!(b, 16)
    ex_s = _forall_elim!(b, _forall_elim!(b, h_exR, zRr), zRr)
    hs = _hyp!(b, 18); r1s_z = _and_l!(b, hs); r2s_z = _and_r!(b, hs)

    ex_s2 = _forall_elim!(b, _forall_elim!(b, h_exM, smulp), smulp)
    hs2 = _hyp!(b, 20); a1s2_sp = _and_l!(b, hs2); a2s2_sp = _and_r!(b, hs2)

    ex_s3 = _forall_elim!(b, _forall_elim!(b, h_exM, smulp), zMc2p)
    hs3 = _hyp!(b, 22); a1s3_sp = _and_l!(b, hs3); a2s3_zM = _and_r!(b, hs3)

    # addR(s) = r2(s) = zRr
    zRr_zRr2s = _forall_elim!(b, _forall_elim!(b, h_zcR, r_p), r2s)
    r1s_zRr2s = _eq_trans!(b, h_transR, r1s, zRr, apply_term(zR, r2s; context=ctx), r1s_z, zRr_zRr2s)
    addRs_r2s = _imp_elim!(b, _forall_elim!(b, h_lidR, s_w), r1s_zRr2s)
    addRs_zRr = _eq_trans!(b, h_transR, addRs, r2s, zRr, addRs_r2s, r2s_z)

    # scalar_add(s, p, p, p, s2) => smul(p) =_M addM(s2)
    c1p_addRs = _eq_chain!(b, h_transR, h_symR, [(c1p, zRr, c1p_zRr), (zRr, addRs, :sym, addRs_zRr)])
    c1p_r1s   = _eq_chain!(b, h_transR, h_symR, [(c1p, zRr, c1p_zRr), (zRr, r1s, :sym, r1s_z)])
    c1p_r2s   = _eq_chain!(b, h_transR, h_symR, [(c1p, zRr, c1p_zRr), (zRr, r2s, :sym, r2s_z)])
    c2p_refl  = _eq_refl!(b, h_reflM, c2p)
    sa_ant = _and_intro!(b,
        _and_intro!(b, c1p_addRs, _and_intro!(b, c1p_r1s, c2p_refl)),
        _and_intro!(b, _and_intro!(b, c1p_r2s, c2p_refl), _and_intro!(b, a1s2_sp, a2s2_sp))
    )
    smulp_addMs2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_sadd, s_w), p_p), p_p), p_p), s2_w), sa_ant)

    # addM(s3) = a1(s3) = smul(p)
    zMc2p_zMa1s3 = _forall_elim!(b, _forall_elim!(b, h_zcM, c2p), a1s3)
    a2s3_zMa1s3 = _eq_trans!(b, h_transM, a2s3, zMc2p, apply_term(zM, a1s3; context=ctx), a2s3_zM, zMc2p_zMa1s3)
    addMs3_a1s3 = _imp_elim!(b, _forall_elim!(b, h_ridM, s3_w), a2s3_zMa1s3)
    addMs3_sp = _eq_trans!(b, h_transM, addMs3, a1s3, smulp, addMs3_a1s3, a1s3_sp)

    # Left cancellation in M on (s2, s3)
    a1s2_a1s3 = _eq_chain!(b, h_transM, h_symM, [(a1s2, smulp, a1s2_sp), (smulp, a1s3, :sym, a1s3_sp)])
    addMs2_addMs3 = _eq_chain!(b, h_transM, h_symM, [(addMs2, smulp, :sym, smulp_addMs2), (smulp, addMs3, :sym, addMs3_sp)])
    a2s2_a2s3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lcM, s2_w), s3_w), _and_intro!(b, a1s2_a1s3, addMs2_addMs3))

    smulp_zM = _eq_chain!(b, h_transM, h_symM, [(smulp, a2s2, :sym, a2s2_sp), (a2s2, a2s3, a2s2_a2s3), (a2s3, zMc2p, a2s3_zM)])

    el_s3 = _exists_elim!(b, ex_s3, s3_w, smulp_zM)
    el_s2 = _exists_elim!(b, ex_s2, s2_w, el_s3)
    el_s  = _exists_elim!(b, ex_s, s_w, el_s2)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_s)
    fr_n  = _forall_intro!(b, f_r, r_p, imp_n)
    fp_n  = _forall_intro!(b, target, p_p, fr_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(addR_op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(addM_op.presentation.pair_exists)),
        _premise_for(lm.scalar_add),
        _premise_for(R_ring.additive.group.monoid.left_identity),
        _premise_for(R_ring.additive.group.monoid.identity_constant),
        _premise_for(addM_G.monoid.right_identity),
        _premise_for(addM_G.monoid.identity_constant),
        TheoremPremise(declaration_ref(add_M_lcancel)),
        AdmissionAssumptionPremise(R_car.sym_ref),
        AdmissionAssumptionPremise(R_car.trans_ref),
        AdmissionAssumptionPremise(M_car.refl_ref),
        AdmissionAssumptionPremise(M_car.sym_ref),
        AdmissionAssumptionPremise(M_car.trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# MT2: Zero Vector Action (r · 0_M =_M 0_M)
# ---------------------------------------------------------------------------

"""
    prove_module_zero_vector(theory, lm::LeftModule, add_M_lcancel::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked heterogeneous proof of `r · 0_M =_M 0_M` in any `LeftModule`,
using vector additivity `r·(0_M + 0_M) = r·0_M + r·0_M` and `M`'s additive left cancellation.
"""
function prove_module_zero_vector(theory::TheorySnapshot, lm::LeftModule, add_M_lcancel::Theorem;
        key::String = "$(operation_key(lm.action)).zero_vector",
        name::String = "LeftModule zero vector action (r · 0_M = 0_M)")
    _verify_left_module_in_theory(theory, lm, "prove_module_zero_vector")
    addM_G = forget_to_group(lm.additive)
    _verify_evidence(theory, add_M_lcancel, left_cancellation_formula(addM_G), "M additive left cancellation")

    R_car = algebra_carrier(lm.scalar_ring); M_car = algebra_carrier(lm.additive)
    addM_op = operation(lm.additive); act = lm.action
    PM = addM_op.presentation.product_carrier.symbol
    a1 = addM_op.presentation.proj1_sym; a2 = addM_op.presentation.proj2_sym; addM = addM_op.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    zM = addM_G.monoid.identity_sym

    target = left_action_zero_vector_formula(zM, act)

    p_p  = ParameterTerm("mzv_p", ObjectKind)
    s_w  = ParameterTerm("mzv_s", ObjectKind)   # (0_M(c2(p)), 0_M(c2(p))) in P_{+M}
    s2_w = ParameterTerm("mzv_s2", ObjectKind)  # (smul(p), smul(p)) in P_{+M}
    s3_w = ParameterTerm("mzv_s3", ObjectKind)  # (smul(p), 0_M(c2(p))) in P_{+M}

    ctx = FormationContext(
        membership_formula(p_p, Pact), membership_formula(s_w, PM),
        membership_formula(s2_w, PM), membership_formula(s3_w, PM)
    )
    c1p = apply_term(c1, p_p; context=ctx); c2p = apply_term(c2, p_p; context=ctx); smulp = apply_term(smul, p_p; context=ctx)
    zMc2p = apply_term(zM, c2p; context=ctx)
    a1s = apply_term(a1, s_w; context=ctx); a2s = apply_term(a2, s_w; context=ctx); addMs = apply_term(addM, s_w; context=ctx)
    a1s2 = apply_term(a1, s2_w; context=ctx); a2s2 = apply_term(a2, s2_w; context=ctx); addMs2 = apply_term(addM, s2_w; context=ctx)
    a1s3 = apply_term(a1, s3_w; context=ctx); a2s3 = apply_term(a2, s3_w; context=ctx); addMs3 = apply_term(addM, s3_w; context=ctx)

    f_imp = substitute_bound(target.body, p_p)

    # Premises:
    # 1: addM.pair_exists, 2: lm.vector_add, 3: addM.left_id, 4: addM.right_id, 5: addM.zero_const,
    # 6: add_M_lcancel, 7: R.refl, 8: M.sym, 9: M.trans
    b = _CertBuilder()
    h_exM = _hyp!(b, 1); h_vadd = _hyp!(b, 2); h_lidM = _hyp!(b, 3); h_ridM = _hyp!(b, 4)
    h_zcM = _hyp!(b, 5); h_lcM = _hyp!(b, 6); h_reflR = _hyp!(b, 7); h_symM = _hyp!(b, 8); h_transM = _hyp!(b, 9)

    c2p_zM = _hyp!(b, 11)
    ex_s = _forall_elim!(b, _forall_elim!(b, h_exM, zMc2p), zMc2p)
    hs = _hyp!(b, 13); a1s_z = _and_l!(b, hs); a2s_z = _and_r!(b, hs)

    ex_s2 = _forall_elim!(b, _forall_elim!(b, h_exM, smulp), smulp)
    hs2 = _hyp!(b, 15); a1s2_sp = _and_l!(b, hs2); a2s2_sp = _and_r!(b, hs2)

    ex_s3 = _forall_elim!(b, _forall_elim!(b, h_exM, smulp), zMc2p)
    hs3 = _hyp!(b, 17); a1s3_sp = _and_l!(b, hs3); a2s3_z = _and_r!(b, hs3)

    zMc2p_zMa2s = _forall_elim!(b, _forall_elim!(b, h_zcM, c2p), a2s)
    a1s_zMa2s = _eq_trans!(b, h_transM, a1s, zMc2p, apply_term(zM, a2s; context=ctx), a1s_z, zMc2p_zMa2s)
    addMs_a2s = _imp_elim!(b, _forall_elim!(b, h_lidM, s_w), a1s_zMa2s)
    addMs_zM = _eq_trans!(b, h_transM, addMs, a2s, zMc2p, addMs_a2s, a2s_z)

    c2p_addMs = _eq_chain!(b, h_transM, h_symM, [(c2p, zMc2p, c2p_zM), (zMc2p, addMs, :sym, addMs_zM)])
    c1p_refl  = _eq_refl!(b, h_reflR, c1p)
    c2p_a1s   = _eq_chain!(b, h_transM, h_symM, [(c2p, zMc2p, c2p_zM), (zMc2p, a1s, :sym, a1s_z)])
    c2p_a2s   = _eq_chain!(b, h_transM, h_symM, [(c2p, zMc2p, c2p_zM), (zMc2p, a2s, :sym, a2s_z)])
    va_ant = _and_intro!(b,
        _and_intro!(b, c2p_addMs, _and_intro!(b, c1p_refl, c2p_a1s)),
        _and_intro!(b, _and_intro!(b, c1p_refl, c2p_a2s), _and_intro!(b, a1s2_sp, a2s2_sp))
    )
    smulp_addMs2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_vadd, s_w), p_p), p_p), p_p), s2_w), va_ant)

    zMc2p_zMa1s3 = _forall_elim!(b, _forall_elim!(b, h_zcM, c2p), a1s3)
    a2s3_zMa1s3 = _eq_trans!(b, h_transM, a2s3, zMc2p, apply_term(zM, a1s3; context=ctx), a2s3_z, zMc2p_zMa1s3)
    addMs3_a1s3 = _imp_elim!(b, _forall_elim!(b, h_ridM, s3_w), a2s3_zMa1s3)
    addMs3_sp = _eq_trans!(b, h_transM, addMs3, a1s3, smulp, addMs3_a1s3, a1s3_sp)

    a1s2_a1s3 = _eq_chain!(b, h_transM, h_symM, [(a1s2, smulp, a1s2_sp), (smulp, a1s3, :sym, a1s3_sp)])
    addMs2_addMs3 = _eq_chain!(b, h_transM, h_symM, [(addMs2, smulp, :sym, smulp_addMs2), (smulp, addMs3, :sym, addMs3_sp)])
    a2s2_a2s3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lcM, s2_w), s3_w), _and_intro!(b, a1s2_a1s3, addMs2_addMs3))

    smulp_zM = _eq_chain!(b, h_transM, h_symM, [(smulp, a2s2, :sym, a2s2_sp), (a2s2, a2s3, a2s2_a2s3), (a2s3, zMc2p, a2s3_z)])

    el_s3 = _exists_elim!(b, ex_s3, s3_w, smulp_zM)
    el_s2 = _exists_elim!(b, ex_s2, s2_w, el_s3)
    el_s  = _exists_elim!(b, ex_s, s_w, el_s2)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_s)
    fp_n  = _forall_intro!(b, target, p_p, imp_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(addM_op.presentation.pair_exists)),
        _premise_for(lm.vector_add),
        _premise_for(addM_G.monoid.left_identity),
        _premise_for(addM_G.monoid.right_identity),
        _premise_for(addM_G.monoid.identity_constant),
        TheoremPremise(declaration_ref(add_M_lcancel)),
        AdmissionAssumptionPremise(R_car.refl_ref),
        AdmissionAssumptionPremise(M_car.sym_ref),
        AdmissionAssumptionPremise(M_car.trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
