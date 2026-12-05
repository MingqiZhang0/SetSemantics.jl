# Stage P2A-RT: KernelChecked Fundamental Ring Theorems (RT1–RT5, RT7).
#
# Every theorem here is proved from Ring / UnitalRing axioms and existing Group theorems
# (additive cancellation, double inverse) without assuming zero absorption as an axiom.

# ---------------------------------------------------------------------------
# RT1: Right Zero Absorption (a · 0 = 0)
# ---------------------------------------------------------------------------

"""
    prove_ring_right_zero_absorption(theory, R::Ring, add_lcancel::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof of `a · 0 =_R 0` in any `Ring`, using left distributivity and
additive left cancellation (NOT assuming zero absorption as an axiom).
"""
function prove_ring_right_zero_absorption(theory::TheorySnapshot, R::Ring, add_lcancel::Theorem;
        key::String = "$(operation_key(multiplicative_operation(R))).right_zero_absorption",
        name::String = "Ring right zero absorption (a · 0 = 0)")
    _verify_ring_in_theory(theory, R, "prove_ring_right_zero_absorption")
    add_G = forget_to_group(R.additive)
    _verify_evidence(theory, add_lcancel, left_cancellation_formula(add_G), "additive left cancellation")

    add_op = additive_operation(R); mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    Padd = add_op.presentation.product_carrier.symbol
    a1 = add_op.presentation.proj1_sym; a2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    Pmul = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(R)

    target = right_zero_absorption_formula(mul_op, z)

    p_p  = ParameterTerm("rz_p", ObjectKind)
    s_w  = ParameterTerm("rz_s", ObjectKind)   # (0(m1(p)), 0(m1(p))) in P_+
    s2_w = ParameterTerm("rz_s2", ObjectKind)  # (mul(p), mul(p)) in P_+
    s3_w = ParameterTerm("rz_s3", ObjectKind)  # (mul(p), 0(m1(p))) in P_+

    ctx = FormationContext(
        membership_formula(p_p, Pmul), membership_formula(s_w, Padd),
        membership_formula(s2_w, Padd), membership_formula(s3_w, Padd)
    )
    m1p = apply_term(m1, p_p; context=ctx); m2p = apply_term(m2, p_p; context=ctx); mulp = apply_term(mul, p_p; context=ctx)
    zm1p = apply_term(z, m1p; context=ctx)
    a1s = apply_term(a1, s_w; context=ctx); a2s = apply_term(a2, s_w; context=ctx); adds = apply_term(add, s_w; context=ctx)
    a1s2 = apply_term(a1, s2_w; context=ctx); a2s2 = apply_term(a2, s2_w; context=ctx); adds2 = apply_term(add, s2_w; context=ctx)
    a1s3 = apply_term(a1, s3_w; context=ctx); a2s3 = apply_term(a2, s3_w; context=ctx); adds3 = apply_term(add, s3_w; context=ctx)

    f_imp = substitute_bound(target.body, p_p)

    # Premises:
    # 1: add.pair_exists, 2: R.left_dist, 3: add.left_id, 4: add.right_id, 5: add.zero_const,
    # 6: add_lcancel, 7: S.refl, 8: S.sym, 9: S.trans
    # Bound: 10: p∈Pmul, 11: m2(p)=0(m1(p)), 12: s∈Padd, 13: pair_s, 14: s2∈Padd, 15: pair_s2, 16: s3∈Padd, 17: pair_s3
    b = _CertBuilder()
    h_exA = _hyp!(b, 1); h_ldist = _hyp!(b, 2); h_lid = _hyp!(b, 3); h_rid = _hyp!(b, 4)
    h_zconst = _hyp!(b, 5); h_lc = _hyp!(b, 6); h_refl = _hyp!(b, 7); h_sym = _hyp!(b, 8); h_trans = _hyp!(b, 9)

    m2p_z = _hyp!(b, 11)
    ex_s = _forall_elim!(b, _forall_elim!(b, h_exA, zm1p), zm1p)
    hs = _hyp!(b, 13); a1s_z = _and_l!(b, hs); a2s_z = _and_r!(b, hs)

    ex_s2 = _forall_elim!(b, _forall_elim!(b, h_exA, mulp), mulp)
    hs2 = _hyp!(b, 15); a1s2_mp = _and_l!(b, hs2); a2s2_mp = _and_r!(b, hs2)

    ex_s3 = _forall_elim!(b, _forall_elim!(b, h_exA, mulp), zm1p)
    hs3 = _hyp!(b, 17); a1s3_mp = _and_l!(b, hs3); a2s3_z = _and_r!(b, hs3)

    # add(s) = a2(s) = zm1p
    z_m1p_a2s = _forall_elim!(b, _forall_elim!(b, h_zconst, m1p), a2s)
    a1s_za2s = _eq_trans!(b, h_trans, a1s, zm1p, apply_term(z, a2s; context=ctx), a1s_z, z_m1p_a2s)
    adds_a2s = _imp_elim!(b, _forall_elim!(b, h_lid, s_w), a1s_za2s)
    adds_z = _eq_trans!(b, h_trans, adds, a2s, zm1p, adds_a2s, a2s_z)

    # left_distributivity(s, p, p, p, s2) => mul(p) = add(s2)
    m2p_adds = _eq_chain!(b, h_trans, h_sym, [(m2p, zm1p, m2p_z), (zm1p, adds, :sym, adds_z)])
    m1p_refl = _eq_refl!(b, h_refl, m1p)
    m2p_a1s  = _eq_chain!(b, h_trans, h_sym, [(m2p, zm1p, m2p_z), (zm1p, a1s, :sym, a1s_z)])
    m2p_a2s  = _eq_chain!(b, h_trans, h_sym, [(m2p, zm1p, m2p_z), (zm1p, a2s, :sym, a2s_z)])
    ld_ant = _and_intro!(b,
        _and_intro!(b, m2p_adds, _and_intro!(b, m1p_refl, m2p_a1s)),
        _and_intro!(b, _and_intro!(b, m1p_refl, m2p_a2s), _and_intro!(b, a1s2_mp, a2s2_mp))
    )
    mulp_adds2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_ldist, s_w), p_p), p_p), p_p), s2_w), ld_ant)

    # add(s3) = a1(s3) = mul(p)
    z_m1p_a1s3 = _forall_elim!(b, _forall_elim!(b, h_zconst, m1p), a1s3)
    a2s3_za1s3 = _eq_trans!(b, h_trans, a2s3, zm1p, apply_term(z, a1s3; context=ctx), a2s3_z, z_m1p_a1s3)
    adds3_a1s3 = _imp_elim!(b, _forall_elim!(b, h_rid, s3_w), a2s3_za1s3)
    adds3_mp = _eq_trans!(b, h_trans, adds3, a1s3, mulp, adds3_a1s3, a1s3_mp)

    # Left cancellation on (s2, s3): a1(s2)=a1(s3) ∧ add(s2)=add(s3) => a2(s2)=a2(s3)
    a1s2_a1s3 = _eq_chain!(b, h_trans, h_sym, [(a1s2, mulp, a1s2_mp), (mulp, a1s3, :sym, a1s3_mp)])
    adds2_adds3 = _eq_chain!(b, h_trans, h_sym, [(adds2, mulp, :sym, mulp_adds2), (mulp, adds3, :sym, adds3_mp)])
    a2s2_a2s3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lc, s2_w), s3_w), _and_intro!(b, a1s2_a1s3, adds2_adds3))

    mulp_z = _eq_chain!(b, h_trans, h_sym, [(mulp, a2s2, :sym, a2s2_mp), (a2s2, a2s3, a2s2_a2s3), (a2s3, zm1p, a2s3_z)])

    el_s3 = _exists_elim!(b, ex_s3, s3_w, mulp_z)
    el_s2 = _exists_elim!(b, ex_s2, s2_w, el_s3)
    el_s  = _exists_elim!(b, ex_s, s_w, el_s2)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_s)
    fp_n  = _forall_intro!(b, target, p_p, imp_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_exists)),
        _premise_for(R.left_distributivity),
        _premise_for(add_G.monoid.left_identity),
        _premise_for(add_G.monoid.right_identity),
        _premise_for(add_G.monoid.identity_constant),
        TheoremPremise(declaration_ref(add_lcancel)),
        AdmissionAssumptionPremise(algebra_carrier(R).refl_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# RT2: Left Zero Absorption (0 · a = 0)
# ---------------------------------------------------------------------------

"""
    prove_ring_left_zero_absorption(theory, R::Ring, add_lcancel::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof of `0 · a =_R 0` in any `Ring`, using right distributivity and
additive left cancellation.
"""
function prove_ring_left_zero_absorption(theory::TheorySnapshot, R::Ring, add_lcancel::Theorem;
        key::String = "$(operation_key(multiplicative_operation(R))).left_zero_absorption",
        name::String = "Ring left zero absorption (0 · a = 0)")
    _verify_ring_in_theory(theory, R, "prove_ring_left_zero_absorption")
    add_G = forget_to_group(R.additive)
    _verify_evidence(theory, add_lcancel, left_cancellation_formula(add_G), "additive left cancellation")

    add_op = additive_operation(R); mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    Padd = add_op.presentation.product_carrier.symbol
    a1 = add_op.presentation.proj1_sym; a2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    Pmul = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(R)

    target = left_zero_absorption_formula(mul_op, z)

    p_p  = ParameterTerm("lz_p", ObjectKind)
    s_w  = ParameterTerm("lz_s", ObjectKind)
    s2_w = ParameterTerm("lz_s2", ObjectKind)
    s3_w = ParameterTerm("lz_s3", ObjectKind)

    ctx = FormationContext(
        membership_formula(p_p, Pmul), membership_formula(s_w, Padd),
        membership_formula(s2_w, Padd), membership_formula(s3_w, Padd)
    )
    m1p = apply_term(m1, p_p; context=ctx); m2p = apply_term(m2, p_p; context=ctx); mulp = apply_term(mul, p_p; context=ctx)
    zm2p = apply_term(z, m2p; context=ctx)
    a1s = apply_term(a1, s_w; context=ctx); a2s = apply_term(a2, s_w; context=ctx); adds = apply_term(add, s_w; context=ctx)
    a1s2 = apply_term(a1, s2_w; context=ctx); a2s2 = apply_term(a2, s2_w; context=ctx); adds2 = apply_term(add, s2_w; context=ctx)
    a1s3 = apply_term(a1, s3_w; context=ctx); a2s3 = apply_term(a2, s3_w; context=ctx); adds3 = apply_term(add, s3_w; context=ctx)

    f_imp = substitute_bound(target.body, p_p)

    b = _CertBuilder()
    h_exA = _hyp!(b, 1); h_rdist = _hyp!(b, 2); h_lid = _hyp!(b, 3); h_rid = _hyp!(b, 4)
    h_zconst = _hyp!(b, 5); h_lc = _hyp!(b, 6); h_refl = _hyp!(b, 7); h_sym = _hyp!(b, 8); h_trans = _hyp!(b, 9)

    m1p_z = _hyp!(b, 11)
    ex_s = _forall_elim!(b, _forall_elim!(b, h_exA, zm2p), zm2p)
    hs = _hyp!(b, 13); a1s_z = _and_l!(b, hs); a2s_z = _and_r!(b, hs)

    ex_s2 = _forall_elim!(b, _forall_elim!(b, h_exA, mulp), mulp)
    hs2 = _hyp!(b, 15); a1s2_mp = _and_l!(b, hs2); a2s2_mp = _and_r!(b, hs2)

    ex_s3 = _forall_elim!(b, _forall_elim!(b, h_exA, mulp), zm2p)
    hs3 = _hyp!(b, 17); a1s3_mp = _and_l!(b, hs3); a2s3_z = _and_r!(b, hs3)

    z_m2p_a2s = _forall_elim!(b, _forall_elim!(b, h_zconst, m2p), a2s)
    a1s_za2s = _eq_trans!(b, h_trans, a1s, zm2p, apply_term(z, a2s; context=ctx), a1s_z, z_m2p_a2s)
    adds_a2s = _imp_elim!(b, _forall_elim!(b, h_lid, s_w), a1s_za2s)
    adds_z = _eq_trans!(b, h_trans, adds, a2s, zm2p, adds_a2s, a2s_z)

    # right_distributivity(s, p, p, p, s2) => mul(p) = add(s2)
    m1p_adds = _eq_chain!(b, h_trans, h_sym, [(m1p, zm2p, m1p_z), (zm2p, adds, :sym, adds_z)])
    m2p_refl = _eq_refl!(b, h_refl, m2p)
    m1p_a1s  = _eq_chain!(b, h_trans, h_sym, [(m1p, zm2p, m1p_z), (zm2p, a1s, :sym, a1s_z)])
    m1p_a2s  = _eq_chain!(b, h_trans, h_sym, [(m1p, zm2p, m1p_z), (zm2p, a2s, :sym, a2s_z)])
    rd_ant = _and_intro!(b,
        _and_intro!(b, m1p_adds, _and_intro!(b, m1p_a1s, m2p_refl)),
        _and_intro!(b, _and_intro!(b, m1p_a2s, m2p_refl), _and_intro!(b, a1s2_mp, a2s2_mp))
    )
    mulp_adds2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_rdist, s_w), p_p), p_p), p_p), s2_w), rd_ant)

    z_m2p_a1s3 = _forall_elim!(b, _forall_elim!(b, h_zconst, m2p), a1s3)
    a2s3_za1s3 = _eq_trans!(b, h_trans, a2s3, zm2p, apply_term(z, a1s3; context=ctx), a2s3_z, z_m2p_a1s3)
    adds3_a1s3 = _imp_elim!(b, _forall_elim!(b, h_rid, s3_w), a2s3_za1s3)
    adds3_mp = _eq_trans!(b, h_trans, adds3, a1s3, mulp, adds3_a1s3, a1s3_mp)

    a1s2_a1s3 = _eq_chain!(b, h_trans, h_sym, [(a1s2, mulp, a1s2_mp), (mulp, a1s3, :sym, a1s3_mp)])
    adds2_adds3 = _eq_chain!(b, h_trans, h_sym, [(adds2, mulp, :sym, mulp_adds2), (mulp, adds3, :sym, adds3_mp)])
    a2s2_a2s3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lc, s2_w), s3_w), _and_intro!(b, a1s2_a1s3, adds2_adds3))

    mulp_z = _eq_chain!(b, h_trans, h_sym, [(mulp, a2s2, :sym, a2s2_mp), (a2s2, a2s3, a2s2_a2s3), (a2s3, zm2p, a2s3_z)])

    el_s3 = _exists_elim!(b, ex_s3, s3_w, mulp_z)
    el_s2 = _exists_elim!(b, ex_s2, s2_w, el_s3)
    el_s  = _exists_elim!(b, ex_s, s_w, el_s2)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_s)
    fp_n  = _forall_intro!(b, target, p_p, imp_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_exists)),
        _premise_for(R.right_distributivity),
        _premise_for(add_G.monoid.left_identity),
        _premise_for(add_G.monoid.right_identity),
        _premise_for(add_G.monoid.identity_constant),
        TheoremPremise(declaration_ref(add_lcancel)),
        AdmissionAssumptionPremise(algebra_carrier(R).refl_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# RT3: Left Negation ((-a) · b = -(a · b))
# ---------------------------------------------------------------------------

function ring_left_negation_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    neg = neg_sym(R)
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(m1, p), apply_term(neg, apply_term(m1, q))),
                    element_equality_formula(S, apply_term(m2, p), apply_term(m2, q))
                ),
                element_equality_formula(S, apply_term(mul, p), apply_term(neg, apply_term(mul, q)))
            )
        )
    )
end

"""
    prove_ring_left_negation(theory, R::Ring, lzero_thm::Theorem, add_rcancel::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof of `(-a) · b =_R -(a · b)` in any `Ring`, using right distributivity,
RT2 (`0 · b = 0`), and additive right cancellation.
"""
function prove_ring_left_negation(theory::TheorySnapshot, R::Ring, lzero_thm::Theorem, add_rcancel::Theorem;
        key::String = "$(operation_key(multiplicative_operation(R))).left_negation",
        name::String = "Ring left negation ((-a)·b = -(a·b))")
    _verify_ring_in_theory(theory, R, "prove_ring_left_negation")
    add_G = forget_to_group(R.additive)
    mul_op = multiplicative_operation(R)
    add_op = additive_operation(R)
    z = zero_sym(R); neg = neg_sym(R)
    _verify_evidence(theory, lzero_thm, left_zero_absorption_formula(mul_op, z), "left zero absorption")
    _verify_evidence(theory, add_rcancel, right_cancellation_formula(add_G), "additive right cancellation")

    S = algebra_carrier(R).symbol
    Padd = add_op.presentation.product_carrier.symbol
    a1 = add_op.presentation.proj1_sym; a2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    Pmul = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym

    target = ring_left_negation_formula(R)

    p_p  = ParameterTerm("ln_p", ObjectKind)
    q_p  = ParameterTerm("ln_q", ObjectKind)
    s_w  = ParameterTerm("ln_s", ObjectKind)   # (-m1(q), m1(q)) in P_+
    m0_w = ParameterTerm("ln_m0", ObjectKind)  # (add(s), m2(q)) in P_·
    s2_w = ParameterTerm("ln_s2", ObjectKind)  # (mul(p), mul(q)) in P_+
    s3_w = ParameterTerm("ln_s3", ObjectKind)  # (-mul(q), mul(q)) in P_+

    ctx = FormationContext(
        membership_formula(p_p, Pmul), membership_formula(q_p, Pmul),
        membership_formula(s_w, Padd), membership_formula(m0_w, Pmul),
        membership_formula(s2_w, Padd), membership_formula(s3_w, Padd)
    )
    m1p = apply_term(m1, p_p; context=ctx); m2p = apply_term(m2, p_p; context=ctx); mulp = apply_term(mul, p_p; context=ctx)
    m1q = apply_term(m1, q_p; context=ctx); m2q = apply_term(m2, q_p; context=ctx); mulq = apply_term(mul, q_p; context=ctx)
    neg_m1q = apply_term(neg, m1q; context=ctx); neg_mulq = apply_term(neg, mulq; context=ctx)
    a1s = apply_term(a1, s_w; context=ctx); a2s = apply_term(a2, s_w; context=ctx); adds = apply_term(add, s_w; context=ctx)
    m1m0 = apply_term(m1, m0_w; context=ctx); m2m0 = apply_term(m2, m0_w; context=ctx); mulm0 = apply_term(mul, m0_w; context=ctx)
    a1s2 = apply_term(a1, s2_w; context=ctx); a2s2 = apply_term(a2, s2_w; context=ctx); adds2 = apply_term(add, s2_w; context=ctx)
    a1s3 = apply_term(a1, s3_w; context=ctx); a2s3 = apply_term(a2, s3_w; context=ctx); adds3 = apply_term(add, s3_w; context=ctx)

    f_q = substitute_bound(target.body, p_p)
    f_imp = substitute_bound(f_q.body, q_p)

    # Premises:
    # 1: add.pair_exists, 2: mul.pair_exists, 3: R.right_dist, 4: lzero_thm,
    # 5: add.left_inv, 6: add.zero_const, 7: add.neg_resp, 8: add_rcancel, 9: S.sym, 10: S.trans
    # Bound: 11:p, 12:q, 13:ant, 14:s, 15:pair_s, 16:m0, 17:pair_m0, 18:s2, 19:pair_s2, 20:s3, 21:pair_s3
    b = _CertBuilder()
    h_exA = _hyp!(b, 1); h_exM = _hyp!(b, 2); h_rdist = _hyp!(b, 3); h_lz = _hyp!(b, 4)
    h_linv = _hyp!(b, 5); h_zconst = _hyp!(b, 6); h_negr = _hyp!(b, 7); h_rc = _hyp!(b, 8)
    h_sym = _hyp!(b, 9); h_trans = _hyp!(b, 10)

    h_ant = _hyp!(b, 13); m1p_negm1q = _and_l!(b, h_ant); m2p_m2q = _and_r!(b, h_ant)

    ex_s = _forall_elim!(b, _forall_elim!(b, h_exA, neg_m1q), m1q)
    hs = _hyp!(b, 15); a1s_negm1q = _and_l!(b, hs); a2s_m1q = _and_r!(b, hs)

    ex_m0 = _forall_elim!(b, _forall_elim!(b, h_exM, adds), m2q)
    hm0 = _hyp!(b, 17); m1m0_adds = _and_l!(b, hm0); m2m0_m2q = _and_r!(b, hm0)

    ex_s2 = _forall_elim!(b, _forall_elim!(b, h_exA, mulp), mulq)
    hs2 = _hyp!(b, 19); a1s2_mp = _and_l!(b, hs2); a2s2_mq = _and_r!(b, hs2)

    ex_s3 = _forall_elim!(b, _forall_elim!(b, h_exA, neg_mulq), mulq)
    hs3 = _hyp!(b, 21); a1s3_negmq = _and_l!(b, hs3); a2s3_mq = _and_r!(b, hs3)

    # right_distributivity(s, m0, p, q, s2) => mul(m0) = add(s2)
    m1p_a1s = _eq_chain!(b, h_trans, h_sym, [(m1p, neg_m1q, m1p_negm1q), (neg_m1q, a1s, :sym, a1s_negm1q)])
    m2p_m2m0 = _eq_chain!(b, h_trans, h_sym, [(m2p, m2q, m2p_m2q), (m2q, m2m0, :sym, m2m0_m2q)])
    m1q_a2s = _eq_sym!(b, h_sym, a2s, m1q, a2s_m1q)
    m2q_m2m0 = _eq_sym!(b, h_sym, m2m0, m2q, m2m0_m2q)
    rd_ant = _and_intro!(b,
        _and_intro!(b, m1m0_adds, _and_intro!(b, m1p_a1s, m2p_m2m0)),
        _and_intro!(b, _and_intro!(b, m1q_a2s, m2q_m2m0), _and_intro!(b, a1s2_mp, a2s2_mq))
    )
    mulm0_adds2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_rdist, s_w), m0_w), p_p), q_p), s2_w), rd_ant)

    # add(s) = 0(a2(s)) by left_inv
    negm1q_nega2s = _map_resp!(b, h_negr, m1q, a2s, m1q_a2s)
    a1s_nega2s = _eq_trans!(b, h_trans, a1s, neg_m1q, apply_term(neg, a2s; context=ctx), a1s_negm1q, negm1q_nega2s)
    adds_za2s = _imp_elim!(b, _forall_elim!(b, h_linv, s_w), a1s_nega2s)

    # mul(m0) = 0(m2(m0)) by lzero_thm
    za2s_zm2m0 = _forall_elim!(b, _forall_elim!(b, h_zconst, a2s), m2m0)
    m1m0_zm2m0 = _eq_chain!(b, h_trans, h_sym, [(m1m0, adds, m1m0_adds), (adds, apply_term(z, a2s; context=ctx), adds_za2s), (apply_term(z, a2s; context=ctx), apply_term(z, m2m0; context=ctx), za2s_zm2m0)])
    mulm0_zm2m0 = _imp_elim!(b, _forall_elim!(b, h_lz, m0_w), m1m0_zm2m0)

    # add(s3) = 0(a2(s3)) by left_inv
    mulq_a2s3 = _eq_sym!(b, h_sym, a2s3, mulq, a2s3_mq)
    negmq_nega2s3 = _map_resp!(b, h_negr, mulq, a2s3, mulq_a2s3)
    a1s3_nega2s3 = _eq_trans!(b, h_trans, a1s3, neg_mulq, apply_term(neg, a2s3; context=ctx), a1s3_negmq, negmq_nega2s3)
    adds3_za2s3 = _imp_elim!(b, _forall_elim!(b, h_linv, s3_w), a1s3_nega2s3)

    # add(s2) = mul(m0) = 0(m2(m0)) = 0(a2(s3)) = add(s3), and a2(s2) = mul(q) = a2(s3)
    zm2m0_za2s3 = _forall_elim!(b, _forall_elim!(b, h_zconst, m2m0), a2s3)
    adds2_adds3 = _eq_chain!(b, h_trans, h_sym, [
        (adds2, mulm0, :sym, mulm0_adds2),
        (mulm0, apply_term(z, m2m0; context=ctx), mulm0_zm2m0),
        (apply_term(z, m2m0; context=ctx), apply_term(z, a2s3; context=ctx), zm2m0_za2s3),
        (apply_term(z, a2s3; context=ctx), adds3, :sym, adds3_za2s3)
    ])
    a2s2_a2s3 = _eq_chain!(b, h_trans, h_sym, [(a2s2, mulq, a2s2_mq), (mulq, a2s3, :sym, a2s3_mq)])
    a1s2_a1s3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_rc, s2_w), s3_w), _and_intro!(b, a2s2_a2s3, adds2_adds3))

    mulp_negmq = _eq_chain!(b, h_trans, h_sym, [(mulp, a1s2, :sym, a1s2_mp), (a1s2, a1s3, a1s2_a1s3), (a1s3, neg_mulq, a1s3_negmq)])

    el_s3 = _exists_elim!(b, ex_s3, s3_w, mulp_negmq)
    el_s2 = _exists_elim!(b, ex_s2, s2_w, el_s3)
    el_m0 = _exists_elim!(b, ex_m0, m0_w, el_s2)
    el_s  = _exists_elim!(b, ex_s, s_w, el_m0)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_s)
    fq_n  = _forall_intro!(b, f_q, q_p, imp_n)
    fp_n  = _forall_intro!(b, target, p_p, fq_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        _premise_for(R.right_distributivity),
        TheoremPremise(declaration_ref(lzero_thm)),
        _premise_for(add_G.left_inverse),
        _premise_for(add_G.monoid.identity_constant),
        AdmissionAssumptionPremise(add_G.inverse_resp_ref),
        TheoremPremise(declaration_ref(add_rcancel)),
        AdmissionAssumptionPremise(algebra_carrier(R).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# RT4: Right Negation (a · (-b) = -(a · b))
# ---------------------------------------------------------------------------

function ring_right_negation_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    neg = neg_sym(R)
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(m1, p), apply_term(m1, q)),
                    element_equality_formula(S, apply_term(m2, p), apply_term(neg, apply_term(m2, q)))
                ),
                element_equality_formula(S, apply_term(mul, p), apply_term(neg, apply_term(mul, q)))
            )
        )
    )
end

"""
    prove_ring_right_negation(theory, R::Ring, rzero_thm::Theorem, add_rcancel::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof of `a · (-b) =_R -(a · b)` in any `Ring`, using left distributivity,
RT1 (`a · 0 = 0`), and additive right cancellation.
"""
function prove_ring_right_negation(theory::TheorySnapshot, R::Ring, rzero_thm::Theorem, add_rcancel::Theorem;
        key::String = "$(operation_key(multiplicative_operation(R))).right_negation",
        name::String = "Ring right negation (a·(-b) = -(a·b))")
    _verify_ring_in_theory(theory, R, "prove_ring_right_negation")
    add_G = forget_to_group(R.additive)
    mul_op = multiplicative_operation(R)
    add_op = additive_operation(R)
    z = zero_sym(R); neg = neg_sym(R)
    _verify_evidence(theory, rzero_thm, right_zero_absorption_formula(mul_op, z), "right zero absorption")
    _verify_evidence(theory, add_rcancel, right_cancellation_formula(add_G), "additive right cancellation")

    S = algebra_carrier(R).symbol
    Padd = add_op.presentation.product_carrier.symbol
    a1 = add_op.presentation.proj1_sym; a2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    Pmul = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym

    target = ring_right_negation_formula(R)

    p_p  = ParameterTerm("rn_p", ObjectKind)
    q_p  = ParameterTerm("rn_q", ObjectKind)
    s_w  = ParameterTerm("rn_s", ObjectKind)   # (-m2(q), m2(q)) in P_+
    m0_w = ParameterTerm("rn_m0", ObjectKind)  # (m1(q), add(s)) in P_·
    s2_w = ParameterTerm("rn_s2", ObjectKind)  # (mul(p), mul(q)) in P_+
    s3_w = ParameterTerm("rn_s3", ObjectKind)  # (-mul(q), mul(q)) in P_+

    ctx = FormationContext(
        membership_formula(p_p, Pmul), membership_formula(q_p, Pmul),
        membership_formula(s_w, Padd), membership_formula(m0_w, Pmul),
        membership_formula(s2_w, Padd), membership_formula(s3_w, Padd)
    )
    m1p = apply_term(m1, p_p; context=ctx); m2p = apply_term(m2, p_p; context=ctx); mulp = apply_term(mul, p_p; context=ctx)
    m1q = apply_term(m1, q_p; context=ctx); m2q = apply_term(m2, q_p; context=ctx); mulq = apply_term(mul, q_p; context=ctx)
    neg_m2q = apply_term(neg, m2q; context=ctx); neg_mulq = apply_term(neg, mulq; context=ctx)
    a1s = apply_term(a1, s_w; context=ctx); a2s = apply_term(a2, s_w; context=ctx); adds = apply_term(add, s_w; context=ctx)
    m1m0 = apply_term(m1, m0_w; context=ctx); m2m0 = apply_term(m2, m0_w; context=ctx); mulm0 = apply_term(mul, m0_w; context=ctx)
    a1s2 = apply_term(a1, s2_w; context=ctx); a2s2 = apply_term(a2, s2_w; context=ctx); adds2 = apply_term(add, s2_w; context=ctx)
    a1s3 = apply_term(a1, s3_w; context=ctx); a2s3 = apply_term(a2, s3_w; context=ctx); adds3 = apply_term(add, s3_w; context=ctx)

    f_q = substitute_bound(target.body, p_p)
    f_imp = substitute_bound(f_q.body, q_p)

    b = _CertBuilder()
    h_exA = _hyp!(b, 1); h_exM = _hyp!(b, 2); h_ldist = _hyp!(b, 3); h_rz = _hyp!(b, 4)
    h_linv = _hyp!(b, 5); h_zconst = _hyp!(b, 6); h_negr = _hyp!(b, 7); h_rc = _hyp!(b, 8)
    h_sym = _hyp!(b, 9); h_trans = _hyp!(b, 10)

    h_ant = _hyp!(b, 13); m1p_m1q = _and_l!(b, h_ant); m2p_negm2q = _and_r!(b, h_ant)

    ex_s = _forall_elim!(b, _forall_elim!(b, h_exA, neg_m2q), m2q)
    hs = _hyp!(b, 15); a1s_negm2q = _and_l!(b, hs); a2s_m2q = _and_r!(b, hs)

    ex_m0 = _forall_elim!(b, _forall_elim!(b, h_exM, m1q), adds)
    hm0 = _hyp!(b, 17); m1m0_m1q = _and_l!(b, hm0); m2m0_adds = _and_r!(b, hm0)

    ex_s2 = _forall_elim!(b, _forall_elim!(b, h_exA, mulp), mulq)
    hs2 = _hyp!(b, 19); a1s2_mp = _and_l!(b, hs2); a2s2_mq = _and_r!(b, hs2)

    ex_s3 = _forall_elim!(b, _forall_elim!(b, h_exA, neg_mulq), mulq)
    hs3 = _hyp!(b, 21); a1s3_negmq = _and_l!(b, hs3); a2s3_mq = _and_r!(b, hs3)

    # left_distributivity(s, m0, p, q, s2) => mul(m0) = add(s2)
    m1p_m1m0 = _eq_chain!(b, h_trans, h_sym, [(m1p, m1q, m1p_m1q), (m1q, m1m0, :sym, m1m0_m1q)])
    m2p_a1s  = _eq_chain!(b, h_trans, h_sym, [(m2p, neg_m2q, m2p_negm2q), (neg_m2q, a1s, :sym, a1s_negm2q)])
    m1q_m1m0 = _eq_sym!(b, h_sym, m1m0, m1q, m1m0_m1q)
    m2q_a2s  = _eq_sym!(b, h_sym, a2s, m2q, a2s_m2q)
    ld_ant = _and_intro!(b,
        _and_intro!(b, m2m0_adds, _and_intro!(b, m1p_m1m0, m2p_a1s)),
        _and_intro!(b, _and_intro!(b, m1q_m1m0, m2q_a2s), _and_intro!(b, a1s2_mp, a2s2_mq))
    )
    mulm0_adds2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_ldist, s_w), m0_w), p_p), q_p), s2_w), ld_ant)

    negm2q_nega2s = _map_resp!(b, h_negr, m2q, a2s, m2q_a2s)
    a1s_nega2s = _eq_trans!(b, h_trans, a1s, neg_m2q, apply_term(neg, a2s; context=ctx), a1s_negm2q, negm2q_nega2s)
    adds_za2s = _imp_elim!(b, _forall_elim!(b, h_linv, s_w), a1s_nega2s)

    za2s_zm1m0 = _forall_elim!(b, _forall_elim!(b, h_zconst, a2s), m1m0)
    m2m0_zm1m0 = _eq_chain!(b, h_trans, h_sym, [(m2m0, adds, m2m0_adds), (adds, apply_term(z, a2s; context=ctx), adds_za2s), (apply_term(z, a2s; context=ctx), apply_term(z, m1m0; context=ctx), za2s_zm1m0)])
    mulm0_zm1m0 = _imp_elim!(b, _forall_elim!(b, h_rz, m0_w), m2m0_zm1m0)

    mulq_a2s3 = _eq_sym!(b, h_sym, a2s3, mulq, a2s3_mq)
    negmq_nega2s3 = _map_resp!(b, h_negr, mulq, a2s3, mulq_a2s3)
    a1s3_nega2s3 = _eq_trans!(b, h_trans, a1s3, neg_mulq, apply_term(neg, a2s3; context=ctx), a1s3_negmq, negmq_nega2s3)
    adds3_za2s3 = _imp_elim!(b, _forall_elim!(b, h_linv, s3_w), a1s3_nega2s3)

    zm1m0_za2s3 = _forall_elim!(b, _forall_elim!(b, h_zconst, m1m0), a2s3)
    adds2_adds3 = _eq_chain!(b, h_trans, h_sym, [
        (adds2, mulm0, :sym, mulm0_adds2),
        (mulm0, apply_term(z, m1m0; context=ctx), mulm0_zm1m0),
        (apply_term(z, m1m0; context=ctx), apply_term(z, a2s3; context=ctx), zm1m0_za2s3),
        (apply_term(z, a2s3; context=ctx), adds3, :sym, adds3_za2s3)
    ])
    a2s2_a2s3 = _eq_chain!(b, h_trans, h_sym, [(a2s2, mulq, a2s2_mq), (mulq, a2s3, :sym, a2s3_mq)])
    a1s2_a1s3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_rc, s2_w), s3_w), _and_intro!(b, a2s2_a2s3, adds2_adds3))

    mulp_negmq = _eq_chain!(b, h_trans, h_sym, [(mulp, a1s2, :sym, a1s2_mp), (a1s2, a1s3, a1s2_a1s3), (a1s3, neg_mulq, a1s3_negmq)])

    el_s3 = _exists_elim!(b, ex_s3, s3_w, mulp_negmq)
    el_s2 = _exists_elim!(b, ex_s2, s2_w, el_s3)
    el_m0 = _exists_elim!(b, ex_m0, m0_w, el_s2)
    el_s  = _exists_elim!(b, ex_s, s_w, el_m0)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_s)
    fq_n  = _forall_intro!(b, f_q, q_p, imp_n)
    fp_n  = _forall_intro!(b, target, p_p, fq_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        _premise_for(R.left_distributivity),
        TheoremPremise(declaration_ref(rzero_thm)),
        _premise_for(add_G.left_inverse),
        _premise_for(add_G.monoid.identity_constant),
        AdmissionAssumptionPremise(add_G.inverse_resp_ref),
        TheoremPremise(declaration_ref(add_rcancel)),
        AdmissionAssumptionPremise(algebra_carrier(R).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# RT5: Product of Two Negations ((-a) · (-b) = a · b)
# ---------------------------------------------------------------------------

function ring_neg_times_neg_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    neg = neg_sym(R)
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(m1, p), apply_term(neg, apply_term(m1, q))),
                    element_equality_formula(S, apply_term(m2, p), apply_term(neg, apply_term(m2, q)))
                ),
                element_equality_formula(S, apply_term(mul, p), apply_term(mul, q))
            )
        )
    )
end

"""
    prove_ring_neg_times_neg(theory, R::Ring, lneg_thm::Theorem, rneg_thm::Theorem,
        add_double_inv::Theorem; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of `(-a) · (-b) =_R a · b`, composing RT3, RT4, and additive double inverse.
"""
function prove_ring_neg_times_neg(theory::TheorySnapshot, R::Ring,
        lneg_thm::Theorem, rneg_thm::Theorem, add_double_inv::Theorem;
        key::String = "$(operation_key(multiplicative_operation(R))).neg_times_neg",
        name::String = "Ring product of two negations ((-a)·(-b) = a·b)")
    _verify_ring_in_theory(theory, R, "prove_ring_neg_times_neg")
    add_G = forget_to_group(R.additive)
    mul_op = multiplicative_operation(R)
    _verify_evidence(theory, lneg_thm, ring_left_negation_formula(R), "RT3 left negation")
    _verify_evidence(theory, rneg_thm, ring_right_negation_formula(R), "RT4 right negation")
    _verify_evidence(theory, add_double_inv, double_inverse_formula(add_G), "additive double inverse")

    S = algebra_carrier(R).symbol
    Pmul = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    neg = neg_sym(R)

    target = ring_neg_times_neg_formula(R)

    p_p = ParameterTerm("nn_p", ObjectKind)
    q_p = ParameterTerm("nn_q", ObjectKind)
    r_w = ParameterTerm("nn_r", ObjectKind)  # (m1(q), -m2(q)) in P_·

    ctx = FormationContext(membership_formula(p_p, Pmul), membership_formula(q_p, Pmul), membership_formula(r_w, Pmul))
    m1p = apply_term(m1, p_p; context=ctx); m2p = apply_term(m2, p_p; context=ctx); mulp = apply_term(mul, p_p; context=ctx)
    m1q = apply_term(m1, q_p; context=ctx); m2q = apply_term(m2, q_p; context=ctx); mulq = apply_term(mul, q_p; context=ctx)
    m1r = apply_term(m1, r_w; context=ctx); m2r = apply_term(m2, r_w; context=ctx); mulr = apply_term(mul, r_w; context=ctx)
    neg_m1q = apply_term(neg, m1q; context=ctx); neg_m2q = apply_term(neg, m2q; context=ctx)
    neg_mulr = apply_term(neg, mulr; context=ctx); neg_mulq = apply_term(neg, mulq; context=ctx)
    neg_neg_mulq = apply_term(neg, neg_mulq; context=ctx)

    f_q = substitute_bound(target.body, p_p)
    f_imp = substitute_bound(f_q.body, q_p)

    # Premises: 1: mul.pair_exists, 2: lneg_thm, 3: rneg_thm, 4: add_double_inv, 5: neg_resp, 6: S.sym, 7: S.trans
    # Bound: 8:p, 9:q, 10:ant, 11:r, 12:pair_r
    b = _CertBuilder()
    h_exM = _hyp!(b, 1); h_lneg = _hyp!(b, 2); h_rneg = _hyp!(b, 3); h_dinv = _hyp!(b, 4)
    h_negr = _hyp!(b, 5); h_sym = _hyp!(b, 6); h_trans = _hyp!(b, 7)

    h_ant = _hyp!(b, 10); m1p_negm1q = _and_l!(b, h_ant); m2p_negm2q = _and_r!(b, h_ant)
    ex_r = _forall_elim!(b, _forall_elim!(b, h_exM, m1q), neg_m2q)
    hr = _hyp!(b, 12); m1r_m1q = _and_l!(b, hr); m2r_negm2q = _and_r!(b, hr)

    # lneg(p, r): m1(p) = -m1(q) = -m1(r), m2(p) = -m2(q) = m2(r) => mul(p) = -mul(r)
    m1q_m1r = _eq_sym!(b, h_sym, m1r, m1q, m1r_m1q)
    negm1q_negm1r = _map_resp!(b, h_negr, m1q, m1r, m1q_m1r)
    m1p_negm1r = _eq_trans!(b, h_trans, m1p, neg_m1q, apply_term(neg, m1r; context=ctx), m1p_negm1q, negm1q_negm1r)
    m2p_m2r = _eq_chain!(b, h_trans, h_sym, [(m2p, neg_m2q, m2p_negm2q), (neg_m2q, m2r, :sym, m2r_negm2q)])
    mulp_negmulr = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lneg, p_p), r_w), _and_intro!(b, m1p_negm1r, m2p_m2r))

    # rneg(r, q): m1(r) = m1(q), m2(r) = -m2(q) => mul(r) = -mul(q)
    mulr_negmulq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_rneg, r_w), q_p), _and_intro!(b, m1r_m1q, m2r_negm2q))
    negmulr_negnegmulq = _map_resp!(b, h_negr, mulr, neg_mulq, mulr_negmulq)
    dinv_mulq = _forall_elim!(b, h_dinv, mulq)

    mulp_mulq = _eq_chain!(b, h_trans, h_sym, [
        (mulp, neg_mulr, mulp_negmulr),
        (neg_mulr, neg_neg_mulq, negmulr_negnegmulq),
        (neg_neg_mulq, mulq, dinv_mulq)
    ])

    el_r = _exists_elim!(b, ex_r, r_w, mulp_mulq)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_r)
    fq_n = _forall_intro!(b, f_q, q_p, imp_n)
    fp_n = _forall_intro!(b, target, p_p, fq_n)

    cert = _finish(b, fp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        TheoremPremise(declaration_ref(lneg_thm)),
        TheoremPremise(declaration_ref(rneg_thm)),
        TheoremPremise(declaration_ref(add_double_inv)),
        AdmissionAssumptionPremise(add_G.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(R).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# RT7: Zero Ring Collapse (0 = 1 ⇒ ∀a∈R, a = 0)
# ---------------------------------------------------------------------------

function zero_ring_collapse_formula(UR::UnitalRing)
    S = algebra_carrier(UR).symbol
    z = zero_sym(UR); o = one_sym(UR)
    return implies_formula(
        forall_in(S, x -> element_equality_formula(S, apply_term(z, x), apply_term(o, x))),
        forall_in(S, a -> element_equality_formula(S, a, apply_term(z, a)))
    )
end

"""
    prove_zero_ring_collapse(theory, UR::UnitalRing, rzero_thm::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that in any `UnitalRing`, if `0 = 1` then every element `a = 0`.
"""
function prove_zero_ring_collapse(theory::TheorySnapshot, UR::UnitalRing, rzero_thm::Theorem;
        key::String = "$(operation_key(multiplicative_operation(UR))).zero_ring_collapse",
        name::String = "Zero ring collapse (0 = 1 ⇒ ∀a, a = 0)")
    _verify_unital_ring_in_theory(theory, UR, "prove_zero_ring_collapse")
    mul_op = multiplicative_operation(UR)
    z = zero_sym(UR); o = one_sym(UR)
    _verify_evidence(theory, rzero_thm, right_zero_absorption_formula(mul_op, z), "RT1 right zero absorption")

    S = algebra_carrier(UR).symbol
    Pmul = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    target = zero_ring_collapse_formula(UR)

    a_p = ParameterTerm("zrc_a", ObjectKind)
    p_w = ParameterTerm("zrc_p", ObjectKind) # (a, 1(a))

    ctx = FormationContext(membership_formula(a_p, S), membership_formula(p_w, Pmul))
    m1p = apply_term(m1, p_w; context=ctx); m2p = apply_term(m2, p_w; context=ctx); mulp = apply_term(mul, p_w; context=ctx)
    oa = apply_term(o, a_p; context=ctx); za = apply_term(z, a_p; context=ctx)

    # Premises: 1: mul.pair_exists, 2: mul.right_id, 3: mul.one_const, 4: add.zero_const, 5: rzero_thm, 6: S.sym, 7: S.trans
    # Bound: 8: 0=1 hyp, 9: a∈S, 10: p∈Pmul, 11: p1(p)=a ∧ p2(p)=1(a)
    b = _CertBuilder()
    h_exM = _hyp!(b, 1); h_rid = _hyp!(b, 2); h_oconst = _hyp!(b, 3); h_zconst = _hyp!(b, 4)
    h_rz = _hyp!(b, 5); h_sym = _hyp!(b, 6); h_trans = _hyp!(b, 7)

    h_01 = _hyp!(b, 8)
    ex_p = _forall_elim!(b, _forall_elim!(b, h_exM, a_p), oa)
    hp = _hyp!(b, 11); m1p_a = _and_l!(b, hp); m2p_oa = _and_r!(b, hp)

    # mul(p) = m1(p) = a via mul.right_id
    oa_om1p = _forall_elim!(b, _forall_elim!(b, h_oconst, a_p), m1p)
    m2p_om1p = _eq_trans!(b, h_trans, m2p, oa, apply_term(o, m1p; context=ctx), m2p_oa, oa_om1p)
    mulp_m1p = _imp_elim!(b, _forall_elim!(b, h_rid, p_w), m2p_om1p)

    # m2(p) = 1(a) = 0(a) = 0(m1(p)) => mul(p) = 0(m1(p)) = 0(a) via rzero_thm
    za_oa = _forall_elim!(b, h_01, a_p)
    za_zm1p = _forall_elim!(b, _forall_elim!(b, h_zconst, a_p), m1p)
    m2p_zm1p = _eq_chain!(b, h_trans, h_sym, [(m2p, oa, m2p_oa), (oa, za, :sym, za_oa), (za, apply_term(z, m1p; context=ctx), za_zm1p)])
    mulp_zm1p = _imp_elim!(b, _forall_elim!(b, h_rz, p_w), m2p_zm1p)

    a_za = _eq_chain!(b, h_trans, h_sym, [
        (a_p, m1p, :sym, m1p_a),
        (m1p, mulp, :sym, mulp_m1p),
        (mulp, apply_term(z, m1p; context=ctx), mulp_zm1p),
        (apply_term(z, m1p; context=ctx), za, :sym, za_zm1p)
    ])

    el_p = _exists_elim!(b, ex_p, p_w, a_za)
    fa_n = _forall_intro!(b, target.consequent, a_p, el_p)
    imp_n = _imp_intro!(b, target.antecedent, fa_n)

    cert = _finish(b, imp_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        _premise_for(UR.multiplicative_monoid.right_identity),
        _premise_for(UR.multiplicative_monoid.identity_constant),
        _premise_for(UR.ring.additive.group.monoid.identity_constant),
        TheoremPremise(declaration_ref(rzero_thm)),
        AdmissionAssumptionPremise(algebra_carrier(UR).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(UR).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
