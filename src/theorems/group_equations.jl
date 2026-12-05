# Stage P2A-G (6.1): Left and Right Linear Equation Existence & Uniqueness in a Group.
#
# In any Group G:
#   - Left equation:  ∀a,b∈G, ∃x∈G, a·x =_G b  (witness x = a⁻¹·b)
#     and uniqueness: a·x1 =_G b ∧ a·x2 =_G b ⇒ x1 =_G x2
#   - Right equation: ∀a,b∈G, ∃y∈G, y·a =_G b  (witness y = b·a⁻¹)
#     and uniqueness: y1·a =_G b ∧ y2·a =_G b ⇒ y1 =_G y2
#
# Note: Proving existence and contextual uniqueness does NOT automatically construct a
# global division MapDeclaration (that requires functional-relation map formation in SetTheory).

function left_equation_existence_formula(G::Group)
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    return forall_in(S, a ->
        forall_in(S, b ->
            exists_in(S, x ->
                forall_in(P, p ->
                    implies_formula(
                        and_formula(
                            element_equality_formula(S, apply_term(p1, p), a),
                            element_equality_formula(S, apply_term(p2, p), x)
                        ),
                        element_equality_formula(S, apply_term(mu, p), b)
                    )
                )
            )
        )
    )
end

function left_equation_uniqueness_formula(G::Group)
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    return forall_in(S, a ->
        forall_in(S, b ->
            forall_in(S, x1 ->
                forall_in(S, x2 ->
                    forall_in(P, p ->
                        forall_in(P, q ->
                            implies_formula(
                                and_formula(
                                    and_formula(
                                        and_formula(
                                            element_equality_formula(S, apply_term(p1, p), a),
                                            element_equality_formula(S, apply_term(p2, p), x1)
                                        ),
                                        element_equality_formula(S, apply_term(mu, p), b)
                                    ),
                                    and_formula(
                                        and_formula(
                                            element_equality_formula(S, apply_term(p1, q), a),
                                            element_equality_formula(S, apply_term(p2, q), x2)
                                        ),
                                        element_equality_formula(S, apply_term(mu, q), b)
                                    )
                                ),
                                element_equality_formula(S, x1, x2)
                            )
                        )
                    )
                )
            )
        )
    )
end

function right_equation_existence_formula(G::Group)
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    return forall_in(S, a ->
        forall_in(S, b ->
            exists_in(S, y ->
                forall_in(P, p ->
                    implies_formula(
                        and_formula(
                            element_equality_formula(S, apply_term(p1, p), y),
                            element_equality_formula(S, apply_term(p2, p), a)
                        ),
                        element_equality_formula(S, apply_term(mu, p), b)
                    )
                )
            )
        )
    )
end

function right_equation_uniqueness_formula(G::Group)
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    return forall_in(S, a ->
        forall_in(S, b ->
            forall_in(S, y1 ->
                forall_in(S, y2 ->
                    forall_in(P, p ->
                        forall_in(P, q ->
                            implies_formula(
                                and_formula(
                                    and_formula(
                                        and_formula(
                                            element_equality_formula(S, apply_term(p1, p), y1),
                                            element_equality_formula(S, apply_term(p2, p), a)
                                        ),
                                        element_equality_formula(S, apply_term(mu, p), b)
                                    ),
                                    and_formula(
                                        and_formula(
                                            element_equality_formula(S, apply_term(p1, q), y2),
                                            element_equality_formula(S, apply_term(p2, q), a)
                                        ),
                                        element_equality_formula(S, apply_term(mu, q), b)
                                    )
                                ),
                                element_equality_formula(S, y1, y2)
                            )
                        )
                    )
                )
            )
        )
    )
end

"""
    prove_left_equation_existence(theory, G::Group; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of `∀a,b∈G, ∃x∈G, a·x =_G b` using witness `x = a⁻¹·b`.
"""
function prove_left_equation_existence(theory::TheorySnapshot, G::Group;
        key::String = "$(operation_key(operation(G))).left_equation_existence",
        name::String = "Group left equation existence (a·x = b)")
    _verify_group_in_theory(theory, G, "prove_left_equation_existence")
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    eG = G.monoid.identity_sym; invG = G.inverse_sym
    target = left_equation_existence_formula(G)

    a_p = ParameterTerm("leq_a", ObjectKind)
    b_p = ParameterTerm("leq_b", ObjectKind)
    q_w = ParameterTerm("leq_q", ObjectKind)   # (inv(a), b), so x = mu(q)
    p_p = ParameterTerm("leq_p", ObjectKind)   # (a, x)
    u_w = ParameterTerm("leq_u", ObjectKind)   # (a, inv(a))
    r_w = ParameterTerm("leq_r", ObjectKind)   # (mu(u), b)

    ctx = FormationContext(
        membership_formula(a_p, S), membership_formula(b_p, S),
        membership_formula(q_w, P), membership_formula(p_p, P),
        membership_formula(u_w, P), membership_formula(r_w, P)
    )

    inva = apply_term(invG, a_p; context=ctx)
    p1q = apply_term(p1, q_w; context=ctx); p2q = apply_term(p2, q_w; context=ctx); muq = apply_term(mu, q_w; context=ctx)
    p1p = apply_term(p1, p_p; context=ctx); p2p = apply_term(p2, p_p; context=ctx); mup = apply_term(mu, p_p; context=ctx)
    p1u = apply_term(p1, u_w; context=ctx); p2u = apply_term(p2, u_w; context=ctx); muu = apply_term(mu, u_w; context=ctx)
    p1r = apply_term(p1, r_w; context=ctx); p2r = apply_term(p2, r_w; context=ctx); mur = apply_term(mu, r_w; context=ctx)

    f_b = substitute_bound(target.body, a_p)
    f_ex = substitute_bound(f_b.body, b_p)
    f_p = substitute_bound(f_ex.body, muq)
    f_imp = substitute_bound(f_p.body, p_p)

    # Premises:
    # 1: pair_exists, 2: assoc, 3: left_id, 4: right_inv, 5: e_const, 6: inv_resp, 7: sym, 8: trans
    # Bound/witnesses:
    # 9: a∈S, 10: b∈S, 11: q∈P, 12: p1(q)=inv(a) ∧ p2(q)=b,
    # 13: p∈P, 14: p1(p)=a ∧ p2(p)=mu(q),
    # 15: u∈P, 16: p1(u)=a ∧ p2(u)=inv(a),
    # 17: r∈P, 18: p1(r)=mu(u) ∧ p2(r)=b
    b = _CertBuilder()
    h_ex    = _hyp!(b, 1); h_assoc = _hyp!(b, 2); h_lid   = _hyp!(b, 3); h_rinv = _hyp!(b, 4)
    h_econst = _hyp!(b, 5); h_invr = _hyp!(b, 6); h_sym   = _hyp!(b, 7); h_trans = _hyp!(b, 8)

    ex_q = _forall_elim!(b, _forall_elim!(b, h_ex, inva), b_p)
    hq = _hyp!(b, 12); p1q_inva = _and_l!(b, hq); p2q_b = _and_r!(b, hq)
    hp = _hyp!(b, 14); p1p_a = _and_l!(b, hp); p2p_muq = _and_r!(b, hp)

    ex_u = _forall_elim!(b, _forall_elim!(b, h_ex, a_p), inva)
    hu = _hyp!(b, 16); p1u_a = _and_l!(b, hu); p2u_inva = _and_r!(b, hu)

    ex_r = _forall_elim!(b, _forall_elim!(b, h_ex, muu), b_p)
    hr = _hyp!(b, 18); p1r_muu = _and_l!(b, hr); p2r_b = _and_r!(b, hr)

    # Assoc(u, q, r, p): p2(u)=p1(q), p1(r)=mu(u), p2(r)=p2(q), p1(p)=p1(u), p2(p)=mu(q) => mu(r)=mu(p)
    p2u_p1q = _eq_chain!(b, h_trans, h_sym, [(p2u, inva, p2u_inva), (inva, p1q, :sym, p1q_inva)])
    p2r_p2q = _eq_chain!(b, h_trans, h_sym, [(p2r, b_p, p2r_b), (b_p, p2q, :sym, p2q_b)])
    p1p_p1u = _eq_chain!(b, h_trans, h_sym, [(p1p, a_p, p1p_a), (a_p, p1u, :sym, p1u_a)])
    assoc_ant = _and_intro!(b,
        _and_intro!(b, p2u_p1q, p1r_muu),
        _and_intro!(b, p2r_p2q, _and_intro!(b, p1p_p1u, p2p_muq))
    )
    mur_mup = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, u_w), q_w), r_w), p_p), assoc_ant)

    # mu(u) = e(p1(u)) by right_inv
    a_p1u = _eq_sym!(b, h_sym, p1u, a_p, p1u_a)
    inva_invp1u = _map_resp!(b, h_invr, a_p, p1u, a_p1u)
    p2u_invp1u = _eq_trans!(b, h_trans, p2u, inva, apply_term(invG, p1u; context=ctx), p2u_inva, inva_invp1u)
    muu_ep1u = _imp_elim!(b, _forall_elim!(b, h_rinv, u_w), p2u_invp1u)

    # p1(r) = mu(u) = e(p1(u)) = e(p2(r)) => mu(r) = p2(r) = b
    ep1u_ep2r = _forall_elim!(b, _forall_elim!(b, h_econst, p1u), p2r)
    p1r_ep2r = _eq_chain!(b, h_trans, h_sym, [
        (p1r, muu, p1r_muu),
        (muu, apply_term(eG, p1u; context=ctx), muu_ep1u),
        (apply_term(eG, p1u; context=ctx), apply_term(eG, p2r; context=ctx), ep1u_ep2r)
    ])
    mur_p2r = _imp_elim!(b, _forall_elim!(b, h_lid, r_w), p1r_ep2r)

    mup_b = _eq_chain!(b, h_trans, h_sym, [
        (mup, mur, :sym, mur_mup),
        (mur, p2r, mur_p2r),
        (p2r, b_p, p2r_b)
    ])

    el_r = _exists_elim!(b, ex_r, r_w, mup_b)
    el_u = _exists_elim!(b, ex_u, u_w, el_r)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_u)
    fp_n  = _forall_intro!(b, f_p, p_p, imp_n)
    ex_x  = _exists_intro!(b, f_ex, muq, fp_n)
    el_q  = _exists_elim!(b, ex_q, q_w, ex_x)
    fb_n  = _forall_intro!(b, f_b, b_p, el_q)
    fa_n  = _forall_intro!(b, target, a_p, fb_n)

    cert = _finish(b, fa_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        _premise_for(G.monoid.semigroup.associativity),
        _premise_for(G.monoid.left_identity),
        _premise_for(G.right_inverse),
        _premise_for(G.monoid.identity_constant),
        AdmissionAssumptionPremise(G.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    prove_left_equation_uniqueness(theory, G::Group, lcancel_thm::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that `a·x1 =_G b ∧ a·x2 =_G b ⇒ x1 =_G x2`, reusing `prove_left_cancellation`.
"""
function prove_left_equation_uniqueness(theory::TheorySnapshot, G::Group, lcancel_thm::Theorem;
        key::String = "$(operation_key(operation(G))).left_equation_uniqueness",
        name::String = "Group left equation uniqueness (a·x1 = b ∧ a·x2 = b ⇒ x1 = x2)")
    _verify_group_in_theory(theory, G, "prove_left_equation_uniqueness")
    _verify_evidence(theory, lcancel_thm, left_cancellation_formula(G), "left cancellation theorem")
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    target = left_equation_uniqueness_formula(G)

    a_p = ParameterTerm("lequ_a", ObjectKind); b_p = ParameterTerm("lequ_b", ObjectKind)
    x1_p = ParameterTerm("lequ_x1", ObjectKind); x2_p = ParameterTerm("lequ_x2", ObjectKind)
    p_p = ParameterTerm("lequ_p", ObjectKind); q_p = ParameterTerm("lequ_q", ObjectKind)

    ctx = FormationContext(
        membership_formula(a_p, S), membership_formula(b_p, S),
        membership_formula(x1_p, S), membership_formula(x2_p, S),
        membership_formula(p_p, P), membership_formula(q_p, P)
    )
    p1p = apply_term(p1, p_p; context=ctx); p2p = apply_term(p2, p_p; context=ctx); mup = apply_term(mu, p_p; context=ctx)
    p1q = apply_term(p1, q_p; context=ctx); p2q = apply_term(p2, q_p; context=ctx); muq = apply_term(mu, q_p; context=ctx)

    f_b = substitute_bound(target.body, a_p)
    f_x1 = substitute_bound(f_b.body, b_p)
    f_x2 = substitute_bound(f_x1.body, x1_p)
    f_p = substitute_bound(f_x2.body, x2_p)
    f_q = substitute_bound(f_p.body, p_p)
    f_imp = substitute_bound(f_q.body, q_p)

    # Premises: 1: lcancel_thm, 2: sym, 3: trans
    # Bound: 4:a, 5:b, 6:x1, 7:x2, 8:p, 9:q, 10:ant
    b = _CertBuilder()
    h_lc = _hyp!(b, 1); h_sym = _hyp!(b, 2); h_trans = _hyp!(b, 3)
    h_ant = _hyp!(b, 10)
    left_blk = _and_l!(b, h_ant); right_blk = _and_r!(b, h_ant)
    p_pair = _and_l!(b, left_blk); mup_b = _and_r!(b, left_blk)
    p1p_a = _and_l!(b, p_pair); p2p_x1 = _and_r!(b, p_pair)
    q_pair = _and_l!(b, right_blk); muq_b = _and_r!(b, right_blk)
    p1q_a = _and_l!(b, q_pair); p2q_x2 = _and_r!(b, q_pair)

    p1p_p1q = _eq_chain!(b, h_trans, h_sym, [(p1p, a_p, p1p_a), (a_p, p1q, :sym, p1q_a)])
    mup_muq = _eq_chain!(b, h_trans, h_sym, [(mup, b_p, mup_b), (b_p, muq, :sym, muq_b)])
    p2p_p2q = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_lc, p_p), q_p), _and_intro!(b, p1p_p1q, mup_muq))
    x1_x2 = _eq_chain!(b, h_trans, h_sym, [(x1_p, p2p, :sym, p2p_x1), (p2p, p2q, p2p_p2q), (p2q, x2_p, p2q_x2)])

    imp_n = _imp_intro!(b, f_imp.antecedent, x1_x2)
    fq_n = _forall_intro!(b, f_q, q_p, imp_n)
    fp_n = _forall_intro!(b, f_p, p_p, fq_n)
    fx2_n = _forall_intro!(b, f_x2, x2_p, fp_n)
    fx1_n = _forall_intro!(b, f_x1, x1_p, fx2_n)
    fb_n = _forall_intro!(b, f_b, b_p, fx1_n)
    fa_n = _forall_intro!(b, target, a_p, fb_n)

    cert = _finish(b, fa_n)
    prems = (
        TheoremPremise(declaration_ref(lcancel_thm)),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    prove_right_equation_existence(theory, G::Group; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of `∀a,b∈G, ∃y∈G, y·a =_G b` using witness `y = b·a⁻¹`.
"""
function prove_right_equation_existence(theory::TheorySnapshot, G::Group;
        key::String = "$(operation_key(operation(G))).right_equation_existence",
        name::String = "Group right equation existence (y·a = b)")
    _verify_group_in_theory(theory, G, "prove_right_equation_existence")
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    eG = G.monoid.identity_sym; invG = G.inverse_sym
    target = right_equation_existence_formula(G)

    a_p = ParameterTerm("req_a", ObjectKind)
    b_p = ParameterTerm("req_b", ObjectKind)
    q_w = ParameterTerm("req_q", ObjectKind)   # (b, inv(a)), so y = mu(q)
    p_p = ParameterTerm("req_p", ObjectKind)   # (y, a)
    u_w = ParameterTerm("req_u", ObjectKind)   # (inv(a), a)
    s_w = ParameterTerm("req_s", ObjectKind)   # (b, mu(u))

    ctx = FormationContext(
        membership_formula(a_p, S), membership_formula(b_p, S),
        membership_formula(q_w, P), membership_formula(p_p, P),
        membership_formula(u_w, P), membership_formula(s_w, P)
    )

    inva = apply_term(invG, a_p; context=ctx)
    p1q = apply_term(p1, q_w; context=ctx); p2q = apply_term(p2, q_w; context=ctx); muq = apply_term(mu, q_w; context=ctx)
    p1p = apply_term(p1, p_p; context=ctx); p2p = apply_term(p2, p_p; context=ctx); mup = apply_term(mu, p_p; context=ctx)
    p1u = apply_term(p1, u_w; context=ctx); p2u = apply_term(p2, u_w; context=ctx); muu = apply_term(mu, u_w; context=ctx)
    p1s = apply_term(p1, s_w; context=ctx); p2s = apply_term(p2, s_w; context=ctx); mus = apply_term(mu, s_w; context=ctx)

    f_b = substitute_bound(target.body, a_p)
    f_ex = substitute_bound(f_b.body, b_p)
    f_p = substitute_bound(f_ex.body, muq)
    f_imp = substitute_bound(f_p.body, p_p)

    # Premises:
    # 1: pair_exists, 2: assoc, 3: right_id, 4: left_inv, 5: e_const, 6: inv_resp, 7: sym, 8: trans
    b = _CertBuilder()
    h_ex    = _hyp!(b, 1); h_assoc = _hyp!(b, 2); h_rid   = _hyp!(b, 3); h_linv = _hyp!(b, 4)
    h_econst = _hyp!(b, 5); h_invr = _hyp!(b, 6); h_sym   = _hyp!(b, 7); h_trans = _hyp!(b, 8)

    ex_q = _forall_elim!(b, _forall_elim!(b, h_ex, b_p), inva)
    hq = _hyp!(b, 12); p1q_b = _and_l!(b, hq); p2q_inva = _and_r!(b, hq)
    hp = _hyp!(b, 14); p1p_muq = _and_l!(b, hp); p2p_a = _and_r!(b, hp)

    ex_u = _forall_elim!(b, _forall_elim!(b, h_ex, inva), a_p)
    hu = _hyp!(b, 16); p1u_inva = _and_l!(b, hu); p2u_a = _and_r!(b, hu)

    ex_s = _forall_elim!(b, _forall_elim!(b, h_ex, b_p), muu)
    hs = _hyp!(b, 18); p1s_b = _and_l!(b, hs); p2s_muu = _and_r!(b, hs)

    # Assoc(q, u, p, s): p2(q)=p1(u), p1(p)=mu(q), p2(p)=p2(u), p1(s)=p1(q), p2(s)=mu(u) => mu(p)=mu(s)
    p2q_p1u = _eq_chain!(b, h_trans, h_sym, [(p2q, inva, p2q_inva), (inva, p1u, :sym, p1u_inva)])
    p2p_p2u = _eq_chain!(b, h_trans, h_sym, [(p2p, a_p, p2p_a), (a_p, p2u, :sym, p2u_a)])
    p1s_p1q = _eq_chain!(b, h_trans, h_sym, [(p1s, b_p, p1s_b), (b_p, p1q, :sym, p1q_b)])
    assoc_ant = _and_intro!(b,
        _and_intro!(b, p2q_p1u, p1p_muq),
        _and_intro!(b, p2p_p2u, _and_intro!(b, p1s_p1q, p2s_muu))
    )
    mup_mus = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, q_w), u_w), p_p), s_w), assoc_ant)

    # mu(u) = e(p2(u)) by left_inv
    a_p2u = _eq_sym!(b, h_sym, p2u, a_p, p2u_a)
    inva_invp2u = _map_resp!(b, h_invr, a_p, p2u, a_p2u)
    p1u_invp2u = _eq_trans!(b, h_trans, p1u, inva, apply_term(invG, p2u; context=ctx), p1u_inva, inva_invp2u)
    muu_ep2u = _imp_elim!(b, _forall_elim!(b, h_linv, u_w), p1u_invp2u)

    # p2(s) = mu(u) = e(p2(u)) = e(p1(s)) => mu(s) = p1(s) = b
    ep2u_ep1s = _forall_elim!(b, _forall_elim!(b, h_econst, p2u), p1s)
    p2s_ep1s = _eq_chain!(b, h_trans, h_sym, [
        (p2s, muu, p2s_muu),
        (muu, apply_term(eG, p2u; context=ctx), muu_ep2u),
        (apply_term(eG, p2u; context=ctx), apply_term(eG, p1s; context=ctx), ep2u_ep1s)
    ])
    mus_p1s = _imp_elim!(b, _forall_elim!(b, h_rid, s_w), p2s_ep1s)

    mup_b = _eq_chain!(b, h_trans, h_sym, [
        (mup, mus, mup_mus),
        (mus, p1s, mus_p1s),
        (p1s, b_p, p1s_b)
    ])

    el_s = _exists_elim!(b, ex_s, s_w, mup_b)
    el_u = _exists_elim!(b, ex_u, u_w, el_s)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_u)
    fp_n  = _forall_intro!(b, f_p, p_p, imp_n)
    ex_y  = _exists_intro!(b, f_ex, muq, fp_n)
    el_q  = _exists_elim!(b, ex_q, q_w, ex_y)
    fb_n  = _forall_intro!(b, f_b, b_p, el_q)
    fa_n  = _forall_intro!(b, target, a_p, fb_n)

    cert = _finish(b, fa_n)
    prems = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        _premise_for(G.monoid.semigroup.associativity),
        _premise_for(G.monoid.right_identity),
        _premise_for(G.left_inverse),
        _premise_for(G.monoid.identity_constant),
        AdmissionAssumptionPremise(G.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    prove_right_equation_uniqueness(theory, G::Group, rcancel_thm::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that `y1·a =_G b ∧ y2·a =_G b ⇒ y1 =_G y2`, reusing `prove_right_cancellation`.
"""
function prove_right_equation_uniqueness(theory::TheorySnapshot, G::Group, rcancel_thm::Theorem;
        key::String = "$(operation_key(operation(G))).right_equation_uniqueness",
        name::String = "Group right equation uniqueness (y1·a = b ∧ y2·a = b ⇒ y1 = y2)")
    _verify_group_in_theory(theory, G, "prove_right_equation_uniqueness")
    _verify_evidence(theory, rcancel_thm, right_cancellation_formula(G), "right cancellation theorem")
    op = operation(G)
    S = algebra_carrier(G).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    target = right_equation_uniqueness_formula(G)

    a_p = ParameterTerm("requ_a", ObjectKind); b_p = ParameterTerm("requ_b", ObjectKind)
    y1_p = ParameterTerm("requ_y1", ObjectKind); y2_p = ParameterTerm("requ_y2", ObjectKind)
    p_p = ParameterTerm("requ_p", ObjectKind); q_p = ParameterTerm("requ_q", ObjectKind)

    ctx = FormationContext(
        membership_formula(a_p, S), membership_formula(b_p, S),
        membership_formula(y1_p, S), membership_formula(y2_p, S),
        membership_formula(p_p, P), membership_formula(q_p, P)
    )
    p1p = apply_term(p1, p_p; context=ctx); p2p = apply_term(p2, p_p; context=ctx); mup = apply_term(mu, p_p; context=ctx)
    p1q = apply_term(p1, q_p; context=ctx); p2q = apply_term(p2, q_p; context=ctx); muq = apply_term(mu, q_p; context=ctx)

    f_b = substitute_bound(target.body, a_p)
    f_y1 = substitute_bound(f_b.body, b_p)
    f_y2 = substitute_bound(f_y1.body, y1_p)
    f_p = substitute_bound(f_y2.body, y2_p)
    f_q = substitute_bound(f_p.body, p_p)
    f_imp = substitute_bound(f_q.body, q_p)

    b = _CertBuilder()
    h_rc = _hyp!(b, 1); h_sym = _hyp!(b, 2); h_trans = _hyp!(b, 3)
    h_ant = _hyp!(b, 10)
    left_blk = _and_l!(b, h_ant); right_blk = _and_r!(b, h_ant)
    p_pair = _and_l!(b, left_blk); mup_b = _and_r!(b, left_blk)
    p1p_y1 = _and_l!(b, p_pair); p2p_a = _and_r!(b, p_pair)
    q_pair = _and_l!(b, right_blk); muq_b = _and_r!(b, right_blk)
    p1q_y2 = _and_l!(b, q_pair); p2q_a = _and_r!(b, q_pair)

    p2p_p2q = _eq_chain!(b, h_trans, h_sym, [(p2p, a_p, p2p_a), (a_p, p2q, :sym, p2q_a)])
    mup_muq = _eq_chain!(b, h_trans, h_sym, [(mup, b_p, mup_b), (b_p, muq, :sym, muq_b)])
    p1p_p1q = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_rc, p_p), q_p), _and_intro!(b, p2p_p2q, mup_muq))
    y1_y2 = _eq_chain!(b, h_trans, h_sym, [(y1_p, p1p, :sym, p1p_y1), (p1p, p1q, p1p_p1q), (p1q, y2_p, p1q_y2)])

    imp_n = _imp_intro!(b, f_imp.antecedent, y1_y2)
    fq_n = _forall_intro!(b, f_q, q_p, imp_n)
    fp_n = _forall_intro!(b, f_p, p_p, fq_n)
    fy2_n = _forall_intro!(b, f_y2, y2_p, fp_n)
    fy1_n = _forall_intro!(b, f_y1, y1_p, fy2_n)
    fb_n = _forall_intro!(b, f_b, b_p, fy1_n)
    fa_n = _forall_intro!(b, target, a_p, fb_n)

    cert = _finish(b, fa_n)
    prems = (
        TheoremPremise(declaration_ref(rcancel_thm)),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
