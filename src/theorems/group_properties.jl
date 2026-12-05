# Stages ALG-G1.2, ALG-G1.3, ALG-G1.4, ALG-G1.5 & ALG-G3:
# Fundamental Group Theorems (all KernelChecked, reusing existing theorems via TheoremPremise):
#   - `prove_double_inverse`:          ∀a∈S, inv(inv(a)) =_S a
#   - `prove_identity_inverse`:        ∀a∈S, inv(e(a)) =_S e(a)
#   - `prove_product_inverse`:         ∀p,q∈P, (p1(q) =_S inv(p2(p)) ∧ p2(q) =_S inv(p1(p))) ⇒ inv(μ(p)) =_S μ(q)
#   - `prove_abelian_product_inverse`: ∀p,q∈P, (p1(q) =_S inv(p1(p)) ∧ p2(q) =_S inv(p2(p))) ⇒ inv(μ(p)) =_S μ(q)

# ---------------------------------------------------------------------------
# ALG-G1.2: Double Inverse  (a⁻¹)⁻¹ = a
# ---------------------------------------------------------------------------

function double_inverse_formula(g::Group)
    S = algebra_carrier(g).symbol
    inv = g.inverse_sym
    return forall_in(S, a ->
        element_equality_formula(S, apply_term(inv, apply_term(inv, a)), a)
    )
end

"""
    prove_double_inverse(theory::TheorySnapshot, g::Group, inv_uniq::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

Prove `∀a∈S, inv(inv(a)) =_S a` by applying `inverse_uniqueness` to `inv(a)`:
`inv(inv(a))` is a left inverse of `inv(a)` (by `left_inverse`), and `a` is a right inverse
of `inv(a)` (by `left_inverse` on `(inv(a), a)`).
"""
function prove_double_inverse(theory::TheorySnapshot, g::Group, inv_uniq::Theorem;
        key::String = "$(operation_key(operation(g))).double_inverse",
        name::String = "Double inverse law (a^-1)^-1 = a in Group")
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    e_map = g.monoid.identity_sym
    inv = g.inverse_sym

    target = double_inverse_formula(g)

    a_p = ParameterTerm("dinv_a", ObjectKind)
    p_p = ParameterTerm("dinv_p", ObjectKind)
    q_p = ParameterTerm("dinv_q", ObjectKind)

    ctx_a = FormationContext(membership_formula(a_p, S))
    ctx_ap = FormationContext(membership_formula(a_p, S), membership_formula(p_p, P))
    ctx_aq = FormationContext(membership_formula(a_p, S), membership_formula(q_p, P))

    inv_a = apply_term(inv, a_p; context=ctx_a)
    inv_inv_a = apply_term(inv, inv_a; context=ctx_a)
    e_inva = apply_term(e_map, inv_a; context=ctx_a)

    # Subgoal 1: ∀p∈P, (p1(p) = inv(inv(a)) ∧ p2(p) = inv(a)) ⇒ μ(p) = e(inv(a))
    f_linv_goal = _is_product_eq_formula(op, inv_inv_a, inv_a, e_inva; formation_context=ctx_a)
    ant_p = and_formula(
        element_equality_formula(S, apply_term(p1, p_p; context=ctx_ap), apply_term(inv, apply_term(inv, a_p; context=ctx_ap); context=ctx_ap); formation_context=ctx_ap),
        element_equality_formula(S, apply_term(p2, p_p; context=ctx_ap), apply_term(inv, a_p; context=ctx_ap); formation_context=ctx_ap)
    )
    # Subgoal 2: ∀q∈P, (p1(q) = inv(a) ∧ p2(q) = a) ⇒ μ(q) = e(inv(a))
    f_rinv_goal = _is_product_eq_formula(op, inv_a, a_p, e_inva; formation_context=ctx_a)
    ant_q = and_formula(
        element_equality_formula(S, apply_term(p1, q_p; context=ctx_aq), apply_term(inv, a_p; context=ctx_aq); formation_context=ctx_aq),
        element_equality_formula(S, apply_term(p2, q_p; context=ctx_aq), a_p; formation_context=ctx_aq)
    )

    # Premises:
    # 1: inv_uniq, 2: left_inv, 3: e_const, 4: inv.resp, 5: S.sym, 6: S.trans
    # Binders: 7: a∈S
    # Subgoal 1 binders: 8: p∈P, 9: ant_p
    # Subgoal 2 binders: 8: q∈P, 9: ant_q
    b = _CertBuilder()
    h_uniq   = _hyp!(b, 1)
    h_linv   = _hyp!(b, 2)
    h_econst = _hyp!(b, 3)
    h_inv_r  = _hyp!(b, 4)
    h_sym    = _hyp!(b, 5)
    h_trans  = _hyp!(b, 6)

    # Proof of Subgoal 1
    p1_p = apply_term(p1, p_p; context=ctx_ap)
    p2_p = apply_term(p2, p_p; context=ctx_ap)
    mu_p = apply_term(mu, p_p; context=ctx_ap)
    inva_ap = apply_term(inv, a_p; context=ctx_ap)
    invinva_ap = apply_term(inv, inva_ap; context=ctx_ap)
    inv_p2p = apply_term(inv, p2_p; context=ctx_ap)
    e_p2p = apply_term(e_map, p2_p; context=ctx_ap)
    e_inva_ap = apply_term(e_map, inva_ap; context=ctx_ap)

    hp = _hyp!(b, 9); p1p_invinva = _and_l!(b, hp); p2p_inva = _and_r!(b, hp)
    inva_p2p = _eq_sym!(b, h_sym, p2_p, inva_ap, p2p_inva)
    invinva_invp2p = _map_resp!(b, h_inv_r, inva_ap, p2_p, inva_p2p)
    p1p_invp2p = _eq_trans!(b, h_trans, p1_p, invinva_ap, inv_p2p, p1p_invinva, invinva_invp2p)
    mup_ep2p = _imp_elim!(b, _forall_elim!(b, h_linv, p_p), p1p_invp2p)
    ep2p_einva = _forall_elim!(b, _forall_elim!(b, h_econst, p2_p), inva_ap)
    mup_einva = _eq_trans!(b, h_trans, mu_p, e_p2p, e_inva_ap, mup_ep2p, ep2p_einva)
    sg1 = _forall_intro!(b, f_linv_goal, p_p, _imp_intro!(b, ant_p, mup_einva))

    # Proof of Subgoal 2
    p1_q = apply_term(p1, q_p; context=ctx_aq)
    p2_q = apply_term(p2, q_p; context=ctx_aq)
    mu_q = apply_term(mu, q_p; context=ctx_aq)
    inva_aq = apply_term(inv, a_p; context=ctx_aq)
    inv_p2q = apply_term(inv, p2_q; context=ctx_aq)
    e_p2q = apply_term(e_map, p2_q; context=ctx_aq)
    e_inva_aq = apply_term(e_map, inva_aq; context=ctx_aq)

    hq = _hyp!(b, 9); p1q_inva = _and_l!(b, hq); p2q_a = _and_r!(b, hq)
    a_p2q = _eq_sym!(b, h_sym, p2_q, a_p, p2q_a)
    inva_invp2q = _map_resp!(b, h_inv_r, a_p, p2_q, a_p2q)
    p1q_invp2q = _eq_trans!(b, h_trans, p1_q, inva_aq, inv_p2q, p1q_inva, inva_invp2q)
    muq_ep2q = _imp_elim!(b, _forall_elim!(b, h_linv, q_p), p1q_invp2q)
    ep2q_einva = _forall_elim!(b, _forall_elim!(b, h_econst, p2_q), inva_aq)
    muq_einva = _eq_trans!(b, h_trans, mu_q, e_p2q, e_inva_aq, muq_ep2q, ep2q_einva)
    sg2 = _forall_intro!(b, f_rinv_goal, q_p, _imp_intro!(b, ant_q, muq_einva))

    # Apply inverse_uniqueness(inv(a), inv(inv(a)), a)
    u1 = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_uniq, inv_a), inv_inv_a), a_p)
    u2 = _imp_elim!(b, u1, sg1)
    res = _imp_elim!(b, u2, sg2)
    root = _forall_intro!(b, target, a_p, res)

    cert = _finish(b, root)
    prems = (
        TheoremPremise(declaration_ref(inv_uniq)),
        _premise_for(g.left_inverse),
        _premise_for(g.monoid.identity_constant),
        AdmissionAssumptionPremise(g.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# ALG-G1.3: Identity Inverse  e⁻¹ = e
# ---------------------------------------------------------------------------

function identity_inverse_formula(g::Group)
    S = algebra_carrier(g).symbol
    e_map = g.monoid.identity_sym
    inv = g.inverse_sym
    return forall_in(S, a ->
        element_equality_formula(S, apply_term(inv, apply_term(e_map, a)), apply_term(e_map, a))
    )
end

"""
    prove_identity_inverse(theory::TheorySnapshot, g::Group, inv_uniq::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

Prove `∀a∈S, inv(e(a)) =_S e(a)` by applying `inverse_uniqueness` to `e(a)`.
"""
function prove_identity_inverse(theory::TheorySnapshot, g::Group, inv_uniq::Theorem;
        key::String = "$(operation_key(operation(g))).identity_inverse",
        name::String = "Identity inverse law e^-1 = e in Group")
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    e_map = g.monoid.identity_sym
    inv = g.inverse_sym

    target = identity_inverse_formula(g)

    a_p = ParameterTerm("einv_a", ObjectKind)
    p_p = ParameterTerm("einv_p", ObjectKind)
    q_p = ParameterTerm("einv_q", ObjectKind)

    ctx_a = FormationContext(membership_formula(a_p, S))
    ctx_ap = FormationContext(membership_formula(a_p, S), membership_formula(p_p, P))
    ctx_aq = FormationContext(membership_formula(a_p, S), membership_formula(q_p, P))

    ea = apply_term(e_map, a_p; context=ctx_a)
    inv_ea = apply_term(inv, ea; context=ctx_a)
    e_ea = apply_term(e_map, ea; context=ctx_a)

    f_linv_goal = _is_product_eq_formula(op, inv_ea, ea, e_ea; formation_context=ctx_a)
    ant_p = and_formula(
        element_equality_formula(S, apply_term(p1, p_p; context=ctx_ap), apply_term(inv, apply_term(e_map, a_p; context=ctx_ap); context=ctx_ap); formation_context=ctx_ap),
        element_equality_formula(S, apply_term(p2, p_p; context=ctx_ap), apply_term(e_map, a_p; context=ctx_ap); formation_context=ctx_ap)
    )
    f_rinv_goal = _is_product_eq_formula(op, ea, ea, e_ea; formation_context=ctx_a)
    ant_q = and_formula(
        element_equality_formula(S, apply_term(p1, q_p; context=ctx_aq), apply_term(e_map, a_p; context=ctx_aq); formation_context=ctx_aq),
        element_equality_formula(S, apply_term(p2, q_p; context=ctx_aq), apply_term(e_map, a_p; context=ctx_aq); formation_context=ctx_aq)
    )

    # Premises: 1: inv_uniq, 2: left_inv, 3: right_id, 4: e_const, 5: inv.resp, 6: S.sym, 7: S.trans
    # Binder: 8: a∈S; subgoal binders: 9: p/q, 10: ant_p/ant_q
    b = _CertBuilder()
    h_uniq   = _hyp!(b, 1)
    h_linv   = _hyp!(b, 2)
    h_rid    = _hyp!(b, 3)
    h_econst = _hyp!(b, 4)
    h_inv_r  = _hyp!(b, 5)
    h_sym    = _hyp!(b, 6)
    h_trans  = _hyp!(b, 7)

    # Subgoal 1: inv(e(a)) is left inverse of e(a)
    p1_p = apply_term(p1, p_p; context=ctx_ap); p2_p = apply_term(p2, p_p; context=ctx_ap); mu_p = apply_term(mu, p_p; context=ctx_ap)
    ea_ap = apply_term(e_map, a_p; context=ctx_ap); invea_ap = apply_term(inv, ea_ap; context=ctx_ap)
    inv_p2p = apply_term(inv, p2_p; context=ctx_ap); e_p2p = apply_term(e_map, p2_p; context=ctx_ap); e_ea_ap = apply_term(e_map, ea_ap; context=ctx_ap)

    hp = _hyp!(b, 10); p1p_invea = _and_l!(b, hp); p2p_ea = _and_r!(b, hp)
    ea_p2p = _eq_sym!(b, h_sym, p2_p, ea_ap, p2p_ea)
    invea_invp2p = _map_resp!(b, h_inv_r, ea_ap, p2_p, ea_p2p)
    p1p_invp2p = _eq_trans!(b, h_trans, p1_p, invea_ap, inv_p2p, p1p_invea, invea_invp2p)
    mup_ep2p = _imp_elim!(b, _forall_elim!(b, h_linv, p_p), p1p_invp2p)
    ep2p_eea = _forall_elim!(b, _forall_elim!(b, h_econst, p2_p), ea_ap)
    mup_eea = _eq_trans!(b, h_trans, mu_p, e_p2p, e_ea_ap, mup_ep2p, ep2p_eea)
    sg1 = _forall_intro!(b, f_linv_goal, p_p, _imp_intro!(b, ant_p, mup_eea))

    # Subgoal 2: e(a) is right inverse of e(a) (since e(a) · e(a) = e(a) = e(e(a)))
    p1_q = apply_term(p1, q_p; context=ctx_aq); p2_q = apply_term(p2, q_p; context=ctx_aq); mu_q = apply_term(mu, q_p; context=ctx_aq)
    ea_aq = apply_term(e_map, a_p; context=ctx_aq); e_p1q = apply_term(e_map, p1_q; context=ctx_aq); e_ea_aq = apply_term(e_map, ea_aq; context=ctx_aq)

    hq = _hyp!(b, 10); p1q_ea = _and_l!(b, hq); p2q_ea = _and_r!(b, hq)
    ea_ep1q = _forall_elim!(b, _forall_elim!(b, h_econst, a_p), p1_q)
    p2q_ep1q = _eq_trans!(b, h_trans, p2_q, ea_aq, e_p1q, p2q_ea, ea_ep1q)
    muq_p1q = _imp_elim!(b, _forall_elim!(b, h_rid, q_p), p2q_ep1q)
    ea_eea = _forall_elim!(b, _forall_elim!(b, h_econst, a_p), ea_aq)
    muq_eea = _eq_chain!(b, h_trans, h_sym, [
        (mu_q, p1_q, muq_p1q),
        (p1_q, ea_aq, p1q_ea),
        (ea_aq, e_ea_aq, ea_eea),
    ])
    sg2 = _forall_intro!(b, f_rinv_goal, q_p, _imp_intro!(b, ant_q, muq_eea))

    u1 = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_uniq, ea), inv_ea), ea)
    res = _imp_elim!(b, _imp_elim!(b, u1, sg1), sg2)
    root = _forall_intro!(b, target, a_p, res)

    cert = _finish(b, root)
    prems = (
        TheoremPremise(declaration_ref(inv_uniq)),
        _premise_for(g.left_inverse),
        _premise_for(g.monoid.right_identity),
        _premise_for(g.monoid.identity_constant),
        AdmissionAssumptionPremise(g.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# ALG-G1.4: Product Inverse (Shoes-and-Socks)  (a · b)⁻¹ = b⁻¹ · a⁻¹
# ---------------------------------------------------------------------------

function product_inverse_formula(g::Group)
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    inv = g.inverse_sym
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(p1, q), apply_term(inv, apply_term(p2, p))),
                    element_equality_formula(S, apply_term(p2, q), apply_term(inv, apply_term(p1, p)))
                ),
                element_equality_formula(S, apply_term(inv, apply_term(mu, p)), apply_term(mu, q))
            )
        )
    )
end

"""
    prove_product_inverse(theory::TheorySnapshot, g::Group, inv_uniq::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

Prove `(a · b)⁻¹ = b⁻¹ · a⁻¹` in any `Group` (without commutativity) via `inverse_uniqueness`,
associativity, right inverse, left identity, and `_eq_chain!`.
"""
function prove_product_inverse(theory::TheorySnapshot, g::Group, inv_uniq::Theorem;
        key::String = "$(operation_key(operation(g))).product_inverse",
        name::String = "Product inverse law (a*b)^-1 = b^-1 * a^-1 in Group")
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    e_map = g.monoid.identity_sym
    inv = g.inverse_sym

    target = product_inverse_formula(g)

    p_p = ParameterTerm("pinv_p", ObjectKind) # (a, b)
    q_p = ParameterTerm("pinv_q", ObjectKind) # (b⁻¹, a⁻¹)
    x_p = ParameterTerm("pinv_x", ObjectKind) # for left-inv subgoal
    y_p = ParameterTerm("pinv_y", ObjectKind) # for right-inv subgoal: (mu(p), mu(q))
    u_w = ParameterTerm("pinv_u", ObjectKind) # (b, b⁻¹)
    v_w = ParameterTerm("pinv_v", ObjectKind) # (mu(u), a⁻¹) = (e, a⁻¹)
    r_w = ParameterTerm("pinv_r", ObjectKind) # (b, mu(q)) = (b, b⁻¹a⁻¹)
    w_w = ParameterTerm("pinv_w", ObjectKind) # (a, mu(r)) = (a, b(b⁻¹a⁻¹))

    ctx_pq = FormationContext(membership_formula(p_p, P), membership_formula(q_p, P))
    ctx_pqx = FormationContext(membership_formula(p_p, P), membership_formula(q_p, P), membership_formula(x_p, P))
    ctx_pqy = FormationContext(membership_formula(p_p, P), membership_formula(q_p, P), membership_formula(y_p, P))
    ctx_all = FormationContext(
        membership_formula(p_p, P), membership_formula(q_p, P), membership_formula(y_p, P),
        membership_formula(u_w, P), membership_formula(v_w, P), membership_formula(r_w, P), membership_formula(w_w, P)
    )

    inner_q = substitute_bound(target.body, p_p)
    hyp_pq = and_formula(
        element_equality_formula(S, apply_term(p1, q_p; context=ctx_pq), apply_term(inv, apply_term(p2, p_p; context=ctx_pq); context=ctx_pq); formation_context=ctx_pq),
        element_equality_formula(S, apply_term(p2, q_p; context=ctx_pq), apply_term(inv, apply_term(p1, p_p; context=ctx_pq); context=ctx_pq); formation_context=ctx_pq)
    )

    mu_p_pq = apply_term(mu, p_p; context=ctx_pq)
    mu_q_pq = apply_term(mu, q_p; context=ctx_pq)
    inv_mup_pq = apply_term(inv, mu_p_pq; context=ctx_pq)
    e_mup_pq = apply_term(e_map, mu_p_pq; context=ctx_pq)

    f_linv_goal = _is_product_eq_formula(op, inv_mup_pq, mu_p_pq, e_mup_pq; formation_context=ctx_pq)
    ant_x = and_formula(
        element_equality_formula(S, apply_term(p1, x_p; context=ctx_pqx), apply_term(inv, apply_term(mu, p_p; context=ctx_pqx); context=ctx_pqx); formation_context=ctx_pqx),
        element_equality_formula(S, apply_term(p2, x_p; context=ctx_pqx), apply_term(mu, p_p; context=ctx_pqx); formation_context=ctx_pqx)
    )

    f_rinv_goal = _is_product_eq_formula(op, mu_p_pq, mu_q_pq, e_mup_pq; formation_context=ctx_pq)
    ant_y = and_formula(
        element_equality_formula(S, apply_term(p1, y_p; context=ctx_pqy), apply_term(mu, p_p; context=ctx_pqy); formation_context=ctx_pqy),
        element_equality_formula(S, apply_term(p2, y_p; context=ctx_pqy), apply_term(mu, q_p; context=ctx_pqy); formation_context=ctx_pqy)
    )

    # Premises:
    # 1: inv_uniq, 2: pair_exists, 3: assoc, 4: e_const, 5: left_id, 6: left_inv, 7: right_inv,
    # 8: inv.resp, 9: S.sym, 10: S.trans
    # Binders: 11: p, 12: q, 13: hyp_pq
    # Subgoal 1: 14: x, 15: ant_x
    # Subgoal 2: 14: y, 15: ant_y, 16: u, 17: pair_u, 18: v, 19: pair_v, 20: r, 21: pair_r, 22: w, 23: pair_w
    b = _CertBuilder()
    h_uniq   = _hyp!(b, 1)
    h_ex     = _hyp!(b, 2)
    h_assoc  = _hyp!(b, 3)
    h_econst = _hyp!(b, 4)
    h_lid    = _hyp!(b, 5)
    h_linv   = _hyp!(b, 6)
    h_rinv   = _hyp!(b, 7)
    h_inv_r  = _hyp!(b, 8)
    h_sym    = _hyp!(b, 9)
    h_trans  = _hyp!(b, 10)
    h_pq     = _hyp!(b, 13)
    p1q_invb = _and_l!(b, h_pq)
    p2q_inva = _and_r!(b, h_pq)

    # --- Subgoal 1: inv(mu(p)) is left inverse of mu(p) ---
    p1_x = apply_term(p1, x_p; context=ctx_pqx); p2_x = apply_term(p2, x_p; context=ctx_pqx); mu_x = apply_term(mu, x_p; context=ctx_pqx)
    mup_x = apply_term(mu, p_p; context=ctx_pqx); invmup_x = apply_term(inv, mup_x; context=ctx_pqx)
    inv_p2x = apply_term(inv, p2_x; context=ctx_pqx); e_p2x = apply_term(e_map, p2_x; context=ctx_pqx); e_mup_x = apply_term(e_map, mup_x; context=ctx_pqx)

    hx = _hyp!(b, 15); p1x_invmup = _and_l!(b, hx); p2x_mup = _and_r!(b, hx)
    mup_p2x = _eq_sym!(b, h_sym, p2_x, mup_x, p2x_mup)
    invmup_invp2x = _map_resp!(b, h_inv_r, mup_x, p2_x, mup_p2x)
    p1x_invp2x = _eq_trans!(b, h_trans, p1_x, invmup_x, inv_p2x, p1x_invmup, invmup_invp2x)
    mux_ep2x = _imp_elim!(b, _forall_elim!(b, h_linv, x_p), p1x_invp2x)
    ep2x_emup = _forall_elim!(b, _forall_elim!(b, h_econst, p2_x), mup_x)
    mux_emup = _eq_trans!(b, h_trans, mu_x, e_p2x, e_mup_x, mux_ep2x, ep2x_emup)
    sg1 = _forall_intro!(b, f_linv_goal, x_p, _imp_intro!(b, ant_x, mux_emup))

    # --- Subgoal 2: mu(q) = b⁻¹a⁻¹ is right inverse of mu(p) = ab ---
    a_t = apply_term(p1, p_p; context=ctx_all); b_t = apply_term(p2, p_p; context=ctx_all); mup_t = apply_term(mu, p_p; context=ctx_all)
    p1q_t = apply_term(p1, q_p; context=ctx_all); p2q_t = apply_term(p2, q_p; context=ctx_all); muq_t = apply_term(mu, q_p; context=ctx_all)
    p1y_t = apply_term(p1, y_p; context=ctx_all); p2y_t = apply_term(p2, y_p; context=ctx_all); muy_t = apply_term(mu, y_p; context=ctx_all)
    p1u_t = apply_term(p1, u_w; context=ctx_all); p2u_t = apply_term(p2, u_w; context=ctx_all); muu_t = apply_term(mu, u_w; context=ctx_all)
    p1v_t = apply_term(p1, v_w; context=ctx_all); p2v_t = apply_term(p2, v_w; context=ctx_all); muv_t = apply_term(mu, v_w; context=ctx_all)
    p1r_t = apply_term(p1, r_w; context=ctx_all); p2r_t = apply_term(p2, r_w; context=ctx_all); mur_t = apply_term(mu, r_w; context=ctx_all)
    p1w_t = apply_term(p1, w_w; context=ctx_all); p2w_t = apply_term(p2, w_w; context=ctx_all); muw_t = apply_term(mu, w_w; context=ctx_all)
    inva_t = apply_term(inv, a_t; context=ctx_all); invb_t = apply_term(inv, b_t; context=ctx_all)

    hy = _hyp!(b, 15); p1y_mup = _and_l!(b, hy); p2y_muq = _and_r!(b, hy)

    ex_u = _forall_elim!(b, _forall_elim!(b, h_ex, b_t), p1q_t)
    ex_v = _forall_elim!(b, _forall_elim!(b, h_ex, muu_t), p2q_t)
    ex_r = _forall_elim!(b, _forall_elim!(b, h_ex, b_t), muq_t)
    ex_w = _forall_elim!(b, _forall_elim!(b, h_ex, a_t), mur_t)

    hu = _hyp!(b, 17); p1u_b = _and_l!(b, hu); p2u_p1q = _and_r!(b, hu)
    hv = _hyp!(b, 19); p1v_muu = _and_l!(b, hv); p2v_p2q = _and_r!(b, hv)
    hr = _hyp!(b, 21); p1r_b = _and_l!(b, hr); p2r_muq = _and_r!(b, hr)
    hw = _hyp!(b, 23); p1w_a = _and_l!(b, hw); p2w_mur = _and_r!(b, hw)

    # 2a. mu(u) = e(p1(u)) via right_inv(u)
    b_p1u = _eq_sym!(b, h_sym, p1u_t, b_t, p1u_b)
    invb_invp1u = _map_resp!(b, h_inv_r, b_t, p1u_t, b_p1u)
    p2u_invp1u = _eq_chain!(b, h_trans, h_sym, [
        (p2u_t, p1q_t, p2u_p1q),
        (p1q_t, invb_t, p1q_invb),
        (invb_t, apply_term(inv, p1u_t; context=ctx_all), invb_invp1u),
    ])
    muu_ep1u = _imp_elim!(b, _forall_elim!(b, h_rinv, u_w), p2u_invp1u)

    # 2b. mu(v) = p2(v) = p2(q) = inv(a) via left_id(v)
    ep1u_ep2v = _forall_elim!(b, _forall_elim!(b, h_econst, p1u_t), p2v_t)
    p1v_ep2v = _eq_chain!(b, h_trans, h_sym, [
        (p1v_t, muu_t, p1v_muu),
        (muu_t, apply_term(e_map, p1u_t; context=ctx_all), muu_ep1u),
        (apply_term(e_map, p1u_t; context=ctx_all), apply_term(e_map, p2v_t; context=ctx_all), ep1u_ep2v),
    ])
    muv_p2v = _imp_elim!(b, _forall_elim!(b, h_lid, v_w), p1v_ep2v)
    muv_inva = _eq_chain!(b, h_trans, h_sym, [
        (muv_t, p2v_t, muv_p2v),
        (p2v_t, p2q_t, p2v_p2q),
        (p2q_t, inva_t, p2q_inva),
    ])

    # 2c. mu(v) = mu(r) via assoc(u, q, v, r)
    p1r_p1u = _eq_chain!(b, h_trans, h_sym, [(p1r_t, b_t, p1r_b), (b_t, p1u_t, b_p1u)])
    ant_uqvr = _and_intro!(b,
        _and_intro!(b, p2u_p1q, p1v_muu),
        _and_intro!(b, p2v_p2q, _and_intro!(b, p1r_p1u, p2r_muq))
    )
    muv_mur = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, u_w), q_p), v_w), r_w), ant_uqvr)

    # 2d. mu(w) = e(p1(w)) via right_inv(w) since p2(w) = mu(r) = mu(v) = inv(a) = inv(p1(w))
    a_p1w = _eq_sym!(b, h_sym, p1w_t, a_t, p1w_a)
    inva_invp1w = _map_resp!(b, h_inv_r, a_t, p1w_t, a_p1w)
    p2w_invp1w = _eq_chain!(b, h_trans, h_sym, [
        (p2w_t, mur_t, p2w_mur),
        (mur_t, muv_t, :sym, muv_mur),
        (muv_t, inva_t, muv_inva),
        (inva_t, apply_term(inv, p1w_t; context=ctx_all), inva_invp1w),
    ])
    muw_ep1w = _imp_elim!(b, _forall_elim!(b, h_rinv, w_w), p2w_invp1w)

    # 2e. mu(y) = mu(w) via assoc(p, r, y, w)
    b_p1r = _eq_sym!(b, h_sym, p1r_t, b_t, p1r_b)
    p2y_p2r = _eq_chain!(b, h_trans, h_sym, [(p2y_t, muq_t, p2y_muq), (muq_t, p2r_t, :sym, p2r_muq)])
    ant_pryw = _and_intro!(b,
        _and_intro!(b, b_p1r, p1y_mup),
        _and_intro!(b, p2y_p2r, _and_intro!(b, p1w_a, p2w_mur))
    )
    muy_muw = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, p_p), r_w), y_p), w_w), ant_pryw)

    # 2f. mu(y) = mu(w) = e(p1(w)) = e(mu(p))
    ep1w_emup = _forall_elim!(b, _forall_elim!(b, h_econst, p1w_t), mup_t)
    muy_emup = _eq_chain!(b, h_trans, h_sym, [
        (muy_t, muw_t, muy_muw),
        (muw_t, apply_term(e_map, p1w_t; context=ctx_all), muw_ep1w),
        (apply_term(e_map, p1w_t; context=ctx_all), apply_term(e_map, mup_t; context=ctx_all), ep1w_emup),
    ])

    el_w = _exists_elim!(b, ex_w, w_w, muy_emup)
    el_r = _exists_elim!(b, ex_r, r_w, el_w)
    el_v = _exists_elim!(b, ex_v, v_w, el_r)
    el_u = _exists_elim!(b, ex_u, u_w, el_v)
    sg2 = _forall_intro!(b, f_rinv_goal, y_p, _imp_intro!(b, ant_y, el_u))

    u1 = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_uniq, mu_p_pq), inv_mup_pq), mu_q_pq)
    res = _imp_elim!(b, _imp_elim!(b, u1, sg1), sg2)
    root = _forall_intro!(b, target, p_p, _forall_intro!(b, inner_q, q_p, _imp_intro!(b, hyp_pq, res)))

    cert = _finish(b, root)
    prems = (
        TheoremPremise(declaration_ref(inv_uniq)),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        _premise_for(g.monoid.semigroup.associativity),
        _premise_for(g.monoid.identity_constant),
        _premise_for(g.monoid.left_identity),
        _premise_for(g.left_inverse),
        _premise_for(g.right_inverse),
        AdmissionAssumptionPremise(g.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# ALG-G3: Abelian Group Product Inverse  (a · b)⁻¹ = a⁻¹ · b⁻¹
# Derived directly from `product_inverse` (TheoremPremise) + `ag.commutativity`!
# ---------------------------------------------------------------------------

function abelian_product_inverse_formula(ag::AbelianGroup)
    g = forget_to_group(ag)
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    inv = g.inverse_sym
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(p1, q), apply_term(inv, apply_term(p1, p))),
                    element_equality_formula(S, apply_term(p2, q), apply_term(inv, apply_term(p2, p)))
                ),
                element_equality_formula(S, apply_term(inv, apply_term(mu, p)), apply_term(mu, q))
            )
        )
    )
end

"""
    prove_abelian_product_inverse(theory::TheorySnapshot, ag::AbelianGroup, prod_inv::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

Prove `(a · b)⁻¹ = a⁻¹ · b⁻¹` in an `AbelianGroup` by combining `prove_product_inverse`
(`TheoremPremise`) with `ag.commutativity`.
"""
function prove_abelian_product_inverse(theory::TheorySnapshot, ag::AbelianGroup, prod_inv::Theorem;
        key::String = "$(operation_key(operation(ag))).abelian_product_inverse",
        name::String = "Abelian product inverse law (a*b)^-1 = a^-1 * b^-1")
    g = forget_to_group(ag)
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    inv = g.inverse_sym

    target = abelian_product_inverse_formula(ag)

    p_p = ParameterTerm("abpinv_p", ObjectKind)
    q_p = ParameterTerm("abpinv_q", ObjectKind)
    r_w = ParameterTerm("abpinv_r", ObjectKind) # (b⁻¹, a⁻¹)

    ctx_pq = FormationContext(membership_formula(p_p, P), membership_formula(q_p, P))
    ctx_all = FormationContext(membership_formula(p_p, P), membership_formula(q_p, P), membership_formula(r_w, P))

    inner_q = substitute_bound(target.body, p_p)
    hyp_pq = and_formula(
        element_equality_formula(S, apply_term(p1, q_p; context=ctx_pq), apply_term(inv, apply_term(p1, p_p; context=ctx_pq); context=ctx_pq); formation_context=ctx_pq),
        element_equality_formula(S, apply_term(p2, q_p; context=ctx_pq), apply_term(inv, apply_term(p2, p_p; context=ctx_pq); context=ctx_pq); formation_context=ctx_pq)
    )

    inva_t = apply_term(inv, apply_term(p1, p_p; context=ctx_all); context=ctx_all)
    invb_t = apply_term(inv, apply_term(p2, p_p; context=ctx_all); context=ctx_all)
    mup_t  = apply_term(mu, p_p; context=ctx_all)
    invmup_t = apply_term(inv, mup_t; context=ctx_all)
    p1q_t = apply_term(p1, q_p; context=ctx_all); p2q_t = apply_term(p2, q_p; context=ctx_all); muq_t = apply_term(mu, q_p; context=ctx_all)
    p1r_t = apply_term(p1, r_w; context=ctx_all); p2r_t = apply_term(p2, r_w; context=ctx_all); mur_t = apply_term(mu, r_w; context=ctx_all)

    # Premises: 1: prod_inv, 2: comm, 3: pair_exists, 4: S.sym, 5: S.trans
    # Binders: 6: p, 7: q, 8: hyp_pq, 9: r, 10: pair_r
    b = _CertBuilder()
    h_pinv  = _hyp!(b, 1)
    h_comm  = _hyp!(b, 2)
    h_ex    = _hyp!(b, 3)
    h_sym   = _hyp!(b, 4)
    h_trans = _hyp!(b, 5)
    h_pq    = _hyp!(b, 8); p1q_inva = _and_l!(b, h_pq); p2q_invb = _and_r!(b, h_pq)

    ex_r = _forall_elim!(b, _forall_elim!(b, h_ex, invb_t), inva_t)
    hr = _hyp!(b, 10); p1r_invb = _and_l!(b, hr); p2r_inva = _and_r!(b, hr)

    # inv(mu(p)) = mu(r) via prod_inv(p, r)
    invmup_mur = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_pinv, p_p), r_w), _and_intro!(b, p1r_invb, p2r_inva))

    # mu(r) = mu(q) via comm(r, q) since p1(r) = inv(b) = p2(q) and p2(r) = inv(a) = p1(q)
    p1r_p2q = _eq_chain!(b, h_trans, h_sym, [(p1r_t, invb_t, p1r_invb), (invb_t, p2q_t, :sym, p2q_invb)])
    p2r_p1q = _eq_chain!(b, h_trans, h_sym, [(p2r_t, inva_t, p2r_inva), (inva_t, p1q_t, :sym, p1q_inva)])
    mur_muq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_comm, r_w), q_p), _and_intro!(b, p1r_p2q, p2r_p1q))

    invmup_muq = _eq_trans!(b, h_trans, invmup_t, mur_t, muq_t, invmup_mur, mur_muq)
    el_r = _exists_elim!(b, ex_r, r_w, invmup_muq)
    root = _forall_intro!(b, target, p_p, _forall_intro!(b, inner_q, q_p, _imp_intro!(b, hyp_pq, el_r)))

    cert = _finish(b, root)
    prems = (
        TheoremPremise(declaration_ref(prod_inv)),
        _premise_for(ag.commutativity),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        AdmissionAssumptionPremise(algebra_carrier(g).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
