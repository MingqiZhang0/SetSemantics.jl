# Stage ALG4: Left Cancellation Law in a Group.
#
# Theorem: In any Group (S, μ, e, inv):
#   ∀x,y∈P, (p1(x) =_S p1(y) ∧ μ(x) =_S μ(y)) ⇒ p2(x) =_S p2(y)

function left_cancellation_formula(g::Group)
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, x ->
        forall_in(P, y ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(p1, x), apply_term(p1, y)),
                    element_equality_formula(S, apply_term(mu, x), apply_term(mu, y))
                ),
                element_equality_formula(S, apply_term(p2, x), apply_term(p2, y))
            )
        )
    )
end

"""
    prove_left_cancellation(theory::TheorySnapshot, g::Group; key, name)
        -> (TheorySnapshot, Theorem)

Prove the left cancellation law in `Group` `g`, verified by `SetSemantics.checked_proof`.
"""
function prove_left_cancellation(theory::TheorySnapshot, g::Group;
        key::String = "$(operation_key(operation(g))).left_cancellation",
        name::String = "Left cancellation law in Group")
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    e_map = g.monoid.identity_sym
    inv = g.inverse_sym

    target = left_cancellation_formula(g)

    x_p = ParameterTerm("lcan_x", ObjectKind)
    y_p = ParameterTerm("lcan_y", ObjectKind)
    u_w = ParameterTerm("lcan_u", ObjectKind)
    r_w = ParameterTerm("lcan_r", ObjectKind)
    v_w = ParameterTerm("lcan_v", ObjectKind)
    t_w = ParameterTerm("lcan_t", ObjectKind)
    w_w = ParameterTerm("lcan_w", ObjectKind)

    ctx_xy = FormationContext(membership_formula(x_p, P), membership_formula(y_p, P))
    ctx_all = FormationContext(
        membership_formula(x_p, P), membership_formula(y_p, P),
        membership_formula(u_w, P), membership_formula(r_w, P),
        membership_formula(v_w, P), membership_formula(t_w, P), membership_formula(w_w, P)
    )

    p1_x = apply_term(p1, x_p; context=ctx_all); p2_x = apply_term(p2, x_p; context=ctx_all); mu_x = apply_term(mu, x_p; context=ctx_all)
    p1_y = apply_term(p1, y_p; context=ctx_all); p2_y = apply_term(p2, y_p; context=ctx_all); mu_y = apply_term(mu, y_p; context=ctx_all)
    inv_a = apply_term(inv, p1_x; context=ctx_all)

    p1_u = apply_term(p1, u_w; context=ctx_all); p2_u = apply_term(p2, u_w; context=ctx_all); mu_u = apply_term(mu, u_w; context=ctx_all)
    p1_r = apply_term(p1, r_w; context=ctx_all); p2_r = apply_term(p2, r_w; context=ctx_all); mu_r = apply_term(mu, r_w; context=ctx_all)
    p1_v = apply_term(p1, v_w; context=ctx_all); p2_v = apply_term(p2, v_w; context=ctx_all); mu_v = apply_term(mu, v_w; context=ctx_all)
    p1_t = apply_term(p1, t_w; context=ctx_all); p2_t = apply_term(p2, t_w; context=ctx_all); mu_t = apply_term(mu, t_w; context=ctx_all)
    p1_w = apply_term(p1, w_w; context=ctx_all); p2_w = apply_term(p2, w_w; context=ctx_all); mu_w = apply_term(mu, w_w; context=ctx_all)

    e_p2u = apply_term(e_map, p2_u; context=ctx_all)
    e_p2r = apply_term(e_map, p2_r; context=ctx_all)
    e_p2t = apply_term(e_map, p2_t; context=ctx_all)

    hyp_xy = and_formula(
        element_equality_formula(S, apply_term(p1, x_p; context=ctx_xy), apply_term(p1, y_p; context=ctx_xy); formation_context=ctx_xy),
        element_equality_formula(S, apply_term(mu, x_p; context=ctx_xy), apply_term(mu, y_p; context=ctx_xy); formation_context=ctx_xy)
    )
    inner_y = substitute_bound(target.body, x_p)

    # Premises:
    # 1: pair_exists, 2: pair_unique, 3: assoc, 4: e_const, 5: left_id, 6: left_inv,
    # 7: inv.resp, 8: mu.resp, 9: S.sym, 10: S.trans
    # Binders/imp: 11:x, 12:y, 13:hyp_xy
    # Witnesses: 14:u, 15:pair_u, 16:r, 17:pair_r, 18:v, 19:pair_v, 20:t, 21:pair_t, 22:w, 23:pair_w
    b = _CertBuilder()
    h_ex     = _hyp!(b, 1)
    h_uniq   = _hyp!(b, 2)
    h_assoc  = _hyp!(b, 3)
    h_econst = _hyp!(b, 4)
    h_lid    = _hyp!(b, 5)
    h_linv   = _hyp!(b, 6)
    h_inv_r  = _hyp!(b, 7)
    h_mu_r   = _hyp!(b, 8)
    h_sym    = _hyp!(b, 9)
    h_trans  = _hyp!(b, 10)
    h_xy     = _hyp!(b, 13)
    p1x_p1y  = _and_l!(b, h_xy)
    mux_muy  = _and_r!(b, h_xy)

    ex_u = _forall_elim!(b, _forall_elim!(b, h_ex, inv_a), p1_x)
    ex_r = _forall_elim!(b, _forall_elim!(b, h_ex, mu_u), p2_x)
    ex_v = _forall_elim!(b, _forall_elim!(b, h_ex, inv_a), mu_x)
    ex_t = _forall_elim!(b, _forall_elim!(b, h_ex, mu_u), p2_y)
    ex_w = _forall_elim!(b, _forall_elim!(b, h_ex, inv_a), mu_y)

    hu = _hyp!(b, 15); p1u_inva = _and_l!(b, hu); p2u_p1x = _and_r!(b, hu)
    hr = _hyp!(b, 17); p1r_muu  = _and_l!(b, hr); p2r_p2x = _and_r!(b, hr)
    hv = _hyp!(b, 19); p1v_inva = _and_l!(b, hv); p2v_mux = _and_r!(b, hv)
    ht = _hyp!(b, 21); p1t_muu  = _and_l!(b, ht); p2t_p2y = _and_r!(b, ht)
    hw = _hyp!(b, 23); p1w_inva = _and_l!(b, hw); p2w_muy = _and_r!(b, hw)

    # 1. mu(u) =_S e(p2(u))
    p1x_p2u     = _eq_sym!(b, h_sym, p2_u, p1_x, p2u_p1x)
    inva_invp2u = _map_resp!(b, h_inv_r, p1_x, p2_u, p1x_p2u)
    p1u_invp2u  = _eq_trans!(b, h_trans, p1_u, inv_a, apply_term(inv, p2_u; context=ctx_all), p1u_inva, inva_invp2u)
    muu_ep2u    = _imp_elim!(b, _forall_elim!(b, h_linv, u_w), p1u_invp2u)

    # 2. mu(r) =_S p2(x)
    ep2u_ep2r = _forall_elim!(b, _forall_elim!(b, h_econst, p2_u), p2_r)
    muu_ep2r  = _eq_trans!(b, h_trans, mu_u, e_p2u, e_p2r, muu_ep2u, ep2u_ep2r)
    p1r_ep2r  = _eq_trans!(b, h_trans, p1_r, mu_u, e_p2r, p1r_muu, muu_ep2r)
    mur_p2r   = _imp_elim!(b, _forall_elim!(b, h_lid, r_w), p1r_ep2r)
    mur_p2x   = _eq_trans!(b, h_trans, mu_r, p2_r, p2_x, mur_p2r, p2r_p2x)

    # 3. mu(t) =_S p2(y)
    ep2u_ep2t = _forall_elim!(b, _forall_elim!(b, h_econst, p2_u), p2_t)
    muu_ep2t  = _eq_trans!(b, h_trans, mu_u, e_p2u, e_p2t, muu_ep2u, ep2u_ep2t)
    p1t_ep2t  = _eq_trans!(b, h_trans, p1_t, mu_u, e_p2t, p1t_muu, muu_ep2t)
    mut_p2t   = _imp_elim!(b, _forall_elim!(b, h_lid, t_w), p1t_ep2t)
    mut_p2y   = _eq_trans!(b, h_trans, mu_t, p2_t, p2_y, mut_p2t, p2t_p2y)

    # 4. mu(r) =_S mu(v) via assoc(u, x, r, v)
    inva_p1u = _eq_sym!(b, h_sym, p1_u, inv_a, p1u_inva)
    p1v_p1u  = _eq_trans!(b, h_trans, p1_v, inv_a, p1_u, p1v_inva, inva_p1u)
    ant1 = _and_intro!(b,
        _and_intro!(b, p2u_p1x, p1r_muu),
        _and_intro!(b, p2r_p2x, _and_intro!(b, p1v_p1u, p2v_mux))
    )
    mur_muv = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, u_w), x_p), r_w), v_w), ant1)

    # 5. mu(t) =_S mu(w) via assoc(u, y, t, w)
    p2u_p1y = _eq_trans!(b, h_trans, p2_u, p1_x, p1_y, p2u_p1x, p1x_p1y)
    p1w_p1u = _eq_trans!(b, h_trans, p1_w, inv_a, p1_u, p1w_inva, inva_p1u)
    ant2 = _and_intro!(b,
        _and_intro!(b, p2u_p1y, p1t_muu),
        _and_intro!(b, p2t_p2y, _and_intro!(b, p1w_p1u, p2w_muy))
    )
    mut_muw = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, u_w), y_p), t_w), w_w), ant2)

    # 6. mu(v) =_S mu(w) via pair_unique(v, w) + mu.resp
    inva_p1w = _eq_sym!(b, h_sym, p1_w, inv_a, p1w_inva)
    p1v_p1w  = _eq_trans!(b, h_trans, p1_v, inv_a, p1_w, p1v_inva, inva_p1w)
    muy_p2w  = _eq_sym!(b, h_sym, p2_w, mu_y, p2w_muy)
    p2v_muy  = _eq_trans!(b, h_trans, p2_v, mu_x, mu_y, p2v_mux, mux_muy)
    p2v_p2w  = _eq_trans!(b, h_trans, p2_v, mu_y, p2_w, p2v_muy, muy_p2w)
    v_eq_w   = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_uniq, v_w), w_w), _and_intro!(b, p1v_p1w, p2v_p2w))
    muv_muw  = _map_resp!(b, h_mu_r, v_w, w_w, v_eq_w)

    # 7. Chain: p2(x) =_S mu(r) =_S mu(v) =_S mu(w) =_S mu(t) =_S p2(y)
    p2x_mur = _eq_sym!(b, h_sym, mu_r, p2_x, mur_p2x)
    p2x_muv = _eq_trans!(b, h_trans, p2_x, mu_r, mu_v, p2x_mur, mur_muv)
    p2x_muw = _eq_trans!(b, h_trans, p2_x, mu_v, mu_w, p2x_muv, muv_muw)
    muw_mut = _eq_sym!(b, h_sym, mu_t, mu_w, mut_muw)
    p2x_mut = _eq_trans!(b, h_trans, p2_x, mu_w, mu_t, p2x_muw, muw_mut)
    p2x_p2y = _eq_trans!(b, h_trans, p2_x, mu_t, p2_y, p2x_mut, mut_p2y)

    el_w = _exists_elim!(b, ex_w, w_w, p2x_p2y)
    el_t = _exists_elim!(b, ex_t, t_w, el_w)
    el_v = _exists_elim!(b, ex_v, v_w, el_t)
    el_r = _exists_elim!(b, ex_r, r_w, el_v)
    el_u = _exists_elim!(b, ex_u, u_w, el_r)
    i_xy = _imp_intro!(b, hyp_xy, el_u)
    f_y  = _forall_intro!(b, inner_y, y_p, i_xy)
    f_x  = _forall_intro!(b, target, x_p, f_y)

    cert = _finish(b, f_x)
    prems = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)),
        _premise_for(g.monoid.semigroup.associativity),
        _premise_for(g.monoid.identity_constant),
        _premise_for(g.monoid.left_identity),
        _premise_for(g.left_inverse),
        AdmissionAssumptionPremise(g.inverse_resp_ref),
        AdmissionAssumptionPremise(op.op_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# Stage ALG-G1.1: Right Cancellation Law in a Group.
# Theorem: ∀x,y∈P, (p2(x) =_S p2(y) ∧ μ(x) =_S μ(y)) ⇒ p1(x) =_S p1(y)
# Uses right inverse, right identity, associativity, and _eq_chain! / _op_congruence!.
# ---------------------------------------------------------------------------

function right_cancellation_formula(g::Group)
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, x ->
        forall_in(P, y ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(p2, x), apply_term(p2, y)),
                    element_equality_formula(S, apply_term(mu, x), apply_term(mu, y))
                ),
                element_equality_formula(S, apply_term(p1, x), apply_term(p1, y))
            )
        )
    )
end

"""
    prove_right_cancellation(theory::TheorySnapshot, g::Group; key, name)
        -> (TheorySnapshot, Theorem)

Prove the right cancellation law `(b · a = c · a) ⇒ b = c` in `Group` `g`,
using right inverse, right identity, associativity, and the equational chain helper.
Verified by `SetSemantics.checked_proof` (`KernelChecked`).
"""
function prove_right_cancellation(theory::TheorySnapshot, g::Group;
        key::String = "$(operation_key(operation(g))).right_cancellation",
        name::String = "Right cancellation law in Group")
    op = operation(g)
    S = algebra_carrier(g).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    e_map = g.monoid.identity_sym
    inv = g.inverse_sym

    target = right_cancellation_formula(g)

    x_p = ParameterTerm("rcan_x", ObjectKind)
    y_p = ParameterTerm("rcan_y", ObjectKind)
    u_w = ParameterTerm("rcan_u", ObjectKind) # (a, a⁻¹) where a = p2(x)
    r_w = ParameterTerm("rcan_r", ObjectKind) # (mu(x), a⁻¹)
    v_w = ParameterTerm("rcan_v", ObjectKind) # (p1(x), mu(u))
    t_w = ParameterTerm("rcan_t", ObjectKind) # (mu(y), a⁻¹)
    w_w = ParameterTerm("rcan_w", ObjectKind) # (p1(y), mu(u))

    ctx_xy = FormationContext(membership_formula(x_p, P), membership_formula(y_p, P))
    ctx_all = FormationContext(
        membership_formula(x_p, P), membership_formula(y_p, P),
        membership_formula(u_w, P), membership_formula(r_w, P),
        membership_formula(v_w, P), membership_formula(t_w, P), membership_formula(w_w, P)
    )

    p1_x = apply_term(p1, x_p; context=ctx_all); p2_x = apply_term(p2, x_p; context=ctx_all); mu_x = apply_term(mu, x_p; context=ctx_all)
    p1_y = apply_term(p1, y_p; context=ctx_all); p2_y = apply_term(p2, y_p; context=ctx_all); mu_y = apply_term(mu, y_p; context=ctx_all)
    inv_a = apply_term(inv, p2_x; context=ctx_all)

    p1_u = apply_term(p1, u_w; context=ctx_all); p2_u = apply_term(p2, u_w; context=ctx_all); mu_u = apply_term(mu, u_w; context=ctx_all)
    p1_r = apply_term(p1, r_w; context=ctx_all); p2_r = apply_term(p2, r_w; context=ctx_all); mu_r = apply_term(mu, r_w; context=ctx_all)
    p1_v = apply_term(p1, v_w; context=ctx_all); p2_v = apply_term(p2, v_w; context=ctx_all); mu_v = apply_term(mu, v_w; context=ctx_all)
    p1_t = apply_term(p1, t_w; context=ctx_all); p2_t = apply_term(p2, t_w; context=ctx_all); mu_t = apply_term(mu, t_w; context=ctx_all)
    p1_w = apply_term(p1, w_w; context=ctx_all); p2_w = apply_term(p2, w_w; context=ctx_all); mu_w = apply_term(mu, w_w; context=ctx_all)

    e_p1u = apply_term(e_map, p1_u; context=ctx_all)
    e_p1v = apply_term(e_map, p1_v; context=ctx_all)
    e_p1w = apply_term(e_map, p1_w; context=ctx_all)

    hyp_xy = and_formula(
        element_equality_formula(S, apply_term(p2, x_p; context=ctx_xy), apply_term(p2, y_p; context=ctx_xy); formation_context=ctx_xy),
        element_equality_formula(S, apply_term(mu, x_p; context=ctx_xy), apply_term(mu, y_p; context=ctx_xy); formation_context=ctx_xy)
    )
    inner_y = substitute_bound(target.body, x_p)

    # Premises:
    # 1: pair_exists, 2: pair_unique, 3: assoc, 4: e_const, 5: right_id, 6: right_inv,
    # 7: inv.resp, 8: mu.resp, 9: S.sym, 10: S.trans
    # Binders/imp: 11:x, 12:y, 13:hyp_xy
    # Witnesses: 14:u, 15:pair_u, 16:r, 17:pair_r, 18:v, 19:pair_v, 20:t, 21:pair_t, 22:w, 23:pair_w
    b = _CertBuilder()
    h_ex     = _hyp!(b, 1)
    h_uniq   = _hyp!(b, 2)
    h_assoc  = _hyp!(b, 3)
    h_econst = _hyp!(b, 4)
    h_rid    = _hyp!(b, 5)
    h_rinv   = _hyp!(b, 6)
    h_inv_r  = _hyp!(b, 7)
    h_mu_r   = _hyp!(b, 8)
    h_sym    = _hyp!(b, 9)
    h_trans  = _hyp!(b, 10)
    h_xy     = _hyp!(b, 13)
    p2x_p2y  = _and_l!(b, h_xy)
    mux_muy  = _and_r!(b, h_xy)

    ex_u = _forall_elim!(b, _forall_elim!(b, h_ex, p2_x), inv_a)
    ex_r = _forall_elim!(b, _forall_elim!(b, h_ex, mu_x), inv_a)
    ex_v = _forall_elim!(b, _forall_elim!(b, h_ex, p1_x), mu_u)
    ex_t = _forall_elim!(b, _forall_elim!(b, h_ex, mu_y), inv_a)
    ex_w = _forall_elim!(b, _forall_elim!(b, h_ex, p1_y), mu_u)

    hu = _hyp!(b, 15); p1u_p2x = _and_l!(b, hu); p2u_inva = _and_r!(b, hu)
    hr = _hyp!(b, 17); p1r_mux = _and_l!(b, hr); p2r_inva = _and_r!(b, hr)
    hv = _hyp!(b, 19); p1v_p1x = _and_l!(b, hv); p2v_muu  = _and_r!(b, hv)
    ht = _hyp!(b, 21); p1t_muy = _and_l!(b, ht); p2t_inva = _and_r!(b, ht)
    hw = _hyp!(b, 23); p1w_p1y = _and_l!(b, hw); p2w_muu  = _and_r!(b, hw)

    # 1. mu(u) =_S e(p1(u)) via right_inv(u)
    p2x_p1u     = _eq_sym!(b, h_sym, p1_u, p2_x, p1u_p2x)
    inva_invp1u = _map_resp!(b, h_inv_r, p2_x, p1_u, p2x_p1u)
    p2u_invp1u  = _eq_trans!(b, h_trans, p2_u, inv_a, apply_term(inv, p1_u; context=ctx_all), p2u_inva, inva_invp1u)
    muu_ep1u    = _imp_elim!(b, _forall_elim!(b, h_rinv, u_w), p2u_invp1u)

    # 2. mu(v) =_S p1(x) via right_id(v)
    ep1u_ep1v = _forall_elim!(b, _forall_elim!(b, h_econst, p1_u), p1_v)
    p2v_ep1v  = _eq_chain!(b, h_trans, h_sym, [
        (p2_v, mu_u, p2v_muu),
        (mu_u, e_p1u, muu_ep1u),
        (e_p1u, e_p1v, ep1u_ep1v),
    ])
    muv_p1v   = _imp_elim!(b, _forall_elim!(b, h_rid, v_w), p2v_ep1v)
    muv_p1x   = _eq_trans!(b, h_trans, mu_v, p1_v, p1_x, muv_p1v, p1v_p1x)

    # 3. mu(w) =_S p1(y) via right_id(w)
    ep1u_ep1w = _forall_elim!(b, _forall_elim!(b, h_econst, p1_u), p1_w)
    p2w_ep1w  = _eq_chain!(b, h_trans, h_sym, [
        (p2_w, mu_u, p2w_muu),
        (mu_u, e_p1u, muu_ep1u),
        (e_p1u, e_p1w, ep1u_ep1w),
    ])
    muw_p1w   = _imp_elim!(b, _forall_elim!(b, h_rid, w_w), p2w_ep1w)
    muw_p1y   = _eq_trans!(b, h_trans, mu_w, p1_w, p1_y, muw_p1w, p1w_p1y)

    # 4. mu(r) =_S mu(v) via assoc(x, u, r, v)
    p2r_p2u = _eq_chain!(b, h_trans, h_sym, [(p2_r, inv_a, p2r_inva), (inv_a, p2_u, :sym, p2u_inva)])
    ant1 = _and_intro!(b,
        _and_intro!(b, p2x_p1u, p1r_mux),
        _and_intro!(b, p2r_p2u, _and_intro!(b, p1v_p1x, p2v_muu))
    )
    mur_muv = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, x_p), u_w), r_w), v_w), ant1)

    # 5. mu(t) =_S mu(w) via assoc(y, u, t, w)
    p2y_p1u = _eq_chain!(b, h_trans, h_sym, [(p2_y, p2_x, :sym, p2x_p2y), (p2_x, p1_u, p2x_p1u)])
    p2t_p2u = _eq_chain!(b, h_trans, h_sym, [(p2_t, inv_a, p2t_inva), (inv_a, p2_u, :sym, p2u_inva)])
    ant2 = _and_intro!(b,
        _and_intro!(b, p2y_p1u, p1t_muy),
        _and_intro!(b, p2t_p2u, _and_intro!(b, p1w_p1y, p2w_muu))
    )
    mut_muw = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, y_p), u_w), t_w), w_w), ant2)

    # 6. mu(r) =_S mu(t) via _op_congruence!(r, t)
    p1r_p1t = _eq_chain!(b, h_trans, h_sym, [
        (p1_r, mu_x, p1r_mux),
        (mu_x, mu_y, mux_muy),
        (mu_y, p1_t, :sym, p1t_muy),
    ])
    p2r_p2t = _eq_chain!(b, h_trans, h_sym, [(p2_r, inv_a, p2r_inva), (inv_a, p2_t, :sym, p2t_inva)])
    mur_mut = _op_congruence!(b, h_uniq, h_mu_r, r_w, t_w, p1r_p1t, p2r_p2t)

    # 7. Final chain: p1(x) =_S mu(v) =_S mu(r) =_S mu(t) =_S mu(w) =_S p1(y)
    p1x_p1y = _eq_chain!(b, h_trans, h_sym, [
        (p1_x, mu_v, :sym, muv_p1x),
        (mu_v, mu_r, :sym, mur_muv),
        (mu_r, mu_t, mur_mut),
        (mu_t, mu_w, mut_muw),
        (mu_w, p1_y, muw_p1y),
    ])

    el_w = _exists_elim!(b, ex_w, w_w, p1x_p1y)
    el_t = _exists_elim!(b, ex_t, t_w, el_w)
    el_v = _exists_elim!(b, ex_v, v_w, el_t)
    el_r = _exists_elim!(b, ex_r, r_w, el_v)
    el_u = _exists_elim!(b, ex_u, u_w, el_r)
    i_xy = _imp_intro!(b, hyp_xy, el_u)
    f_y  = _forall_intro!(b, inner_y, y_p, i_xy)
    f_x  = _forall_intro!(b, target, x_p, f_y)

    cert = _finish(b, f_x)
    prems = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)),
        _premise_for(g.monoid.semigroup.associativity),
        _premise_for(g.monoid.identity_constant),
        _premise_for(g.monoid.right_identity),
        _premise_for(g.right_inverse),
        AdmissionAssumptionPremise(g.inverse_resp_ref),
        AdmissionAssumptionPremise(op.op_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(g).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
