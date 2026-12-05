# Stage ALG3: Uniqueness of Inverses in a Monoid.
#
# Theorem: In any Monoid (S, μ, e):
#   ∀a,b,c∈S,
#     (∀p∈P, (p1(p) =_S b ∧ p2(p) =_S a) ⇒ μ(p) =_S e(a)) ⇒
#     (∀q∈P, (p1(q) =_S a ∧ p2(q) =_S c) ⇒ μ(q) =_S e(a)) ⇒
#     b =_S c
#
# Proof uses associativity, left identity, right identity, identity constantness,
# product existence, and setoid sym/trans.

function _premise_for(ev::AlgebraicEvidence)
    return ev isa Axiom ? TopLevelAxiomPremise(declaration_ref(ev)) : TheoremPremise(declaration_ref(ev))
end

function _is_product_eq_formula(op::BinaryOperation, x::FormalTerm, y::FormalTerm, res::FormalTerm; formation_context=nothing)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    if formation_context === nothing
        return forall_in(P, p ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(p1, p), x),
                    element_equality_formula(S, apply_term(p2, p), y)
                ),
                element_equality_formula(S, apply_term(mu, p), res)
            )
        )
    else
        return forall_in(P, p ->
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(p1, p), x; formation_context=formation_context),
                    element_equality_formula(S, apply_term(p2, p), y; formation_context=formation_context)
                ),
                element_equality_formula(S, apply_term(mu, p), res; formation_context=formation_context)
            );
            context=formation_context
        )
    end
end

function inverse_uniqueness_formula(mon::Monoid)
    S = algebra_carrier(mon).symbol
    op = operation(mon)
    e_map = mon.identity_sym
    return forall_in(S, a ->
        forall_in(S, b ->
            forall_in(S, c ->
                implies_formula(
                    _is_product_eq_formula(op, b, a, apply_term(e_map, a)),
                    implies_formula(
                        _is_product_eq_formula(op, a, c, apply_term(e_map, a)),
                        element_equality_formula(S, b, c)
                    )
                )
            )
        )
    )
end

"""
    prove_inverse_uniqueness(theory::TheorySnapshot, mon::Monoid; key, name)
        -> (TheorySnapshot, Theorem)

Prove that in any `Monoid`, if `b` is a left inverse of `a` and `c` is a right inverse of `a`,
then `b =_S c`. Verified by `SetSemantics.checked_proof` (`KernelChecked`).
"""
function prove_inverse_uniqueness(theory::TheorySnapshot, mon::Monoid;
        key::String = "$(algebra_carrier(mon).decl.semantic_key).inverse_uniqueness",
        name::String = "Uniqueness of left and right inverse in Monoid")
    op = operation(mon)
    S = algebra_carrier(mon).symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    e_map = mon.identity_sym

    target = inverse_uniqueness_formula(mon)

    a_p = ParameterTerm("$(key).a", ObjectKind)
    b_p = ParameterTerm("$(key).b", ObjectKind)
    c_p = ParameterTerm("$(key).c", ObjectKind)
    p_w = ParameterTerm("$(key).p", ObjectKind)
    q_w = ParameterTerm("$(key).q", ObjectKind)
    r_w = ParameterTerm("$(key).r", ObjectKind)
    s_w = ParameterTerm("$(key).s", ObjectKind)

    ctx_abc = FormationContext(membership_formula(a_p, S), membership_formula(b_p, S), membership_formula(c_p, S))
    ctx_all = FormationContext(
        membership_formula(a_p, S), membership_formula(b_p, S), membership_formula(c_p, S),
        membership_formula(p_w, P), membership_formula(q_w, P),
        membership_formula(r_w, P), membership_formula(s_w, P)
    )

    e_a = apply_term(e_map, a_p; context=ctx_abc)
    hyp_ba = _is_product_eq_formula(op, b_p, a_p, e_a; formation_context=ctx_abc)
    hyp_ac = _is_product_eq_formula(op, a_p, c_p, e_a; formation_context=ctx_abc)

    inner_b = substitute_bound(target.body, a_p)
    inner_c = substitute_bound(inner_b.body, b_p)

    p1_p = apply_term(p1, p_w; context=ctx_all); p2_p = apply_term(p2, p_w; context=ctx_all); mu_p = apply_term(mu, p_w; context=ctx_all)
    p1_q = apply_term(p1, q_w; context=ctx_all); p2_q = apply_term(p2, q_w; context=ctx_all); mu_q = apply_term(mu, q_w; context=ctx_all)
    p1_r = apply_term(p1, r_w; context=ctx_all); p2_r = apply_term(p2, r_w; context=ctx_all); mu_r = apply_term(mu, r_w; context=ctx_all)
    p1_s = apply_term(p1, s_w; context=ctx_all); p2_s = apply_term(p2, s_w; context=ctx_all); mu_s = apply_term(mu, s_w; context=ctx_all)

    e_p2r = apply_term(e_map, p2_r; context=ctx_all)
    e_p1s = apply_term(e_map, p1_s; context=ctx_all)

    # Premises: 1:pair_ex, 2:assoc, 3:e_const, 4:left_id, 5:right_id, 6:S.sym, 7:S.trans
    # Binders/imps: 8:a, 9:b, 10:c, 11:hyp_ba, 12:hyp_ac
    # Witnesses: 13:p, 14:pair_p, 15:q, 16:pair_q, 17:r, 18:pair_r, 19:s, 20:pair_s
    b = _CertBuilder()
    h_ex     = _hyp!(b, 1)
    h_assoc  = _hyp!(b, 2)
    h_econst = _hyp!(b, 3)
    h_lid    = _hyp!(b, 4)
    h_rid    = _hyp!(b, 5)
    h_sym    = _hyp!(b, 6)
    h_trans  = _hyp!(b, 7)
    h_ba     = _hyp!(b, 11)
    h_ac     = _hyp!(b, 12)

    ex_p = _forall_elim!(b, _forall_elim!(b, h_ex, b_p), a_p)
    ex_q = _forall_elim!(b, _forall_elim!(b, h_ex, a_p), c_p)
    ex_r = _forall_elim!(b, _forall_elim!(b, h_ex, mu_p), c_p)
    ex_s = _forall_elim!(b, _forall_elim!(b, h_ex, b_p), mu_q)

    hp = _hyp!(b, 14); p1p_b = _and_l!(b, hp); p2p_a = _and_r!(b, hp)
    hq = _hyp!(b, 16); p1q_a = _and_l!(b, hq); p2q_c = _and_r!(b, hq)
    hr = _hyp!(b, 18); p1r_mup = _and_l!(b, hr); p2r_c = _and_r!(b, hr)
    hs = _hyp!(b, 20); p1s_b = _and_l!(b, hs); p2s_muq = _and_r!(b, hs)

    # Associativity antecedents
    a_p1q   = _eq_sym!(b, h_sym, p1_q, a_p, p1q_a)
    p2p_p1q = _eq_trans!(b, h_trans, p2_p, a_p, p1_q, p2p_a, a_p1q)

    c_p2q   = _eq_sym!(b, h_sym, p2_q, c_p, p2q_c)
    p2r_p2q = _eq_trans!(b, h_trans, p2_r, c_p, p2_q, p2r_c, c_p2q)

    b_p1p   = _eq_sym!(b, h_sym, p1_p, b_p, p1p_b)
    p1s_p1p = _eq_trans!(b, h_trans, p1_s, b_p, p1_p, p1s_b, b_p1p)

    ant = _and_intro!(b,
        _and_intro!(b, p2p_p1q, p1r_mup),
        _and_intro!(b, p2r_p2q, _and_intro!(b, p1s_p1p, p2s_muq))
    )
    mur_mus = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, p_w), q_w), r_w), s_w), ant)

    # mu(r) =_S c
    mup_ea  = _imp_elim!(b, _forall_elim!(b, h_ba, p_w), hp)
    ea_ep2r = _forall_elim!(b, _forall_elim!(b, h_econst, a_p), p2_r)
    mup_ep2r = _eq_trans!(b, h_trans, mu_p, e_a, e_p2r, mup_ea, ea_ep2r)
    p1r_ep2r = _eq_trans!(b, h_trans, p1_r, mu_p, e_p2r, p1r_mup, mup_ep2r)
    mur_p2r  = _imp_elim!(b, _forall_elim!(b, h_lid, r_w), p1r_ep2r)
    mur_c    = _eq_trans!(b, h_trans, mu_r, p2_r, c_p, mur_p2r, p2r_c)

    # mu(s) =_S b
    muq_ea   = _imp_elim!(b, _forall_elim!(b, h_ac, q_w), hq)
    ea_ep1s  = _forall_elim!(b, _forall_elim!(b, h_econst, a_p), p1_s)
    muq_ep1s = _eq_trans!(b, h_trans, mu_q, e_a, e_p1s, muq_ea, ea_ep1s)
    p2s_ep1s = _eq_trans!(b, h_trans, p2_s, mu_q, e_p1s, p2s_muq, muq_ep1s)
    mus_p1s  = _imp_elim!(b, _forall_elim!(b, h_rid, s_w), p2s_ep1s)
    mus_b    = _eq_trans!(b, h_trans, mu_s, p1_s, b_p, mus_p1s, p1s_b)

    # b =_S mu(s) =_S mu(r) =_S c
    b_mus   = _eq_sym!(b, h_sym, mu_s, b_p, mus_b)
    mus_mur = _eq_sym!(b, h_sym, mu_r, mu_s, mur_mus)
    b_mur   = _eq_trans!(b, h_trans, b_p, mu_s, mu_r, b_mus, mus_mur)
    b_c     = _eq_trans!(b, h_trans, b_p, mu_r, c_p, b_mur, mur_c)

    el_s = _exists_elim!(b, ex_s, s_w, b_c)
    el_r = _exists_elim!(b, ex_r, r_w, el_s)
    el_q = _exists_elim!(b, ex_q, q_w, el_r)
    el_p = _exists_elim!(b, ex_p, p_w, el_q)
    i_ac = _imp_intro!(b, hyp_ac, el_p)
    i_ba = _imp_intro!(b, hyp_ba, i_ac)
    f_c  = _forall_intro!(b, inner_c, c_p, i_ba)
    f_b  = _forall_intro!(b, inner_b, b_p, f_c)
    f_a  = _forall_intro!(b, target, a_p, f_b)

    cert = _finish(b, f_a)
    prems = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        _premise_for(mon.semigroup.associativity),
        _premise_for(mon.identity_constant),
        _premise_for(mon.left_identity),
        _premise_for(mon.right_identity),
        AdmissionAssumptionPremise(algebra_carrier(mon).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(mon).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
