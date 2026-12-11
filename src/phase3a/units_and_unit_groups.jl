# Algebra Phase 3A — Units, Two-Sided Inverses, KernelChecked Unit Theorems,
# Formal ST0 Unit Carrier Construction & Effective Unit Groups.

# ---------------------------------------------------------------------------
# 1. Representative KernelChecked Unit Theorems (U1, U2, U5, U7, U8)
# ---------------------------------------------------------------------------

"""
    one_is_unit_formula(UR::UnitalRing)

Formula (U1): `∀x∈R, Unit(1(x))`.
"""
function one_is_unit_formula(UR::UnitalRing)
    S = algebra_carrier(UR).symbol
    o = one_sym(UR)
    return forall_in(S) do x, ctx_x
        is_unit_formula(UR, apply_term(o, x; context=ctx_x); context=ctx_x)
    end
end

"""
    prove_one_is_unit(theory::TheorySnapshot, ur::UnitalRing; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof (U1) that `1` is a two-sided unit in any `UnitalRing`,
witnessed by `1` itself using `identity_constant` and `left_identity`.
"""
function prove_one_is_unit(theory::TheorySnapshot, ur::UnitalRing;
        key::String = "$(operation_key(multiplicative_operation(ur))).one_is_unit",
        name::String = "UnitalRing multiplicative identity 1 is a unit (U1)")
    _verify_unital_ring_in_theory(theory, ur, "prove_one_is_unit")
    mul_op = multiplicative_operation(ur)
    S_car = algebra_carrier(ur)
    S = S_car.symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(ur)
    mm = ur.multiplicative_monoid

    target = one_is_unit_formula(ur)
    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
        TopLevelAxiomPremise(declaration_ref(mm.identity_constant)),
        TopLevelAxiomPremise(declaration_ref(mm.left_identity)),
    )

    b = _CertBuilder()
    xv = ParameterTerm("u1_x", ObjectKind)
    pv = ParameterTerm("u1_p", ObjectKind)
    qv = ParameterTerm("u1_q", ObjectKind)
    ctx_x = FormationContext(membership_formula(xv, S))
    ctx_xpq = FormationContext(membership_formula(xv, S), membership_formula(pv, P), membership_formula(qv, P))

    ox = apply_term(o, xv; context=ctx_x)
    ox_xpq = apply_term(o, xv; context=ctx_xpq)
    o_ox = apply_term(o, ox_xpq; context=ctx_xpq)
    p1 = apply_term(m1, pv; context=ctx_xpq); p2 = apply_term(m2, pv; context=ctx_xpq); mp = apply_term(mul, pv; context=ctx_xpq)
    q1 = apply_term(m1, qv; context=ctx_xpq); q2 = apply_term(m2, qv; context=ctx_xpq); mq = apply_term(mul, qv; context=ctx_xpq)

    # prems: 1=sym, 2=trans, 3=id_const, 4=left_id
    # hyps: 5=x∈S, 6=p∈P, 7=q∈P
    # Helper: given ant = (a1 = 1(x) ∧ a2 = 1(x)) at hyp 8, prove mul(w) = 1(1(x))
    function _prove_branch(wv, w1, w2, mw)
        ant = and_formula(
            element_equality_formula(S, w1, ox_xpq; formation_context=ctx_xpq),
            element_equality_formula(S, w2, ox_xpq; formation_context=ctx_xpq))
        h_ant = _hyp!(b, 8)
        h_w1 = _and_l!(b, h_ant)
        h_w2 = _and_r!(b, h_ant)
        # 1(x) = 1(w2) by id_const(x, w2)
        h_ox_ow2 = _fa_e!(b, _fa_e!(b, _hyp!(b, 3), xv), w2)
        # w1 = 1(w2) by trans
        h_w1_ow2 = _eq_trans!(b, _hyp!(b, 2), w1, ox_xpq, apply_term(o, w2; context=ctx_xpq), h_w1, h_ox_ow2)
        # mul(w) = w2 by left_id(w)
        h_mw_w2 = _imp_e!(b, _fa_e!(b, _hyp!(b, 4), wv), h_w1_ow2)
        # 1(x) = 1(1(x)) by id_const(x, 1(x))
        h_ox_oox = _fa_e!(b, _fa_e!(b, _hyp!(b, 3), xv), ox_xpq)
        # mul(w) = 1(x) = 1(1(x))
        h_mw_ox = _eq_trans!(b, _hyp!(b, 2), mw, w2, ox_xpq, h_mw_w2, h_w2)
        h_mw_oox = _eq_trans!(b, _hyp!(b, 2), mw, ox_xpq, o_ox, h_mw_ox, h_ox_oox)
        return _imp_i!(b, ant, h_mw_oox)
    end

    h_left = _prove_branch(pv, p1, p2, mp)
    h_right = _prove_branch(qv, q1, q2, mq)
    h_both = _and_i!(b, h_left, h_right)

    fa_x = target
    ex_b = substitute_bound(fa_x.body, xv)
    fa_p = substitute_bound(ex_b.body, ox)
    fa_q = substitute_bound(fa_p.body, pv)

    node = _fa_i!(b, fa_x, xv,
        _ex_i!(b, ex_b, ox,
            _fa_i!(b, fa_p, pv,
                _fa_i!(b, fa_q, qv, h_both))))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end

"""
    unit_inverse_uniqueness_formula(UR::UnitalRing)

Formula (U2): If `b` and `c` are both two-sided inverses of `a`, then `b =_R c`.
`∀a,b,c∈R, (IsInv(a,b) ∧ IsInv(a,c)) ⇒ b =_R c`.
"""
function unit_inverse_uniqueness_formula(UR::UnitalRing)
    mul_op = multiplicative_operation(UR)
    S = algebra_carrier(UR).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(UR)
    function _is_inv(a, inv_a, ctx)
        return forall_in(P; context=ctx) do p, ctx_p
            forall_in(P; context=ctx_p) do q, ctx_q
                and_formula(
                    implies_formula(
                        and_formula(
                            element_equality_formula(S, apply_term(m1, p; context=ctx_q), a; formation_context=ctx_q),
                            element_equality_formula(S, apply_term(m2, p; context=ctx_q), inv_a; formation_context=ctx_q)),
                        element_equality_formula(S, apply_term(mul, p; context=ctx_q), apply_term(o, a; context=ctx_q); formation_context=ctx_q)),
                    implies_formula(
                        and_formula(
                            element_equality_formula(S, apply_term(m1, q; context=ctx_q), inv_a; formation_context=ctx_q),
                            element_equality_formula(S, apply_term(m2, q; context=ctx_q), a; formation_context=ctx_q)),
                        element_equality_formula(S, apply_term(mul, q; context=ctx_q), apply_term(o, a; context=ctx_q); formation_context=ctx_q)))
            end
        end
    end
    return forall_in(S) do a, ctx_a
        forall_in(S; context=ctx_a) do b, ctx_ab
            forall_in(S; context=ctx_ab) do c, ctx_abc
                implies_formula(
                    and_formula(_is_inv(a, b, ctx_abc), _is_inv(a, c, ctx_abc)),
                    element_equality_formula(S, b, c; formation_context=ctx_abc))
            end
        end
    end
end

"""
    prove_unit_inverse_uniqueness(theory::TheorySnapshot, ur::UnitalRing; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof (U2) that two-sided multiplicative inverses of a unit are unique up to `=_R`:
`b = b·1 = b·(a·c) = (b·a)·c = 1·c = c`.
"""
function prove_unit_inverse_uniqueness(theory::TheorySnapshot, ur::UnitalRing;
        key::String = "$(operation_key(multiplicative_operation(ur))).unit_inverse_uniqueness",
        name::String = "UnitalRing unit inverse uniqueness (U2)")
    _verify_unital_ring_in_theory(theory, ur, "prove_unit_inverse_uniqueness")
    mul_op = multiplicative_operation(ur)
    S_car = algebra_carrier(ur)
    S = S_car.symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(ur)
    mm = ur.multiplicative_monoid

    target = unit_inverse_uniqueness_formula(ur)
    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(mm.semigroup.associativity)),
        TopLevelAxiomPremise(declaration_ref(mm.left_identity)),
        TopLevelAxiomPremise(declaration_ref(mm.right_identity)),
        TopLevelAxiomPremise(declaration_ref(mm.identity_constant)),
    )

    bt = _CertBuilder()
    av = ParameterTerm("u2_a", ObjectKind)
    bv = ParameterTerm("u2_b", ObjectKind)
    cv = ParameterTerm("u2_c", ObjectKind)
    p_ba = ParameterTerm("u2_pba", ObjectKind)   # (b, a)
    p_ac = ParameterTerm("u2_pac", ObjectKind)   # (a, c)
    p_l  = ParameterTerm("u2_pl", ObjectKind)    # (mul(p_ba), c)
    p_r  = ParameterTerm("u2_pr", ObjectKind)    # (b, mul(p_ac))

    ctx_abc = FormationContext(membership_formula(av, S), membership_formula(bv, S), membership_formula(cv, S))
    ctx_all = FormationContext(
        membership_formula(av, S), membership_formula(bv, S), membership_formula(cv, S),
        membership_formula(p_ba, P), membership_formula(p_ac, P),
        membership_formula(p_l, P), membership_formula(p_r, P))

    # prems: 1=sym, 2=trans, 3=pair_exists, 4=assoc, 5=left_id, 6=right_id, 7=id_const
    # hyps: 8=a∈S, 9=b∈S, 10=c∈S, 11=ant (IsInv(a,b) ∧ IsInv(a,c))
    # ExistsElim(p_ba): 12=p_ba∈P, 13=(m1(p_ba)=b ∧ m2(p_ba)=a)
    # ExistsElim(p_ac): 14=p_ac∈P, 15=(m1(p_ac)=a ∧ m2(p_ac)=c)
    # ExistsElim(p_l):  16=p_l∈P,  17=(m1(p_l)=mul(p_ba) ∧ m2(p_l)=c)
    # ExistsElim(p_r):  18=p_r∈P,  19=(m1(p_r)=b ∧ m2(p_r)=mul(p_ac))
    m_ba = apply_term(mul, p_ba; context=ctx_all)
    m_ac = apply_term(mul, p_ac; context=ctx_all)
    m_l  = apply_term(mul, p_l; context=ctx_all)
    m_r  = apply_term(mul, p_r; context=ctx_all)
    oa   = apply_term(o, av; context=ctx_all)
    ob   = apply_term(o, bv; context=ctx_all)
    oc   = apply_term(o, cv; context=ctx_all)

    h_inv_b = _and_l!(bt, _hyp!(bt, 11))
    h_inv_c = _and_r!(bt, _hyp!(bt, 11))

    # mul(p_ba) = 1(a) from IsInv(a,b) right branch
    h_mba_oa = _imp_e!(bt, _and_r!(bt, _fa_e!(bt, _fa_e!(bt, h_inv_b, p_ba), p_ba)), _hyp!(bt, 13))
    # mul(p_ac) = 1(a) from IsInv(a,c) left branch
    h_mac_oa = _imp_e!(bt, _and_l!(bt, _fa_e!(bt, _fa_e!(bt, h_inv_c, p_ac), p_ac)), _hyp!(bt, 15))

    # m2(p_r) = mul(p_ac) = 1(a) = 1(m1(p_r)) => mul(p_r) = m1(p_r) = b
    m1_pr = apply_term(m1, p_r; context=ctx_all); m2_pr = apply_term(m2, p_r; context=ctx_all)
    o_m1pr = apply_term(o, m1_pr; context=ctx_all)
    h_m2pr_oa = _eq_trans!(bt, _hyp!(bt, 2), m2_pr, m_ac, oa, _and_r!(bt, _hyp!(bt, 19)), h_mac_oa)
    h_m2pr_om1pr = _eq_trans!(bt, _hyp!(bt, 2), m2_pr, oa, o_m1pr, h_m2pr_oa, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 7), av), m1_pr))
    h_mr_m1pr = _imp_e!(bt, _fa_e!(bt, _hyp!(bt, 6), p_r), h_m2pr_om1pr)
    h_mr_b = _eq_trans!(bt, _hyp!(bt, 2), m_r, m1_pr, bv, h_mr_m1pr, _and_l!(bt, _hyp!(bt, 19)))

    # m1(p_l) = mul(p_ba) = 1(a) = 1(m2(p_l)) => mul(p_l) = m2(p_l) = c
    m1_pl = apply_term(m1, p_l; context=ctx_all); m2_pl = apply_term(m2, p_l; context=ctx_all)
    o_m2pl = apply_term(o, m2_pl; context=ctx_all)
    h_m1pl_oa = _eq_trans!(bt, _hyp!(bt, 2), m1_pl, m_ba, oa, _and_l!(bt, _hyp!(bt, 17)), h_mba_oa)
    h_m1pl_om2pl = _eq_trans!(bt, _hyp!(bt, 2), m1_pl, oa, o_m2pl, h_m1pl_oa, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 7), av), m2_pl))
    h_ml_m2pl = _imp_e!(bt, _fa_e!(bt, _hyp!(bt, 5), p_l), h_m1pl_om2pl)
    h_ml_c = _eq_trans!(bt, _hyp!(bt, 2), m_l, m2_pl, cv, h_ml_m2pl, _and_r!(bt, _hyp!(bt, 17)))

    # Associativity: (p_ba, p_ac, p_l, p_r) => mul(p_l) = mul(p_r)
    h_m2ba_m1ac = _eq_trans!(bt, _hyp!(bt, 2),
        apply_term(m2, p_ba; context=ctx_all), av, apply_term(m1, p_ac; context=ctx_all),
        _and_r!(bt, _hyp!(bt, 13)),
        _eq_sym!(bt, _hyp!(bt, 1), apply_term(m1, p_ac; context=ctx_all), av, _and_l!(bt, _hyp!(bt, 15))))
    h_m2pl_m2ac = _eq_trans!(bt, _hyp!(bt, 2),
        m2_pl, cv, apply_term(m2, p_ac; context=ctx_all),
        _and_r!(bt, _hyp!(bt, 17)),
        _eq_sym!(bt, _hyp!(bt, 1), apply_term(m2, p_ac; context=ctx_all), cv, _and_r!(bt, _hyp!(bt, 15))))
    h_m1pr_m1ba = _eq_trans!(bt, _hyp!(bt, 2),
        m1_pr, bv, apply_term(m1, p_ba; context=ctx_all),
        _and_l!(bt, _hyp!(bt, 19)),
        _eq_sym!(bt, _hyp!(bt, 1), apply_term(m1, p_ba; context=ctx_all), bv, _and_l!(bt, _hyp!(bt, 13))))
    h_assoc_ant = _and_i!(bt,
        _and_i!(bt, h_m2ba_m1ac, _and_l!(bt, _hyp!(bt, 17))),
        _and_i!(bt, h_m2pl_m2ac, _and_i!(bt, h_m1pr_m1ba, _and_r!(bt, _hyp!(bt, 19)))))
    h_ml_mr = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), p_ba), p_ac), p_l), p_r), h_assoc_ant)

    # b = mul(p_r) = mul(p_l) = c
    h_b_c = _eq_chain!(bt, _hyp!(bt, 2), _hyp!(bt, 1), [
        (bv, m_r, :sym, h_mr_b),
        (m_r, m_l, :sym, h_ml_mr),
        (m_l, cv, h_ml_c),
    ])

    h_ex_ba = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 3), bv), av)
    h_ex_ac = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 3), av), cv)
    h_ex_l  = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 3), m_ba), cv)
    h_ex_r  = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 3), bv), m_ac)

    fa_a = target
    fa_b = substitute_bound(fa_a.body, av)
    fa_c = substitute_bound(fa_b.body, bv)
    imp_f = substitute_bound(fa_c.body, cv)

    node = _fa_i!(bt, fa_a, av,
        _fa_i!(bt, fa_b, bv,
            _fa_i!(bt, fa_c, cv,
                _imp_i!(bt, imp_f.antecedent,
                    _ex_e!(bt, h_ex_ba, p_ba,
                        _ex_e!(bt, h_ex_ac, p_ac,
                            _ex_e!(bt, h_ex_l, p_l,
                                _ex_e!(bt, h_ex_r, p_r, h_b_c))))))))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    prove_unit_predicate_compatibility(theory::TheorySnapshot, ur::UnitalRing; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that `Unit(x)` respects setoid equality on `R`:
`∀x,y∈R, (Unit(x) ∧ x =_R y) ⇒ Unit(y)`.
Required to form the formal unit group carrier `R× = {x ∈ R : Unit(x)}` via ST0 bounded separation.
"""
function prove_unit_predicate_compatibility(theory::TheorySnapshot, ur::UnitalRing;
        key::String = "st0.unit_compat.$(operation_key(multiplicative_operation(ur)))",
        name::String = "Unit predicate setoid compatibility")
    _verify_unital_ring_in_theory(theory, ur, "prove_unit_predicate_compatibility")
    mul_op = multiplicative_operation(ur)
    S_car = algebra_carrier(ur)
    S = S_car.symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(ur)
    mm = ur.multiplicative_monoid

    target = forall_in(S) do x, ctx_x
        forall_in(S; context=ctx_x) do y, ctx_xy
            implies_formula(
                and_formula(
                    is_unit_formula(ur, x; context=ctx_xy),
                    element_equality_formula(S, x, y; formation_context=ctx_xy)),
                is_unit_formula(ur, y; context=ctx_xy))
        end
    end

    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
        TopLevelAxiomPremise(declaration_ref(mm.identity_constant)),
    )

    bt = _CertBuilder()
    xv = ParameterTerm("upc_x", ObjectKind)
    yv = ParameterTerm("upc_y", ObjectKind)
    bv = ParameterTerm("upc_b", ObjectKind)
    pv = ParameterTerm("upc_p", ObjectKind)
    qv = ParameterTerm("upc_q", ObjectKind)
    ctx_xy = FormationContext(membership_formula(xv, S), membership_formula(yv, S))
    ctx_all = FormationContext(
        membership_formula(xv, S), membership_formula(yv, S),
        membership_formula(bv, S), membership_formula(pv, P), membership_formula(qv, P))

    # prems: 1=sym, 2=trans, 3=id_const
    # hyps: 4=x∈S, 5=y∈S, 6=(Unit(x) ∧ x=y)
    # ExistsElim(b): 7=b∈S, 8=∀p,q∈P, ... (for x, b)
    # ∀p, ∀q: 9=p∈P, 10=q∈P
    # branch ant: 11
    h_unit_x = _and_l!(bt, _hyp!(bt, 6))
    h_x_y    = _and_r!(bt, _hyp!(bt, 6))
    h_y_x    = _eq_sym!(bt, _hyp!(bt, 1), xv, yv, h_x_y)
    ox = apply_term(o, xv; context=ctx_all); oy = apply_term(o, yv; context=ctx_all)
    h_ox_oy = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 3), xv), yv)

    p1 = apply_term(m1, pv; context=ctx_all); p2 = apply_term(m2, pv; context=ctx_all); mp = apply_term(mul, pv; context=ctx_all)
    q1 = apply_term(m1, qv; context=ctx_all); q2 = apply_term(m2, qv; context=ctx_all); mq = apply_term(mul, qv; context=ctx_all)

    h_pq_x = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 8), pv), qv)

    # Left branch: (m1(p)=y ∧ m2(p)=b) ⇒ mul(p)=1(y)
    ant_l = and_formula(
        element_equality_formula(S, p1, yv; formation_context=ctx_all),
        element_equality_formula(S, p2, bv; formation_context=ctx_all))
    h_p1_x = _eq_trans!(bt, _hyp!(bt, 2), p1, yv, xv, _and_l!(bt, _hyp!(bt, 11)), h_y_x)
    h_mp_ox = _imp_e!(bt, _and_l!(bt, h_pq_x), _and_i!(bt, h_p1_x, _and_r!(bt, _hyp!(bt, 11))))
    h_mp_oy = _eq_trans!(bt, _hyp!(bt, 2), mp, ox, oy, h_mp_ox, h_ox_oy)
    h_branch_l = _imp_i!(bt, ant_l, h_mp_oy)

    # Right branch: (m1(q)=b ∧ m2(q)=y) ⇒ mul(q)=1(y)
    ant_r = and_formula(
        element_equality_formula(S, q1, bv; formation_context=ctx_all),
        element_equality_formula(S, q2, yv; formation_context=ctx_all))
    h_q2_x = _eq_trans!(bt, _hyp!(bt, 2), q2, yv, xv, _and_r!(bt, _hyp!(bt, 11)), h_y_x)
    h_mq_ox = _imp_e!(bt, _and_r!(bt, h_pq_x), _and_i!(bt, _and_l!(bt, _hyp!(bt, 11)), h_q2_x))
    h_mq_oy = _eq_trans!(bt, _hyp!(bt, 2), mq, ox, oy, h_mq_ox, h_ox_oy)
    h_branch_r = _imp_i!(bt, ant_r, h_mq_oy)

    fa_x = target
    fa_y = substitute_bound(fa_x.body, xv)
    imp_f = substitute_bound(fa_y.body, yv)
    ex_b_y = imp_f.consequent
    fa_p_y = substitute_bound(ex_b_y.body, bv)
    fa_q_y = substitute_bound(fa_p_y.body, pv)

    node = _fa_i!(bt, fa_x, xv,
        _fa_i!(bt, fa_y, yv,
            _imp_i!(bt, imp_f.antecedent,
                _ex_e!(bt, h_unit_x, bv,
                    _ex_i!(bt, ex_b_y, bv,
                        _fa_i!(bt, fa_p_y, pv,
                            _fa_i!(bt, fa_q_y, qv,
                                _and_i!(bt, h_branch_l, h_branch_r))))))))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    construct_formal_unit_carrier(theory::TheorySnapshot, ur::UnitalRing;
        key, name) -> (TheorySnapshot, AlgebraicCarrier, SubcarrierInclusion, Theorem)

Construct the formal unit group carrier `R× = {a ∈ R : Unit(a)}` via ST0 bounded
separation (`construct_bounded_separation_subcarrier`), using the KernelChecked
compatibility theorem `prove_unit_predicate_compatibility`.
"""
function construct_formal_unit_carrier(theory::TheorySnapshot, ur::UnitalRing;
        key::String = "st0.units.$(algebra_carrier(ur).decl.semantic_key)",
        name::String = "UnitCarrier($(algebra_carrier(ur).decl.display_name))")
    t1, compat_thm = prove_unit_predicate_compatibility(theory, ur)
    R_car = algebra_carrier(ur)
    pred_fn = (x, ctx) -> is_unit_formula(ur, x; context=ctx)
    t2, u_car, u_inc = construct_bounded_separation_subcarrier(t1, R_car, pred_fn, compat_thm, key, name)
    return t2, u_car, u_inc, compat_thm
end

# ---------------------------------------------------------------------------
# 2. Effective Units & Unit Group Construction (Finite & General)
# ---------------------------------------------------------------------------

"""
    UnitWitness

Result of checking whether an element `a` of a unital ring is a left unit,
right unit, or two-sided unit. Never conflates one-sided with two-sided inverses.
"""
struct UnitWitness
    element::Any
    status::Symbol                # :UNIT, :LEFT_UNIT_ONLY, :RIGHT_UNIT_ONLY, :NOT_UNIT, :UNKNOWN
    is_left_unit::Union{Bool, Nothing}
    is_right_unit::Union{Bool, Nothing}
    is_two_sided_unit::Union{Bool, Nothing}
    left_inverse::Any
    right_inverse::Any
    two_sided_inverse::Any
    evidence::RingPropertyEvidence
end

"""
    check_unit(b::RingRoleBindings, a; budget::Int=100_000) -> UnitWitness

Check whether `a` is a left unit (`∃l, l·a = 1`), right unit (`∃r, a·r = 1`),
and/or two-sided unit (`∃u, a·u = 1 ∧ u·a = 1`) in `b`.
"""
function check_unit(b::RingRoleBindings, a; budget::Int = 100_000)::UnitWitness
    b.carrier.is_valid_element(a) ||
        throw(ArgumentError("Element $(repr(a)) is not valid in carrier $(b.carrier.carrier.decl.semantic_key)"))
    if !b.has_one
        ev = RingPropertyEvidence(:unit, :UNSUPPORTED, :unknown,
            "non-unital ring $(b.ring_name)", nothing,
            "Ring has no multiplicative identity; units are undefined.", b.fingerprint)
        return UnitWitness(a, :UNKNOWN, nothing, nothing, nothing, nothing, nothing, nothing, ev)
    end
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:unit, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Cannot exhaustively search for inverses without complete finite enumeration and decidable equality.", b.fingerprint)
        return UnitWitness(a, :UNKNOWN, nothing, nothing, nothing, nothing, nothing, nothing, ev)
    end

    left_inv = nothing
    right_inv = nothing
    two_sided_inv = nothing
    has_left = false
    has_right = false
    has_two = false
    saw_unknown = false
    steps = 0

    for x in b.carrier.elements
        steps += 1
        if steps > budget
            ev = RingPropertyEvidence(:unit, :BUDGET_EXHAUSTED, :finite_sample,
                "budget=$(budget) in $(b.ring_name)", nothing,
                "Search budget exhausted before checking all elements.", b.fingerprint)
            return UnitWitness(a, :UNKNOWN, nothing, nothing, nothing, left_inv, right_inv, two_sided_inv, ev)
        end
        eq_r = _r_eq(b, _r_mul(b, a, x), b.one_val)
        eq_l = _r_eq(b, _r_mul(b, x, a), b.one_val)
        if eq_r == :UNKNOWN || eq_l == :UNKNOWN
            saw_unknown = true
        end
        if eq_r == :EQUAL && !has_right
            has_right = true
            right_inv = x
        end
        if eq_l == :EQUAL && !has_left
            has_left = true
            left_inv = x
        end
        if eq_r == :EQUAL && eq_l == :EQUAL && !has_two
            has_two = true
            two_sided_inv = x
        end
    end

    n = length(b.carrier.elements)
    if has_two
        ev = RingPropertyEvidence(:unit, :VERIFIED, :finite_model_verified,
            "complete finite carrier (n=$(n)) of $(b.ring_name)",
            (element = a, inverse = two_sided_inv),
            "Verified a·u = 1 and u·a = 1 for u = $(repr(two_sided_inv)).", b.fingerprint)
        return UnitWitness(a, :UNIT, true, true, true, left_inv, right_inv, two_sided_inv, ev)
    elseif saw_unknown
        ev = RingPropertyEvidence(:unit, :UNKNOWN, :finite_sample,
            "carrier (n=$(n)) with undecided equality", nothing,
            "Equality decider returned :UNKNOWN during inverse search.", b.fingerprint)
        return UnitWitness(a, :UNKNOWN, has_left ? true : nothing, has_right ? true : nothing, nothing,
            left_inv, right_inv, nothing, ev)
    elseif has_left && !has_right
        ev = RingPropertyEvidence(:unit, :REFUTED, :finite_model_verified,
            "complete finite carrier (n=$(n)) of $(b.ring_name)",
            (element = a, left_inverse = left_inv),
            "Element has a left inverse $(repr(left_inv)) but no right inverse; NOT a two-sided unit.", b.fingerprint)
        return UnitWitness(a, :LEFT_UNIT_ONLY, true, false, false, left_inv, nothing, nothing, ev)
    elseif has_right && !has_left
        ev = RingPropertyEvidence(:unit, :REFUTED, :finite_model_verified,
            "complete finite carrier (n=$(n)) of $(b.ring_name)",
            (element = a, right_inverse = right_inv),
            "Element has a right inverse $(repr(right_inv)) but no left inverse; NOT a two-sided unit.", b.fingerprint)
        return UnitWitness(a, :RIGHT_UNIT_ONLY, false, true, false, nothing, right_inv, nothing, ev)
    else
        ev = RingPropertyEvidence(:unit, :REFUTED, :finite_model_verified,
            "complete finite carrier (n=$(n)) of $(b.ring_name)",
            (element = a,),
            "Exhaustive check over all $(n) elements found no two-sided multiplicative inverse.", b.fingerprint)
        return UnitWitness(a, :NOT_UNIT, has_left, has_right, false, left_inv, right_inv, nothing, ev)
    end
end

"""
    EffectiveUnitGroup

Effective representation of the unit group `R×` of a finite unital ring `R`,
constructed purely from the ring's multiplication and equality decider.
"""
struct EffectiveUnitGroup
    bindings::RingRoleBindings
    elements::Vector{Any}
    inverses::Vector{Any}        # inverses[i] is the verified two-sided inverse of elements[i]
    identity::Any
    order::Int
    status::Symbol               # :VERIFIED, :UNKNOWN, :UNSUPPORTED, :BUDGET_EXHAUSTED
    evidence::RingPropertyEvidence
end

"""
    construct_unit_group(b::RingRoleBindings; budget::Int=100_000) -> EffectiveUnitGroup

Construct the unit group `R× = {a ∈ R : ∃u ∈ R, a·u = u·a = 1}` for a finite unital ring.
"""
function construct_unit_group(b::RingRoleBindings; budget::Int = 100_000)::EffectiveUnitGroup
    if !b.has_one
        ev = RingPropertyEvidence(:unit_group, :UNSUPPORTED, :unknown,
            "non-unital ring $(b.ring_name)", nothing,
            "Cannot construct unit group for a non-unital ring.", b.fingerprint)
        return EffectiveUnitGroup(b, Any[], Any[], nothing, 0, :UNSUPPORTED, ev)
    end
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:unit_group, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Unit group enumeration requires complete finite enumeration and decidable equality.", b.fingerprint)
        return EffectiveUnitGroup(b, Any[], Any[], b.one_val, 0, :UNKNOWN, ev)
    end

    units = Any[]
    invs = Any[]
    n = length(b.carrier.elements)
    per_elem_budget = max(1, div(budget, max(1, n)))

    for a in b.carrier.elements
        w = check_unit(b, a; budget=per_elem_budget)
        if w.status == :UNKNOWN
            ev = RingPropertyEvidence(:unit_group, :UNKNOWN, :finite_sample,
                "partial search in $(b.ring_name)", nothing,
                "Unit check was inconclusive for element $(repr(a)).", b.fingerprint)
            return EffectiveUnitGroup(b, Any[], Any[], b.one_val, 0, :UNKNOWN, ev)
        elseif w.status == :UNIT
            # Deduplicate up to carrier setoid equality
            already = any(u -> _r_eq(b, u, a) == :EQUAL, units)
            if !already
                push!(units, a)
                push!(invs, w.two_sided_inverse)
            end
        end
    end

    ev = RingPropertyEvidence(:unit_group, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(n)) of $(b.ring_name)",
        (order = length(units), elements = copy(units)),
        "Enumerated all $(length(units)) two-sided units of $(b.ring_name).", b.fingerprint)
    return EffectiveUnitGroup(b, units, invs, b.one_val, length(units), :VERIFIED, ev)
end

"""
    verify_unit_group(ug::EffectiveUnitGroup) -> RingPropertyEvidence

Independently verify that `ug` satisfies all group axioms (identity membership,
multiplicative closure, two-sided inverses in `ug`, associativity).
"""
function verify_unit_group(ug::EffectiveUnitGroup)::RingPropertyEvidence
    b = ug.bindings
    if ug.status != :VERIFIED
        return RingPropertyEvidence(:unit_group_axioms, :UNKNOWN, :unknown,
            "unverified unit group", nothing,
            "Unit group construction did not succeed (status=$(ug.status)).", b.fingerprint)
    end
    elems = ug.elements
    invs = ug.inverses
    k = length(elems)
    in_units(x) = any(u -> _r_eq(b, u, x) == :EQUAL, elems)

    # 1. Identity in R×
    if !in_units(ug.identity)
        return RingPropertyEvidence(:unit_group_axioms, :REFUTED, :finite_model_verified,
            "unit group of $(b.ring_name)", ug.identity,
            "Multiplicative identity is not in the unit group.", b.fingerprint)
    end
    # 2. Each element's inverse is in R× and satisfies a·a⁻¹ = a⁻¹·a = 1
    for i in 1:k
        a, ai = elems[i], invs[i]
        if !in_units(ai) ||
           _r_eq(b, _r_mul(b, a, ai), ug.identity) != :EQUAL ||
           _r_eq(b, _r_mul(b, ai, a), ug.identity) != :EQUAL
            return RingPropertyEvidence(:unit_group_axioms, :REFUTED, :finite_model_verified,
                "unit group of $(b.ring_name)", (a, ai),
                "Inverse check failed for $(repr(a)) with inverse $(repr(ai)).", b.fingerprint)
        end
    end
    # 3. Closure under multiplication
    for a in elems, c in elems
        prod = _r_mul(b, a, c)
        if !in_units(prod)
            return RingPropertyEvidence(:unit_group_axioms, :REFUTED, :finite_model_verified,
                "unit group of $(b.ring_name)", (a, c, prod),
                "Unit group is not closed under multiplication: $(repr(a))·$(repr(c)) = $(repr(prod)).", b.fingerprint)
        end
    end
    # 4. Associativity on R×
    for x in elems, y in elems, z in elems
        lhs = _r_mul(b, _r_mul(b, x, y), z)
        rhs = _r_mul(b, x, _r_mul(b, y, z))
        if _r_eq(b, lhs, rhs) != :EQUAL
            return RingPropertyEvidence(:unit_group_axioms, :REFUTED, :finite_model_verified,
                "unit group of $(b.ring_name)", (x, y, z),
                "Associativity failed on ($(repr(x)), $(repr(y)), $(repr(z))).", b.fingerprint)
        end
    end
    return RingPropertyEvidence(:unit_group_axioms, :VERIFIED, :finite_model_verified,
        "complete finite unit group (|R×|=$(k)) of $(b.ring_name)",
        (order = k,),
        "Independently verified identity, closure, two-sided inverses, and associativity on all $(k) units.", b.fingerprint)
end
