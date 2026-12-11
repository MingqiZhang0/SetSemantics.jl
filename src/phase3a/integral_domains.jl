# Algebra Phase 3A — Constructive IntegralDomain, DivisionRing, Field &
# UnitalRingHomomorphism KernelChecked Theorems.

# ---------------------------------------------------------------------------
# 1. Constructive Implication: Disjunctive NZD ⇒ Negated NZD
# ---------------------------------------------------------------------------

"""
    prove_disjunctive_nzd_implies_negated(theory::TheorySnapshot, id::IntegralDomain; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked constructive proof that in any `IntegralDomain` (which carries
`no_zero_divisors_disjunctive_formula`: `ab = 0 ⇒ a = 0 ∨ b = 0`), the negated
form `a ≠ 0 ∧ b ≠ 0 ⇒ ab ≠ 0` (`no_zero_divisors_negated_formula`) holds.
No Excluded Middle or Double Negation Elimination is used.
"""
function prove_disjunctive_nzd_implies_negated(theory::TheorySnapshot, id::IntegralDomain;
        key::String = "$(operation_key(multiplicative_operation(forget_to_ring(id)))).disj_to_neg_nzd",
        name::String = "IntegralDomain disjunctive NZD implies negated NZD")
    _verify_commutative_ring_in_theory(theory, id.commutative_ring, "prove_disjunctive_nzd_implies_negated")
    r = forget_to_ring(id)
    mul_op = multiplicative_operation(r)
    S = algebra_carrier(r).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(r)

    target = no_zero_divisors_negated_formula(r)
    prems = (TopLevelAxiomPremise(declaration_ref(id.no_zero_divisors)),)

    bt = _CertBuilder()
    pv = ParameterTerm("d2n_p", ObjectKind)
    ctx_p = FormationContext(membership_formula(pv, P))
    p1 = apply_term(m1, pv; context=ctx_p)
    p2 = apply_term(m2, pv; context=ctx_p)
    mp = apply_term(mul, pv; context=ctx_p)
    zp1 = apply_term(z, p1; context=ctx_p)
    zp2 = apply_term(z, p2; context=ctx_p)

    eq_p1_0 = element_equality_formula(S, p1, zp1; formation_context=ctx_p)
    eq_p2_0 = element_equality_formula(S, p2, zp2; formation_context=ctx_p)
    eq_mp_0 = element_equality_formula(S, mp, zp1; formation_context=ctx_p)

    # prems: 1=disj_nzd
    # hyps: 2=p∈P, 3=(¬(p1=0) ∧ ¬(p2=0)), 4=(mul(p)=0)
    h_not_p1 = _and_l!(bt, _hyp!(bt, 3))
    h_not_p2 = _and_r!(bt, _hyp!(bt, 3))
    h_disj = _imp_e!(bt, _fa_e!(bt, _hyp!(bt, 1), pv), _hyp!(bt, 4))
    # OrElim on (p1=0 ∨ p2=0):
    # left branch: hyp 5 is p1=0 => ¬(p1=0) applied to p1=0 gives ⊥
    h_bot_l = _imp_e!(bt, h_not_p1, _hyp!(bt, 5))
    # right branch: hyp 5 is p2=0 => ¬(p2=0) applied to p2=0 gives ⊥
    h_bot_r = _imp_e!(bt, h_not_p2, _hyp!(bt, 5))
    h_bot = _emit!(bt, OrElimNode(h_disj, h_bot_l, h_bot_r))
    h_not_mp = _imp_i!(bt, eq_mp_0, h_bot)

    fa_p = target
    imp_f = substitute_bound(fa_p.body, pv)
    node = _fa_i!(bt, fa_p, pv, _imp_i!(bt, imp_f.antecedent, h_not_mp))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

# ---------------------------------------------------------------------------
# 2. DivisionRing Nonzero Right Cancellation (F2)
# ---------------------------------------------------------------------------

"""
    prove_division_ring_nonzero_right_cancellation(theory::TheorySnapshot, dr::DivisionRing; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof (F2) of `a ≠ 0 ∧ x·a = y·a ⇒ x = y` in any `DivisionRing` (and hence any `Field`).
"""
function prove_division_ring_nonzero_right_cancellation(theory::TheorySnapshot, dr::DivisionRing;
        key::String = "$(operation_key(multiplicative_operation(dr.unital_ring))).nonzero_right_cancellation",
        name::String = "DivisionRing nonzero right cancellation (a ≠ 0 ∧ x·a = y·a ⇒ x = y)")
    _verify_division_ring_in_theory(theory, dr, "prove_division_ring_nonzero_right_cancellation")
    ur = dr.unital_ring
    mul_op = multiplicative_operation(ur)
    S_car = algebra_carrier(ur)
    S = S_car.symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(ur)
    mm = ur.multiplicative_monoid

    target = nonzero_right_cancellation_formula(ur.ring)
    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
        AdmissionAssumptionPremise(S_car.refl_ref),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_unique)),
        AdmissionAssumptionPremise(mul_op.op_resp_ref),
        TopLevelAxiomPremise(declaration_ref(mm.semigroup.associativity)),
        TopLevelAxiomPremise(declaration_ref(mm.right_identity)),
        TopLevelAxiomPremise(declaration_ref(mm.identity_constant)),
        TopLevelAxiomPremise(declaration_ref(dr.nonzero_inverses)),
    )

    bt = _CertBuilder()
    pp = ParameterTerm("drrc_p", ObjectKind)
    qp = ParameterTerm("drrc_q", ObjectKind)
    bw = ParameterTerm("drrc_b", ObjectKind)    # inverse of m2(p)
    uw = ParameterTerm("drrc_u", ObjectKind)    # (m2(p), b)
    lp = ParameterTerm("drrc_lp", ObjectKind)   # (mul(p), b)
    rp = ParameterTerm("drrc_rp", ObjectKind)   # (m1(p), mul(u))
    lq = ParameterTerm("drrc_lq", ObjectKind)   # (mul(q), b)
    rq = ParameterTerm("drrc_rq", ObjectKind)   # (m1(q), mul(u))

    ctx_all = FormationContext(
        membership_formula(pp, P), membership_formula(qp, P),
        membership_formula(bw, S), membership_formula(uw, P),
        membership_formula(lp, P), membership_formula(rp, P),
        membership_formula(lq, P), membership_formula(rq, P))

    # prems: 1=sym, 2=trans, 3=refl, 4=pair_ex, 5=pair_uq, 6=mul_resp, 7=assoc, 8=right_id, 9=id_const, 10=nz_inv
    # hyps: 11=p∈P, 12=q∈P, 13=(m2(p)≠0 ∧ (m2(p)=m2(q) ∧ mul(p)=mul(q)))
    # Ex(b): 14=b∈S, 15=IsInv(m2(p), b)
    # Ex(u): 16=u∈P, 17=(m1(u)=m2(p) ∧ m2(u)=b)
    # Ex(lp): 18=lp∈P, 19=(m1(lp)=mul(p) ∧ m2(lp)=b)
    # Ex(rp): 20=rp∈P, 21=(m1(rp)=m1(p) ∧ m2(rp)=mul(u))
    # Ex(lq): 22=lq∈P, 23=(m1(lq)=mul(q) ∧ m2(lq)=b)
    # Ex(rq): 24=rq∈P, 25=(m1(rq)=m1(q) ∧ m2(rq)=mul(u))
    p1 = apply_term(m1, pp; context=ctx_all); p2 = apply_term(m2, pp; context=ctx_all); mp = apply_term(mul, pp; context=ctx_all)
    q1 = apply_term(m1, qp; context=ctx_all); q2 = apply_term(m2, qp; context=ctx_all); mq = apply_term(mul, qp; context=ctx_all)
    mu = apply_term(mul, uw; context=ctx_all)
    mlp = apply_term(mul, lp; context=ctx_all); mrp = apply_term(mul, rp; context=ctx_all)
    mlq = apply_term(mul, lq; context=ctx_all); mrq = apply_term(mul, rq; context=ctx_all)

    h_p2_nz = _and_l!(bt, _hyp!(bt, 13))
    h_p2_q2 = _and_l!(bt, _and_r!(bt, _hyp!(bt, 13)))
    h_mp_mq = _and_r!(bt, _and_r!(bt, _hyp!(bt, 13)))

    # mul(u) = 1(p2) from IsInv(p2, b) left branch
    h_mu_op2 = _imp_e!(bt, _and_l!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 15), uw), uw)), _hyp!(bt, 17))

    # mul(rp) = p1 by right_id(rp)
    rp1 = apply_term(m1, rp; context=ctx_all); rp2 = apply_term(m2, rp; context=ctx_all)
    op2 = apply_term(o, p2; context=ctx_all)
    h_rp2_op2 = _eq_trans!(bt, _hyp!(bt, 2), rp2, mu, op2, _and_r!(bt, _hyp!(bt, 21)), h_mu_op2)
    h_rp2_orp1 = _eq_trans!(bt, _hyp!(bt, 2), rp2, op2, apply_term(o, rp1; context=ctx_all), h_rp2_op2, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 9), p2), rp1))
    h_mrp_p1 = _eq_trans!(bt, _hyp!(bt, 2), mrp, rp1, p1, _imp_e!(bt, _fa_e!(bt, _hyp!(bt, 8), rp), h_rp2_orp1), _and_l!(bt, _hyp!(bt, 21)))

    # mul(rq) = q1 by right_id(rq)
    rq1 = apply_term(m1, rq; context=ctx_all); rq2 = apply_term(m2, rq; context=ctx_all)
    h_rq2_op2 = _eq_trans!(bt, _hyp!(bt, 2), rq2, mu, op2, _and_r!(bt, _hyp!(bt, 25)), h_mu_op2)
    h_rq2_orq1 = _eq_trans!(bt, _hyp!(bt, 2), rq2, op2, apply_term(o, rq1; context=ctx_all), h_rq2_op2, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 9), p2), rq1))
    h_mrq_q1 = _eq_trans!(bt, _hyp!(bt, 2), mrq, rq1, q1, _imp_e!(bt, _fa_e!(bt, _hyp!(bt, 8), rq), h_rq2_orq1), _and_l!(bt, _hyp!(bt, 25)))

    # Assoc for (p, u, lp, rp): mul(lp) = mul(rp)
    u1 = apply_term(m1, uw; context=ctx_all); u2 = apply_term(m2, uw; context=ctx_all)
    lp1 = apply_term(m1, lp; context=ctx_all); lp2 = apply_term(m2, lp; context=ctx_all)
    h_assoc_p = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 7), pp), uw), lp), rp),
        _and_i!(bt,
            _and_i!(bt, _eq_sym!(bt, _hyp!(bt, 1), u1, p2, _and_l!(bt, _hyp!(bt, 17))), _and_l!(bt, _hyp!(bt, 19))),
            _and_i!(bt,
                _eq_trans!(bt, _hyp!(bt, 2), lp2, bw, u2, _and_r!(bt, _hyp!(bt, 19)), _eq_sym!(bt, _hyp!(bt, 1), u2, bw, _and_r!(bt, _hyp!(bt, 17)))),
                _and_i!(bt, _and_l!(bt, _hyp!(bt, 21)), _and_r!(bt, _hyp!(bt, 21))))))

    # Assoc for (q, u, lq, rq): mul(lq) = mul(rq)
    lq1 = apply_term(m1, lq; context=ctx_all); lq2 = apply_term(m2, lq; context=ctx_all)
    h_q2_u1 = _eq_trans!(bt, _hyp!(bt, 2), q2, p2, u1,
        _eq_sym!(bt, _hyp!(bt, 1), p2, q2, h_p2_q2),
        _eq_sym!(bt, _hyp!(bt, 1), u1, p2, _and_l!(bt, _hyp!(bt, 17))))
    h_assoc_q = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 7), qp), uw), lq), rq),
        _and_i!(bt,
            _and_i!(bt, h_q2_u1, _and_l!(bt, _hyp!(bt, 23))),
            _and_i!(bt,
                _eq_trans!(bt, _hyp!(bt, 2), lq2, bw, u2, _and_r!(bt, _hyp!(bt, 23)), _eq_sym!(bt, _hyp!(bt, 1), u2, bw, _and_r!(bt, _hyp!(bt, 17)))),
                _and_i!(bt, _and_l!(bt, _hyp!(bt, 25)), _and_r!(bt, _hyp!(bt, 25))))))

    # lp = lq by pair_unique, hence mul(lp) = mul(lq)
    h_lp1_lq1 = _eq_chain!(bt, _hyp!(bt, 2), _hyp!(bt, 1), [
        (lp1, mp, _and_l!(bt, _hyp!(bt, 19))),
        (mp, mq, h_mp_mq),
        (mq, lq1, :sym, _and_l!(bt, _hyp!(bt, 23))),
    ])
    h_lp2_lq2 = _eq_trans!(bt, _hyp!(bt, 2), lp2, bw, lq2, _and_r!(bt, _hyp!(bt, 19)), _eq_sym!(bt, _hyp!(bt, 1), lq2, bw, _and_r!(bt, _hyp!(bt, 23))))
    h_lp_lq = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 5), lp), lq), _and_i!(bt, h_lp1_lq1, h_lp2_lq2))
    h_mlp_mlq = _map_resp!(bt, _hyp!(bt, 6), lp, lq, h_lp_lq)

    # p1 = mrp = mlp = mlq = mrq = q1
    h_p1_q1 = _eq_chain!(bt, _hyp!(bt, 2), _hyp!(bt, 1), [
        (p1, mrp, :sym, h_mrp_p1),
        (mrp, mlp, :sym, h_assoc_p),
        (mlp, mlq, h_mlp_mlq),
        (mlq, mrq, h_assoc_q),
        (mrq, q1, h_mrq_q1),
    ])

    h_ex_b = _imp_e!(bt, _fa_e!(bt, _hyp!(bt, 10), p2), h_p2_nz)
    h_ex_u = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), p2), bw)
    h_ex_lp = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), mp), bw)
    h_ex_rp = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), p1), mu)
    h_ex_lq = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), mq), bw)
    h_ex_rq = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), q1), mu)

    fa_p = target
    fa_q = substitute_bound(fa_p.body, pp)
    imp_f = substitute_bound(fa_q.body, qp)

    node = _fa_i!(bt, fa_p, pp,
        _fa_i!(bt, fa_q, qp,
            _imp_i!(bt, imp_f.antecedent,
                _ex_e!(bt, h_ex_b, bw,
                    _ex_e!(bt, h_ex_u, uw,
                        _ex_e!(bt, h_ex_lp, lp,
                            _ex_e!(bt, h_ex_rp, rp,
                                _ex_e!(bt, h_ex_lq, lq,
                                    _ex_e!(bt, h_ex_rq, rq, h_p1_q1)))))))))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

# ---------------------------------------------------------------------------
# 3. UnitalRingHomomorphism Preserves Units
# ---------------------------------------------------------------------------

"""
    unital_hom_preserves_units_formula(uh::UnitalRingHomomorphism)

Formula: `∀a∈R, Unit_R(a) ⇒ Unit_S(f(a))`.
Requires `UnitalRingHomomorphism` (specifically `preserves_one`); does NOT hold
for arbitrary non-unital `RingHomomorphism`.
"""
function unital_hom_preserves_units_formula(uh::UnitalRingHomomorphism)
    SR = algebra_carrier(uh.domain_ring).symbol
    f_sym = uh.ring_hom.additive_hom.map_sym
    return forall_in(SR) do a, ctx_a
        implies_formula(
            is_unit_formula(uh.domain_ring, a; context=ctx_a),
            is_unit_formula(uh.codomain_ring, apply_term(f_sym, a; context=ctx_a); context=ctx_a))
    end
end

"""
    prove_unital_hom_preserves_units(theory::TheorySnapshot, uh::UnitalRingHomomorphism; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that any `UnitalRingHomomorphism` `f : R → S` maps units of `R`
to units of `S`, with witness `f(b)` where `b` is the inverse of `a` in `R`.
"""
function prove_unital_hom_preserves_units(theory::TheorySnapshot, uh::UnitalRingHomomorphism;
        key::String = "hom.preserves_units.$(uh.ring_hom.additive_hom.map_decl.semantic_key)",
        name::String = "UnitalRingHomomorphism preserves units")
    _verify_unital_ring_in_theory(theory, uh.domain_ring, "prove_unital_hom_preserves_units domain")
    _verify_unital_ring_in_theory(theory, uh.codomain_ring, "prove_unital_hom_preserves_units codomain")
    R = uh.domain_ring; S_ring = uh.codomain_ring
    mul_R = multiplicative_operation(R); mul_S = multiplicative_operation(S_ring)
    SR = algebra_carrier(R).symbol; SS = algebra_carrier(S_ring).symbol
    PR = mul_R.presentation.product_carrier.symbol; PS = mul_S.presentation.product_carrier.symbol
    r1 = mul_R.presentation.proj1_sym; r2 = mul_R.presentation.proj2_sym; mr = mul_R.op_sym
    s1 = mul_S.presentation.proj1_sym; s2 = mul_S.presentation.proj2_sym; ms = mul_S.op_sym
    oR = one_sym(R); oS = one_sym(S_ring)
    f_sym = uh.ring_hom.additive_hom.map_sym
    f_resp = uh.ring_hom.additive_hom.map_resp_ref

    target = unital_hom_preserves_units_formula(uh)
    prems = (
        AdmissionAssumptionPremise(algebra_carrier(S_ring).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(S_ring).trans_ref),
        AdmissionAssumptionPremise(f_resp),
        TopLevelAxiomPremise(declaration_ref(mul_R.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(uh.ring_hom.preserves_multiplication)),
        TopLevelAxiomPremise(declaration_ref(uh.preserves_one)),
    )

    bt = _CertBuilder()
    av = ParameterTerm("hpu_a", ObjectKind)
    bv = ParameterTerm("hpu_b", ObjectKind)
    pv = ParameterTerm("hpu_p", ObjectKind)    # in PS
    qv = ParameterTerm("hpu_q", ObjectKind)    # in PS
    u1 = ParameterTerm("hpu_u1", ObjectKind)   # in PR for (a, b)
    u2 = ParameterTerm("hpu_u2", ObjectKind)   # in PR for (b, a)

    ctx_ab = FormationContext(membership_formula(av, SR), membership_formula(bv, SR))
    ctx_pq = FormationContext(membership_formula(av, SR), membership_formula(bv, SR),
        membership_formula(pv, PS), membership_formula(qv, PS))
    ctx_u1 = FormationContext(membership_formula(av, SR), membership_formula(bv, SR),
        membership_formula(pv, PS), membership_formula(qv, PS), membership_formula(u1, PR))
    ctx_u2 = FormationContext(membership_formula(av, SR), membership_formula(bv, SR),
        membership_formula(pv, PS), membership_formula(qv, PS), membership_formula(u2, PR))

    fa = apply_term(f_sym, av; context=ctx_ab)
    fb = apply_term(f_sym, bv; context=ctx_ab)

    # prems: 1=S_sym, 2=S_trans, 3=f_resp, 4=PR_pair_ex, 5=pres_mul, 6=pres_one
    # hyps: 7=a∈SR, 8=Unit_R(a)
    # Ex(b): 9=b∈SR, 10=IsInv_R(a, b)
    # ∀p∈PS, ∀q∈PS: 11=p∈PS, 12=q∈PS
    # Left branch ant: 13=(s1(p)=f(a) ∧ s2(p)=f(b))
    #   Ex(u1∈PR): 14=u1∈PR, 15=(r1(u1)=a ∧ r2(u1)=b)
    fa_u1 = apply_term(f_sym, av; context=ctx_u1)
    fb_u1 = apply_term(f_sym, bv; context=ctx_u1)
    fr1_u1 = apply_term(f_sym, apply_term(r1, u1; context=ctx_u1); context=ctx_u1)
    fr2_u1 = apply_term(f_sym, apply_term(r2, u1; context=ctx_u1); context=ctx_u1)
    sp1_u1 = apply_term(s1, pv; context=ctx_u1); sp2_u1 = apply_term(s2, pv; context=ctx_u1)
    msp_u1 = apply_term(ms, pv; context=ctx_u1)
    fmru1  = apply_term(f_sym, apply_term(mr, u1; context=ctx_u1); context=ctx_u1)
    foRa_u1 = apply_term(f_sym, apply_term(oR, av; context=ctx_u1); context=ctx_u1)
    oSfa_u1 = apply_term(oS, fa_u1; context=ctx_u1)

    h_s1p_fr1 = _eq_trans!(bt, _hyp!(bt, 2), sp1_u1, fa_u1, fr1_u1,
        _and_l!(bt, _hyp!(bt, 13)),
        _eq_sym!(bt, _hyp!(bt, 1), fr1_u1, fa_u1, _map_resp!(bt, _hyp!(bt, 3), apply_term(r1, u1; context=ctx_u1), av, _and_l!(bt, _hyp!(bt, 15)))))
    h_s2p_fr2 = _eq_trans!(bt, _hyp!(bt, 2), sp2_u1, fb_u1, fr2_u1,
        _and_r!(bt, _hyp!(bt, 13)),
        _eq_sym!(bt, _hyp!(bt, 1), fr2_u1, fb_u1, _map_resp!(bt, _hyp!(bt, 3), apply_term(r2, u1; context=ctx_u1), bv, _and_r!(bt, _hyp!(bt, 15)))))
    h_fmru1_msp = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 5), u1), pv),
        _and_i!(bt, h_s1p_fr1, h_s2p_fr2))
    h_mru1_oRa = _imp_e!(bt, _and_l!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 10), u1), u1)), _hyp!(bt, 15))
    h_fmru1_foRa = _map_resp!(bt, _hyp!(bt, 3), apply_term(mr, u1; context=ctx_u1), apply_term(oR, av; context=ctx_u1), h_mru1_oRa)
    h_foRa_oSfa = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 6), av), fa_u1)
    h_msp_oSfa = _eq_chain!(bt, _hyp!(bt, 2), _hyp!(bt, 1), [
        (msp_u1, fmru1, :sym, h_fmru1_msp),
        (fmru1, foRa_u1, h_fmru1_foRa),
        (foRa_u1, oSfa_u1, h_foRa_oSfa),
    ])

    ant_l = and_formula(
        element_equality_formula(SS, apply_term(s1, pv; context=ctx_pq), apply_term(f_sym, av; context=ctx_pq); formation_context=ctx_pq),
        element_equality_formula(SS, apply_term(s2, pv; context=ctx_pq), apply_term(f_sym, bv; context=ctx_pq); formation_context=ctx_pq))
    h_branch_l = _imp_i!(bt, ant_l, _ex_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), av), bv), u1, h_msp_oSfa))

    # Right branch ant: 13=(s1(q)=f(b) ∧ s2(q)=f(a))
    #   Ex(u2∈PR): 14=u2∈PR, 15=(r1(u2)=b ∧ r2(u2)=a)
    fa_u2 = apply_term(f_sym, av; context=ctx_u2)
    fb_u2 = apply_term(f_sym, bv; context=ctx_u2)
    fr1_u2 = apply_term(f_sym, apply_term(r1, u2; context=ctx_u2); context=ctx_u2)
    fr2_u2 = apply_term(f_sym, apply_term(r2, u2; context=ctx_u2); context=ctx_u2)
    sq1_u2 = apply_term(s1, qv; context=ctx_u2); sq2_u2 = apply_term(s2, qv; context=ctx_u2)
    msq_u2 = apply_term(ms, qv; context=ctx_u2)
    fmru2  = apply_term(f_sym, apply_term(mr, u2; context=ctx_u2); context=ctx_u2)
    foRa_u2 = apply_term(f_sym, apply_term(oR, av; context=ctx_u2); context=ctx_u2)
    oSfa_u2 = apply_term(oS, fa_u2; context=ctx_u2)

    h_s1q_fr1 = _eq_trans!(bt, _hyp!(bt, 2), sq1_u2, fb_u2, fr1_u2,
        _and_l!(bt, _hyp!(bt, 13)),
        _eq_sym!(bt, _hyp!(bt, 1), fr1_u2, fb_u2, _map_resp!(bt, _hyp!(bt, 3), apply_term(r1, u2; context=ctx_u2), bv, _and_l!(bt, _hyp!(bt, 15)))))
    h_s2q_fr2 = _eq_trans!(bt, _hyp!(bt, 2), sq2_u2, fa_u2, fr2_u2,
        _and_r!(bt, _hyp!(bt, 13)),
        _eq_sym!(bt, _hyp!(bt, 1), fr2_u2, fa_u2, _map_resp!(bt, _hyp!(bt, 3), apply_term(r2, u2; context=ctx_u2), av, _and_r!(bt, _hyp!(bt, 15)))))
    h_fmru2_msq = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 5), u2), qv),
        _and_i!(bt, h_s1q_fr1, h_s2q_fr2))
    h_mru2_oRa = _imp_e!(bt, _and_r!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 10), u2), u2)), _hyp!(bt, 15))
    h_fmru2_foRa = _map_resp!(bt, _hyp!(bt, 3), apply_term(mr, u2; context=ctx_u2), apply_term(oR, av; context=ctx_u2), h_mru2_oRa)
    h_foRa_oSfa2 = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 6), av), fa_u2)
    h_msq_oSfa = _eq_chain!(bt, _hyp!(bt, 2), _hyp!(bt, 1), [
        (msq_u2, fmru2, :sym, h_fmru2_msq),
        (fmru2, foRa_u2, h_fmru2_foRa),
        (foRa_u2, oSfa_u2, h_foRa_oSfa2),
    ])

    ant_r = and_formula(
        element_equality_formula(SS, apply_term(s1, qv; context=ctx_pq), apply_term(f_sym, bv; context=ctx_pq); formation_context=ctx_pq),
        element_equality_formula(SS, apply_term(s2, qv; context=ctx_pq), apply_term(f_sym, av; context=ctx_pq); formation_context=ctx_pq))
    h_branch_r = _imp_i!(bt, ant_r, _ex_e!(bt, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 4), bv), av), u2, h_msq_oSfa))

    fa_a = target
    imp_f = substitute_bound(fa_a.body, av)
    ex_bs = imp_f.consequent
    fa_p = substitute_bound(ex_bs.body, fb)
    fa_q = substitute_bound(fa_p.body, pv)

    node = _fa_i!(bt, fa_a, av,
        _imp_i!(bt, imp_f.antecedent,
            _ex_e!(bt, _hyp!(bt, 8), bv,
                _ex_i!(bt, ex_bs, fb,
                    _fa_i!(bt, fa_p, pv,
                        _fa_i!(bt, fa_q, qv,
                            _and_i!(bt, h_branch_l, h_branch_r)))))))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    prove_commutative_division_ring_is_field(theory::TheorySnapshot, dr::DivisionRing,
        mul_comm::AlgebraicEvidence) -> Field

F6: Construct a qualified `Field` from a `DivisionRing` and verified multiplicative
commutativity evidence.
"""
function prove_commutative_division_ring_is_field(
        theory::TheorySnapshot, dr::DivisionRing, mul_comm::AlgebraicEvidence)::Field
    return field(theory, dr, mul_comm)
end
