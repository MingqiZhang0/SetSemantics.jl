# Algebra Phase 4C — Formal KernelChecked Theorems for PID Divisibility,
# Invertible Transformations & Operator Similarity
#
# Reuses Phase 3C (`divides_formula`, `prove_divides_reflexive`, `prove_divides_zero`,
# `prove_divides_sum`) and adds NEW `KernelChecked` theorems for Phase 4C:
#   1. `prove_one_divides_all` (F1): ∀a ∈ R, Divides(1(a), a) in any UnitalRing.
#   2. `prove_left_invertible_preserves_kernel` (F4): For any total maps P, Q : V → V
#      with Q(P(v)) = v and Q(0(v)) = 0(v), P(v) = 0(v) → v = 0(v).
#   3. `prove_similarity_preserves_zero_action` (F8): For any total maps A, B, P, Q : V → V
#      with P(A(v)) = B(P(v)), Q(P(v)) = v, Q(0(v)) = 0(v), B(P(v)) = 0(v) → A(v) = 0(v).
#
# Every theorem here is verified by `SetSemantics.checked_proof` (`KernelChecked`).
# The full general PID Module Structure Theorem remains an external mathematical
# proof + exact computational certificates due to the finite-sequence/Noetherian
# foundation boundary in SetSemantics.

# ---------------------------------------------------------------------------
# 1. NEW KernelChecked Theorem (F1): 1 | a in any UnitalRing
# ---------------------------------------------------------------------------

"""
    one_divides_all_formula(UR::UnitalRing) -> Formula

Formula: `∀a ∈ R, Divides(1(a), a)`.
"""
function one_divides_all_formula(UR::UnitalRing)
    S = algebra_carrier(UR).symbol
    o = UR.multiplicative_monoid.identity_sym
    return forall_in(S) do a, ctx_a
        divides_formula(UR.ring, apply_term(o, a; context=ctx_a), a; context=ctx_a)
    end
end

"""
    prove_one_divides_all(theory::TheorySnapshot, UR::UnitalRing; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 4C, F1):
In any `UnitalRing`, `∀a ∈ R, Divides(1(a), a)` (witnessed by `q = a` via left identity `1 · a = a`).
"""
function prove_one_divides_all(
        theory::TheorySnapshot,
        UR::UnitalRing;
        key::String = "$(operation_key(multiplicative_operation(UR))).one_divides_all",
        name::String = "Multiplicative identity divides every element in any UnitalRing (1 | a)")
    R = UR.ring
    R_car = algebra_carrier(R)
    S = R_car.symbol
    mul_op = multiplicative_operation(R)
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym
    mm = UR.multiplicative_monoid
    o = mm.identity_sym

    target = one_divides_all_formula(UR)
    prems = (
        AdmissionAssumptionPremise(R_car.trans_ref),
        _premise_for(mm.identity_constant),
        _premise_for(mm.left_identity),
    )

    bt = _CertBuilder()
    av = ParameterTerm("od_a", ObjectKind)
    pv = ParameterTerm("od_p", ObjectKind)
    ctx_ap = FormationContext(membership_formula(av, S), membership_formula(pv, P))

    # prems: 1=trans, 2=id_const, 3=left_id
    # hyps:  4=a∈S, 5=p∈P, 6=(m1(p)=1(a) ∧ m2(p)=a)
    oa = apply_term(o, av; context=ctx_ap)
    m1p = apply_term(m1, pv; context=ctx_ap)
    m2p = apply_term(m2, pv; context=ctx_ap)
    om2p = apply_term(o, m2p; context=ctx_ap)
    mp = apply_term(mul, pv; context=ctx_ap)

    h_eqs = _hyp!(bt, 6)
    h_eq1 = _and_l!(bt, h_eqs)   # m1(p) = 1(a)
    h_eq2 = _and_r!(bt, h_eqs)   # m2(p) = a

    # 1(a) = 1(m2(p))
    h_oa_om2p = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), av), m2p)
    # m1(p) = 1(a) = 1(m2(p))
    h_m1_om2p = _eq_trans!(bt, _hyp!(bt, 1), m1p, oa, om2p, h_eq1, h_oa_om2p)
    # left_id: mul(p) = m2(p)
    h_mp_m2p = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), pv), h_m1_om2p)
    # mul(p) = m2(p) = a
    h_mp_a = _eq_trans!(bt, _hyp!(bt, 1), mp, m2p, av, h_mp_m2p, h_eq2)

    fa_a = target
    ex_q = substitute_bound(fa_a.body, av)
    fa_p = substitute_bound(ex_q.body, av)
    imp_f = substitute_bound(fa_p.body, pv)

    node = _forall_intro!(bt, fa_a, av,
        _exists_intro!(bt, ex_q, av,
            _forall_intro!(bt, fa_p, pv,
                _imp_intro!(bt, imp_f.antecedent, h_mp_a))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

# ---------------------------------------------------------------------------
# 2. NEW KernelChecked Theorem (F4): Left-Invertible Map Preserves Kernel
# ---------------------------------------------------------------------------

"""
    left_inverse_pair_formula(V_sym, P_sym, Q_sym) -> Formula

`∀v ∈ V, Q(P(v)) =_V v`.
"""
function left_inverse_pair_formula(V_sym, P_sym, Q_sym)
    return forall_in(V_sym, v ->
        element_equality_formula(V_sym, apply_term(Q_sym, apply_term(P_sym, v)), v)
    )
end

"""
    map_fixes_zero_formula(V_sym, Q_sym, zero_sym) -> Formula

`∀v ∈ V, Q(0_V(v)) =_V 0_V(v)`.
"""
function map_fixes_zero_formula(V_sym, Q_sym, zero_sym)
    return forall_in(V_sym, v ->
        element_equality_formula(V_sym, apply_term(Q_sym, apply_term(zero_sym, v)), apply_term(zero_sym, v))
    )
end

"""
    left_invertible_kernel_trivial_formula(V_sym, P_sym, zero_sym) -> Formula

`∀v ∈ V, P(v) =_V 0_V(v) → v =_V 0_V(v)`.
"""
function left_invertible_kernel_trivial_formula(V_sym, P_sym, zero_sym)
    return forall_in(V_sym, v ->
        implies_formula(
            element_equality_formula(V_sym, apply_term(P_sym, v), apply_term(zero_sym, v)),
            element_equality_formula(V_sym, v, apply_term(zero_sym, v))
        )
    )
end

"""
    prove_left_invertible_preserves_kernel(theory, V, P_map, P_resp_ref, Q_map, Q_resp_ref,
        zero_op, left_inv_ev, q_zero_ev; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 4C, F4):
For any total maps `P, Q : V → V` with `∀v∈V, Q(P(v)) =_V v` and `∀v∈V, Q(0_V(v)) =_V 0_V(v)`,
`∀v∈V, P(v) =_V 0_V(v) → v =_V 0_V(v)`.
"""
function prove_left_invertible_preserves_kernel(
        theory::TheorySnapshot,
        V::AlgebraicCarrier,
        P_map::MapDeclaration,
        P_resp_ref::AdmissionAssumptionRef,
        Q_map::MapDeclaration,
        Q_resp_ref::AdmissionAssumptionRef,
        zero_op::UnaryOperation,
        left_inv_ev::AlgebraicEvidence,
        q_zero_ev::AlgebraicEvidence;
        key::String = "$(P_map.semantic_key).left_inv_kernel_trivial",
        name::String = "Left-invertible zero-preserving map has trivial kernel")
    _verify_carrier_in_theory(theory, V, "prove_left_invertible_preserves_kernel V")
    _verify_total_map_in_theory(theory, P_map, P_resp_ref, V.decl, V.decl, "P")
    _verify_total_map_in_theory(theory, Q_map, Q_resp_ref, V.decl, V.decl, "Q")
    V_sym = V.symbol
    P_sym = formal_symbol(P_map)
    Q_sym = formal_symbol(Q_map)
    z_sym = zero_op.op_sym

    li_f = left_inverse_pair_formula(V_sym, P_sym, Q_sym)
    qz_f = map_fixes_zero_formula(V_sym, Q_sym, z_sym)
    _verify_evidence(theory, left_inv_ev, li_f, "Q(P(v)) = v")
    _verify_evidence(theory, q_zero_ev, qz_f, "Q(0(v)) = 0(v)")

    target = left_invertible_kernel_trivial_formula(V_sym, P_sym, z_sym)
    prems = (
        AdmissionAssumptionPremise(V.sym_ref),
        AdmissionAssumptionPremise(V.trans_ref),
        AdmissionAssumptionPremise(Q_resp_ref),
        _premise_for(left_inv_ev),
        _premise_for(q_zero_ev),
    )

    bt = _CertBuilder()
    vp = ParameterTerm("lik_v", ObjectKind)
    ctx = FormationContext(membership_formula(vp, V_sym))
    Pv = apply_term(P_sym, vp; context=ctx)
    QPv = apply_term(Q_sym, Pv; context=ctx)
    zv = apply_term(z_sym, vp; context=ctx)
    Qzv = apply_term(Q_sym, zv; context=ctx)

    # prems: 1=sym, 2=trans, 3=Q_resp, 4=Q(P(v))=v, 5=Q(0(v))=0(v)
    # hyps:  6=v∈V, 7=(P(v) = 0(v))
    h_pv_zv = _hyp!(bt, 7)
    # Q(P(v)) = Q(0(v)) via Q_resp
    h_qpv_qzv = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), Pv), zv), h_pv_zv)
    # Q(P(v)) = v => v = Q(P(v))
    h_qpv_v = _forall_elim!(bt, _hyp!(bt, 4), vp)
    h_v_qpv = _eq_sym!(bt, _hyp!(bt, 1), QPv, vp, h_qpv_v)
    # v = Q(0(v))
    h_v_qzv = _eq_trans!(bt, _hyp!(bt, 2), vp, QPv, Qzv, h_v_qpv, h_qpv_qzv)
    # Q(0(v)) = 0(v)
    h_qzv_zv = _forall_elim!(bt, _hyp!(bt, 5), vp)
    # v = 0(v)
    h_v_zv = _eq_trans!(bt, _hyp!(bt, 2), vp, Qzv, zv, h_v_qzv, h_qzv_zv)

    imp_f = substitute_bound(target.body, vp)
    node = _forall_intro!(bt, target, vp,
        _imp_intro!(bt, imp_f.antecedent, h_v_zv))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end
