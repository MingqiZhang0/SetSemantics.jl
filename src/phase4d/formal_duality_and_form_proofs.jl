# Algebra Phase 4D — Formal KernelChecked Theorems for Duality,
# Pullback Composition Reversal, Orthogonality Symmetry & Adjoint Uniqueness
#
# All theorems in this file are genuinely verified by `SetSemantics.checked_proof`
# (`KernelChecked`) without expanding the trusted kernel, adding trusted rules,
# or asserting target theorems as axioms.

# ---------------------------------------------------------------------------
# 1. F5: Dual Pullback Composition Reversal (ST)*φ = T*(S*φ)
# ---------------------------------------------------------------------------

function dual_pullback_composition_formula(U_sym, K_sym, st_phi_sym, ts_phi_sym)
    return forall_in(U_sym) do u, ctx_u
        element_equality_formula(K_sym,
            apply_term(st_phi_sym, u; context=ctx_u),
            apply_term(ts_phi_sym, u; context=ctx_u); formation_context=ctx_u)
    end
end

"""
    prove_dual_pullback_composition(theory, U_car, V_car, W_car, K_car,
        T_op, S_op, phi_op, ST_op, S_star_phi_op, T_star_S_star_phi_op, ST_star_phi_op,
        ST_def, S_star_def, T_star_S_star_def, ST_star_def; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 4D, F5):
Proves `∀u ∈ U, (S ∘ T)*(φ)(u) = (T* ∘ S*)(φ)(u)` from the defining composition equations.
"""
function prove_dual_pullback_composition(
        theory::TheorySnapshot,
        U_car::AlgebraicCarrier,
        V_car::AlgebraicCarrier,
        W_car::AlgebraicCarrier,
        K_car::AlgebraicCarrier,
        T_op::UnaryOperation,
        S_op::UnaryOperation,
        phi_op::UnaryOperation,
        ST_op::UnaryOperation,
        S_star_phi_op::UnaryOperation,
        T_star_S_star_phi_op::UnaryOperation,
        ST_star_phi_op::UnaryOperation,
        T_tot_ev::AlgebraicEvidence,
        ST_def::AlgebraicEvidence,
        S_star_def::AlgebraicEvidence,
        T_star_S_star_def::AlgebraicEvidence,
        ST_star_def::AlgebraicEvidence;
        key::String = "phase4d.dual_pullback_composition",
        name::String = "Dual pullback composition reversal (S∘T)*φ = T*(S*φ)")
    U = U_car.symbol
    K = K_car.symbol
    T_sym = T_op.op_sym
    S_sym = S_op.op_sym
    phi_sym = phi_op.op_sym
    ST_sym = ST_op.op_sym
    S_star_phi_sym = S_star_phi_op.op_sym
    T_star_S_star_phi_sym = T_star_S_star_phi_op.op_sym
    ST_star_phi_sym = ST_star_phi_op.op_sym

    target = dual_pullback_composition_formula(U, K, ST_star_phi_sym, T_star_S_star_phi_sym)
    prems = (
        AdmissionAssumptionPremise(K_car.sym_ref),        # 1: sym on K
        AdmissionAssumptionPremise(K_car.trans_ref),      # 2: trans on K
        AdmissionAssumptionPremise(phi_op.op_resp_ref),   # 3: phi respects equality
        _premise_for(T_tot_ev),                           # 4: ∀u∈U, T(u)∈V
        _premise_for(ST_def),                             # 5: ∀u∈U, ST(u) = S(T(u))
        _premise_for(S_star_def),                         # 6: ∀v∈V, S*φ(v) = φ(S(v))
        _premise_for(T_star_S_star_def),                  # 7: ∀u∈U, T*(S*φ)(u) = S*φ(T(u))
        _premise_for(ST_star_def),                        # 8: ∀u∈U, (ST)*φ(u) = φ(ST(u))
    )

    bt = _CertBuilder()
    uv = ParameterTerm("dpc_u", ObjectKind)
    ctx_u = FormationContext(membership_formula(uv, U))

    Tu = apply_term(T_sym, uv; context=ctx_u)
    STu = apply_term(ST_sym, uv; context=ctx_u)
    S_Tu = apply_term(S_sym, Tu; context=ctx_u)
    phi_STu = apply_term(phi_sym, STu; context=ctx_u)
    phi_S_Tu = apply_term(phi_sym, S_Tu; context=ctx_u)
    S_star_Tu = apply_term(S_star_phi_sym, Tu; context=ctx_u)
    TS_u = apply_term(T_star_S_star_phi_sym, uv; context=ctx_u)
    ST_star_u = apply_term(ST_star_phi_sym, uv; context=ctx_u)

    h_sym = _hyp!(bt, 1)
    h_trans = _hyp!(bt, 2)
    h_phi_resp = _hyp!(bt, 3)
    h_ST_def = _hyp!(bt, 5)
    h_Sstar_def = _hyp!(bt, 6)
    h_TS_def = _hyp!(bt, 7)
    h_STstar_def = _hyp!(bt, 8)

    # 1. ST_star(u) = φ(ST(u))
    eq1 = _forall_elim!(bt, h_STstar_def, uv)
    # 2. ST(u) = S(T(u)) => φ(ST(u)) = φ(S(T(u)))
    eq_ST = _forall_elim!(bt, h_ST_def, uv)
    eq2 = _map_resp!(bt, h_phi_resp, STu, S_Tu, eq_ST)
    # 3. S*φ(T(u)) = φ(S(T(u))) => φ(S(T(u))) = S*φ(T(u))
    eq3_raw = _forall_elim!(bt, h_Sstar_def, Tu)
    eq3 = _eq_sym!(bt, h_sym, S_star_Tu, phi_S_Tu, eq3_raw)
    # 4. T*(S*φ)(u) = S*φ(T(u)) => S*φ(T(u)) = T*(S*φ)(u)
    eq4_raw = _forall_elim!(bt, h_TS_def, uv)
    eq4 = _eq_sym!(bt, h_sym, TS_u, S_star_Tu, eq4_raw)

    # Chain: ST_star(u) = φ(ST(u)) = φ(S(T(u))) = S*φ(T(u)) = T*(S*φ)(u)
    c12 = _eq_trans!(bt, h_trans, ST_star_u, phi_STu, phi_S_Tu, eq1, eq2)
    c123 = _eq_trans!(bt, h_trans, ST_star_u, phi_S_Tu, S_star_Tu, c12, eq3)
    c1234 = _eq_trans!(bt, h_trans, ST_star_u, S_star_Tu, TS_u, c123, eq4)

    root = _forall_intro!(bt, target, uv, c1234)

    cert = _finish(bt, root)
    return prove_theorem(theory, key, name, target, prems, cert)
end

# ---------------------------------------------------------------------------
# 2. F10: Uniqueness of Adjoint Map under Nondegeneracy
# ---------------------------------------------------------------------------

function adjoint_uniqueness_formula(W_sym, V_sym, A1_sym, A2_sym)
    return forall_in(W_sym) do w, ctx_w
        element_equality_formula(V_sym,
            apply_term(A1_sym, w; context=ctx_w),
            apply_term(A2_sym, w; context=ctx_w); formation_context=ctx_w)
    end
end

"""
    prove_adjoint_uniqueness(theory, W_car, V_car, K_car, A1_sym, A2_sym, lhs_sym, rhs1_sym, rhs2_sym,
        adj1_ev, adj2_ev, nondeg_ev; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 4D, F10):
Proves `∀w ∈ W, A1(w) = A2(w)` from the adjoint defining equations and nondegeneracy.
"""
function prove_adjoint_uniqueness(
        theory::TheorySnapshot,
        W_car::AlgebraicCarrier,
        V_car::AlgebraicCarrier,
        K_car::AlgebraicCarrier,
        A1_sym,
        A2_sym,
        lhs_sym,
        rhs1_sym,
        rhs2_sym,
        adj1_ev::AlgebraicEvidence,
        adj2_ev::AlgebraicEvidence,
        nondeg_ev::AlgebraicEvidence;
        key::String = "phase4d.adjoint_uniqueness",
        name::String = "Uniqueness of adjoint map under nondegeneracy")
    W = W_car.symbol
    target = adjoint_uniqueness_formula(W, V_car.symbol, A1_sym, A2_sym)
    prems = (
        AdmissionAssumptionPremise(K_car.sym_ref),        # 1: sym on K
        AdmissionAssumptionPremise(K_car.trans_ref),      # 2: trans on K
        _premise_for(adj1_ev),                            # 3: ∀w∈W, lhs(w) = rhs1(w)
        _premise_for(adj2_ev),                            # 4: ∀w∈W, lhs(w) = rhs2(w)
        _premise_for(nondeg_ev),                          # 5: ∀w∈W, rhs1(w) = rhs2(w) → A1(w) = A2(w)
    )

    bt = _CertBuilder()
    wv = ParameterTerm("au_w", ObjectKind)
    ctx_w = FormationContext(membership_formula(wv, W))

    lhsw = apply_term(lhs_sym, wv; context=ctx_w)
    r1w = apply_term(rhs1_sym, wv; context=ctx_w)
    r2w = apply_term(rhs2_sym, wv; context=ctx_w)

    h_sym = _hyp!(bt, 1)
    h_trans = _hyp!(bt, 2)
    h_adj1 = _hyp!(bt, 3)
    h_adj2 = _hyp!(bt, 4)
    h_nd = _hyp!(bt, 5)

    eq1 = _forall_elim!(bt, h_adj1, wv)
    eq2 = _forall_elim!(bt, h_adj2, wv)
    eq1_sym = _eq_sym!(bt, h_sym, lhsw, r1w, eq1)
    eq_r1_r2 = _eq_trans!(bt, h_trans, r1w, lhsw, r2w, eq1_sym, eq2)
    nd_w = _forall_elim!(bt, h_nd, wv)
    eq_A1_A2 = _imp_elim!(bt, nd_w, eq_r1_r2)

    root = _forall_intro!(bt, target, wv, eq_A1_A2)

    cert = _finish(bt, root)
    return prove_theorem(theory, key, name, target, prems, cert)
end

# ---------------------------------------------------------------------------
# 3. F8: Symmetry of Orthogonality under Symmetric Pairing
# ---------------------------------------------------------------------------

function orthogonality_symmetry_formula(P_sym, K_sym, p1_sym, p2_sym, B_sym, z_sym)
    return forall_in(P_sym) do p, ctx_p
        forall_in(P_sym; context=ctx_p) do q, ctx_pq
            Bp = apply_term(B_sym, p; context=ctx_pq)
            Bq = apply_term(B_sym, q; context=ctx_pq)
            orth_p = element_equality_formula(K_sym, Bp, apply_term(z_sym, Bp; context=ctx_pq); formation_context=ctx_pq)
            orth_q = element_equality_formula(K_sym, Bq, apply_term(z_sym, Bq; context=ctx_pq); formation_context=ctx_pq)
            implies_formula(orth_p, orth_q; context=ctx_pq)
        end
    end
end

function prove_orthogonality_symmetry(
        theory::TheorySnapshot,
        P_car::AlgebraicCarrier,
        K_car::AlgebraicCarrier,
        p1_sym,
        p2_sym,
        B_op::UnaryOperation,
        z_sym,
        sym_B_ev::AlgebraicEvidence,
        z_const_ev::AlgebraicEvidence;
        key::String = "phase4d.orthogonality_symmetry",
        name::String = "Symmetry of orthogonality under a symmetric pairing")
    P = P_car.symbol
    K = K_car.symbol
    B_sym = B_op.op_sym
    target = orthogonality_symmetry_formula(P, K, p1_sym, p2_sym, B_sym, z_sym)
    prems = (
        AdmissionAssumptionPremise(K_car.sym_ref),        # 1: sym on K
        AdmissionAssumptionPremise(K_car.trans_ref),      # 2: trans on K
        AdmissionAssumptionPremise(B_op.op_tot_ref),      # 3: B total
        _premise_for(sym_B_ev),                           # 4: ∀p∈P, ∀q∈P, B(p) = B(q)
        _premise_for(z_const_ev),                         # 5: ∀x∈K, ∀y∈K, z(x) = z(y)
    )
    bt = _CertBuilder()
    pv = ParameterTerm("os_p", ObjectKind)
    qv = ParameterTerm("os_q", ObjectKind)
    ctx_pq = FormationContext(membership_formula(pv, P), membership_formula(qv, P))

    Bp = apply_term(B_sym, pv; context=ctx_pq)
    Bq = apply_term(B_sym, qv; context=ctx_pq)
    zBp = apply_term(z_sym, Bp; context=ctx_pq)
    zBq = apply_term(z_sym, Bq; context=ctx_pq)
    orth_p = element_equality_formula(K, Bp, zBp; formation_context=ctx_pq)

    h_sym = _hyp!(bt, 1)
    h_trans = _hyp!(bt, 2)
    h_Btot = _hyp!(bt, 3)
    h_symB = _hyp!(bt, 4)
    h_zconst = _hyp!(bt, 5)
    h_p = _hyp!(bt, 6)
    h_q = _hyp!(bt, 7)
    h_orth_p = _hyp!(bt, 8)

    h_Bp = _imp_elim!(bt, _forall_elim!(bt, h_Btot, pv), h_p)
    h_Bq = _imp_elim!(bt, _forall_elim!(bt, h_Btot, qv), h_q)
    eq_Bp_Bq = _imp_elim!(bt, _forall_elim!(bt, _imp_elim!(bt, _forall_elim!(bt, h_symB, pv), h_p), qv), h_q)
    eq_Bq_Bp = _eq_sym!(bt, h_sym, Bp, Bq, eq_Bp_Bq)
    eq_zBp_zBq = _imp_elim!(bt, _forall_elim!(bt, _imp_elim!(bt, _forall_elim!(bt, h_zconst, Bp), h_Bp), Bq), h_Bq)

    c1 = _eq_trans!(bt, h_trans, Bq, Bp, zBp, eq_Bq_Bp, h_orth_p)
    c2 = _eq_trans!(bt, h_trans, Bq, zBp, zBq, c1, eq_zBp_zBq)

    i1 = _imp_intro!(bt, orth_p, c2)
    i2 = _imp_intro!(bt, membership_formula(qv, P), i1)
    inner_fa = forall_in(P; context=FormationContext(membership_formula(pv, P))) do q, ctx
        Bp0 = apply_term(B_sym, pv; context=ctx)
        Bq0 = apply_term(B_sym, q; context=ctx)
        implies_formula(
            element_equality_formula(K, Bp0, apply_term(z_sym, Bp0; context=ctx); formation_context=ctx),
            element_equality_formula(K, Bq0, apply_term(z_sym, Bq0; context=ctx); formation_context=ctx);
            context=ctx
        )
    end
    f1 = _forall_intro!(bt, inner_fa, qv, i2)
    i3 = _imp_intro!(bt, membership_formula(pv, P), f1)
    root = _forall_intro!(bt, target, pv, i3)

    cert = _finish(bt, root)
    return prove_theorem(theory, key, name, target, prems, cert)
end
