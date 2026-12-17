# Algebra Phase 5A — Formal KernelChecked Theorems for Bilinear Maps & Tensor Products
#
# All theorems in this file are genuinely verified by `SetSemantics.checked_proof`
# (`KernelChecked`) without expanding the trusted kernel, adding trusted rules,
# or asserting target theorems as axioms.
#
# Formal foundation boundary:
# - Proves genuine KernelChecked theorems on bilinear R-balance, post-composition
#   preserving balance, and tensor swap involution on pure tensors.
# - Does NOT claim a general SetSemantics construction of arbitrary infinite free modules
#   or general universal property quantification over all R-modules; that boundary is
#   explicitly documented in `docs/adr/ADR-Phase5A-Tensor-Universal-Property-Foundation-Boundary.md`.

# ---------------------------------------------------------------------------
# 1. F3: R-Balance of Bilinear Maps: ∀t ∈ R×M×N, b_left(t) = b_right(t)
# ---------------------------------------------------------------------------

function bilinear_balance_formula(T_sym, P_sym, b_left_sym, b_right_sym)
    return forall_in(T_sym) do t, ctx_t
        element_equality_formula(P_sym,
            apply_term(b_left_sym, t; context=ctx_t),
            apply_term(b_right_sym, t; context=ctx_t);
            formation_context=ctx_t)
    end
end

"""
    prove_bilinear_balance(theory, T_car, P_car, b_left_op, b_right_op, r_b_op,
        left_scale_ev, right_scale_ev; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 5A, F3):
From left R-linearity `∀t, b(r·x, y) = r·b(x, y)` and right R-linearity
`∀t, b(x, r·y) = r·b(x, y)`, proves the R-balance identity `∀t, b(r·x, y) = b(x, r·y)`.
"""
function prove_bilinear_balance(
        theory::TheorySnapshot,
        T_car::AlgebraicCarrier,
        P_car::AlgebraicCarrier,
        b_left_op::UnaryOperation,
        b_right_op::UnaryOperation,
        r_b_op::UnaryOperation,
        left_scale_ev::AlgebraicEvidence,
        right_scale_ev::AlgebraicEvidence;
        key::String = "phase5a.bilinear_balance",
        name::String = "Bilinear map R-balance b(r·x, y) = b(x, r·y)")
    T, P = T_car.symbol, P_car.symbol
    bl, br, rb = b_left_op.op_sym, b_right_op.op_sym, r_b_op.op_sym

    target = bilinear_balance_formula(T, P, bl, br)
    prems = (
        AdmissionAssumptionPremise(P_car.sym_ref),    # 1: sym on P
        AdmissionAssumptionPremise(P_car.trans_ref),  # 2: trans on P
        _premise_for(left_scale_ev),                  # 3: ∀t∈T, b_left(t) = r_b(t)
        _premise_for(right_scale_ev),                 # 4: ∀t∈T, b_right(t) = r_b(t)
    )

    bt = _CertBuilder()
    tv = ParameterTerm("bb_t", ObjectKind)
    ctx_t = FormationContext(membership_formula(tv, T))

    bl_t = apply_term(bl, tv; context=ctx_t)
    br_t = apply_term(br, tv; context=ctx_t)
    rb_t = apply_term(rb, tv; context=ctx_t)

    h_sym = _hyp!(bt, 1)
    h_trans = _hyp!(bt, 2)
    h_left = _hyp!(bt, 3)
    h_right = _hyp!(bt, 4)

    eq1 = _forall_elim!(bt, h_left, tv)
    eq2_raw = _forall_elim!(bt, h_right, tv)
    eq2 = _eq_sym!(bt, h_sym, br_t, rb_t, eq2_raw)
    eq_final = _eq_trans!(bt, h_trans, bl_t, rb_t, br_t, eq1, eq2)

    fa_t = _forall_intro!(bt, target, tv, eq_final)
    cert = _finish(bt, fa_t)
    return prove_theorem(theory, key, name, target, prems, cert)
end

# ---------------------------------------------------------------------------
# 2. F5: Linear Post-Composition Preserves Balance: ∀t, L(b_left(t)) = L(b_right(t))
# ---------------------------------------------------------------------------

function postcompose_balance_formula(T_sym, Q_sym, L_sym, b_left_sym, b_right_sym)
    return forall_in(T_sym) do t, ctx_t
        element_equality_formula(Q_sym,
            apply_term(L_sym, apply_term(b_left_sym, t; context=ctx_t); context=ctx_t),
            apply_term(L_sym, apply_term(b_right_sym, t; context=ctx_t); context=ctx_t);
            formation_context=ctx_t)
    end
end

"""
    prove_postcompose_preserves_balance(theory, T_car, P_car, Q_car,
        b_left_op, b_right_op, L_op, balance_ev; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 5A, F5):
If `b` is R-balanced (`∀t, b_left(t) = b_right(t)`) and `L : P → Q` respects equality,
then `L ∘ b` is R-balanced: `∀t, L(b_left(t)) = L(b_right(t))`.
"""
function prove_postcompose_preserves_balance(
        theory::TheorySnapshot,
        T_car::AlgebraicCarrier,
        P_car::AlgebraicCarrier,
        Q_car::AlgebraicCarrier,
        b_left_op::UnaryOperation,
        b_right_op::UnaryOperation,
        L_op::UnaryOperation,
        balance_ev::AlgebraicEvidence;
        key::String = "phase5a.postcompose_balance",
        name::String = "Post-composition preserves R-balance")
    T, Q = T_car.symbol, Q_car.symbol
    bl, br, L_sym = b_left_op.op_sym, b_right_op.op_sym, L_op.op_sym

    target = postcompose_balance_formula(T, Q, L_sym, bl, br)
    prems = (
        AdmissionAssumptionPremise(L_op.op_resp_ref), # 1: L respects equality
        _premise_for(balance_ev),                     # 2: ∀t∈T, b_left(t) = b_right(t)
    )

    bt = _CertBuilder()
    tv = ParameterTerm("pb_t", ObjectKind)
    ctx_t = FormationContext(membership_formula(tv, T))

    bl_t = apply_term(bl, tv; context=ctx_t)
    br_t = apply_term(br, tv; context=ctx_t)

    h_L_resp = _hyp!(bt, 1)
    h_bal = _hyp!(bt, 2)

    eq_b = _forall_elim!(bt, h_bal, tv)
    eq_Lb = _map_resp!(bt, h_L_resp, bl_t, br_t, eq_b)

    fa_t = _forall_intro!(bt, target, tv, eq_Lb)
    cert = _finish(bt, fa_t)
    return prove_theorem(theory, key, name, target, prems, cert)
end

# ---------------------------------------------------------------------------
# 3. F8: Swap Involution on Pure Tensors: ∀p ∈ M×N, c_{N,M}(c_{M,N}(τ(p))) = τ(p)
# ---------------------------------------------------------------------------

function tensor_swap_involution_formula(MN_sym, TMN_sym, tau_MN_sym, c_MN_sym, c_NM_sym)
    return forall_in(MN_sym) do p, ctx_p
        t_p = apply_term(tau_MN_sym, p; context=ctx_p)
        element_equality_formula(TMN_sym,
            apply_term(c_NM_sym, apply_term(c_MN_sym, t_p; context=ctx_p); context=ctx_p),
            t_p;
            formation_context=ctx_p)
    end
end

"""
    prove_tensor_swap_involution(theory, MN_car, TMN_car, TNM_car,
        tau_MN_op, tau_swap_op, c_MN_op, c_NM_op, c_MN_def, c_NM_def; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 5A, F8):
From `c_{M,N}(τ_{M,N}(p)) = τ_{swap}(p)` and `c_{N,M}(τ_{swap}(p)) = τ_{M,N}(p)`,
proves `∀p ∈ M×N, c_{N,M}(c_{M,N}(τ_{M,N}(p))) = τ_{M,N}(p)`.
"""
function prove_tensor_swap_involution(
        theory::TheorySnapshot,
        MN_car::AlgebraicCarrier,
        TMN_car::AlgebraicCarrier,
        TNM_car::AlgebraicCarrier,
        tau_MN_op::UnaryOperation,
        tau_swap_op::UnaryOperation,
        c_MN_op::UnaryOperation,
        c_NM_op::UnaryOperation,
        c_MN_def::AlgebraicEvidence,
        c_NM_def::AlgebraicEvidence;
        key::String = "phase5a.tensor_swap_involution",
        name::String = "Tensor swap involution c_{N,M}(c_{M,N}(x⊗y)) = x⊗y")
    MN, TMN = MN_car.symbol, TMN_car.symbol
    tau_MN, tau_sw = tau_MN_op.op_sym, tau_swap_op.op_sym
    c_MN, c_NM = c_MN_op.op_sym, c_NM_op.op_sym

    target = tensor_swap_involution_formula(MN, TMN, tau_MN, c_MN, c_NM)
    prems = (
        AdmissionAssumptionPremise(TMN_car.trans_ref),  # 1: trans on TMN
        AdmissionAssumptionPremise(c_NM_op.op_resp_ref),# 2: c_NM respects equality
        _premise_for(c_MN_def),                         # 3: ∀p, c_MN(τ_MN(p)) = τ_sw(p)
        _premise_for(c_NM_def),                         # 4: ∀p, c_NM(τ_sw(p)) = τ_MN(p)
    )

    bt = _CertBuilder()
    pv = ParameterTerm("sw_p", ObjectKind)
    ctx_p = FormationContext(membership_formula(pv, MN))

    t_p = apply_term(tau_MN, pv; context=ctx_p)
    t_sw = apply_term(tau_sw, pv; context=ctx_p)
    cMN_tp = apply_term(c_MN, t_p; context=ctx_p)
    cNM_cMN_tp = apply_term(c_NM, cMN_tp; context=ctx_p)
    cNM_tsw = apply_term(c_NM, t_sw; context=ctx_p)

    h_trans = _hyp!(bt, 1)
    h_cNM_resp = _hyp!(bt, 2)
    h_cMN_def = _hyp!(bt, 3)
    h_cNM_def = _hyp!(bt, 4)

    eq1 = _forall_elim!(bt, h_cMN_def, pv)
    eq2 = _map_resp!(bt, h_cNM_resp, cMN_tp, t_sw, eq1)
    eq3 = _forall_elim!(bt, h_cNM_def, pv)
    eq_final = _eq_trans!(bt, h_trans, cNM_cMN_tp, cNM_tsw, t_p, eq2, eq3)

    fa_p = _forall_intro!(bt, target, pv, eq_final)
    cert = _finish(bt, fa_p)
    return prove_theorem(theory, key, name, target, prems, cert)
end
