# Algebra Phase 4B — Formal KernelChecked Vector Space & Linear Map Theorems.
#
# Reuses Phase 2A (`VectorSpace`, `LinearMap`), Phase 4A (`prove_module_hom_preserves_zero`,
# `prove_module_hom_preserves_neg`, `prove_module_kernel_add_closed`,
# `prove_module_kernel_scalar_closed`, `construct_formal_module_kernel`),
# and adds NEW KernelChecked theorems for Phase 4B:
#   - `prove_idempotent_image_kernel_zero`: P² = P ⇒ (v ∈ im(P) ∧ v ∈ ker(P) ⇒ v = 0)
#   - `prove_subspace_intersection_add_closed`: U, W closed under + ⇒ U ∩ W closed under +
#
# Every theorem here is verified by `SetSemantics.checked_proof` (`KernelChecked`).
# General finite-dimensional Rank-Nullity and Grassmann theorems remain computational
# certificates (not upgraded to KernelChecked) due to the finite-sequence/cardinality
# foundation boundary in SetSemantics.

# ---------------------------------------------------------------------------
# 1. Reused LinearMap Wrappers (Zero, Negation, Kernel Closure, ST0 Kernel)
# ---------------------------------------------------------------------------

prove_linear_map_preserves_zero(theory::TheorySnapshot, lm::LinearMap, add_W_lcancel::Theorem; kwargs...) =
    prove_module_hom_preserves_zero(theory, lm.module_hom, add_W_lcancel; kwargs...)

prove_linear_map_preserves_neg(theory::TheorySnapshot, lm::LinearMap, pres_zero_thm::Theorem, inv_uniq_W::Theorem; kwargs...) =
    prove_module_hom_preserves_neg(theory, lm.module_hom, pres_zero_thm, inv_uniq_W; kwargs...)

prove_linear_map_kernel_add_closed(theory::TheorySnapshot, lm::LinearMap; kwargs...) =
    prove_module_kernel_add_closed(theory, lm.module_hom; kwargs...)

prove_linear_map_kernel_scalar_closed(theory::TheorySnapshot, lm::LinearMap, zero_vec_W::Theorem; kwargs...) =
    prove_module_kernel_scalar_closed(theory, lm.module_hom, zero_vec_W; kwargs...)

construct_formal_linear_map_kernel(theory::TheorySnapshot, lm::LinearMap, zero_vec_W::Theorem; kwargs...) =
    construct_formal_module_kernel(theory, lm.module_hom, zero_vec_W; kwargs...)

# ---------------------------------------------------------------------------
# 2. NEW KernelChecked Theorem (V9): Idempotent P² = P ⇒ im(P) ∩ ker(P) = {0}
# ---------------------------------------------------------------------------

"""
    idempotent_map_formula(V_sym::Symbol, P_sym::Symbol) -> Formula

`∀v ∈ V, P(P(v)) =_V P(v)`.
"""
function idempotent_map_formula(V_sym, P_sym)
    return forall_in(V_sym, v ->
        element_equality_formula(V_sym, apply_term(P_sym, apply_term(P_sym, v)), apply_term(P_sym, v))
    )
end

"""
    idempotent_image_kernel_zero_formula(V_sym, P_sym, zero_sym) -> Formula

`∀v ∈ V, ((∃u ∈ V, P(u) =_V v) ∧ P(v) =_V 0_V(v)) → v =_V 0_V(v)`.
"""
function idempotent_image_kernel_zero_formula(V_sym, P_sym, zero_sym)
    return forall_in(V_sym, v ->
        implies_formula(
            and_formula(
                exists_in(V_sym, u -> element_equality_formula(V_sym, apply_term(P_sym, u), v)),
                element_equality_formula(V_sym, apply_term(P_sym, v), apply_term(zero_sym, v))
            ),
            element_equality_formula(V_sym, v, apply_term(zero_sym, v))
        )
    )
end

"""
    prove_idempotent_image_kernel_zero(theory::TheorySnapshot, V::AlgebraicCarrier,
        P_map::MapDeclaration, P_resp_ref::AdmissionAssumptionRef,
        zero_op::UnaryOperation, idemp_ev::AlgebraicEvidence; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 4B, V9):
For any total map `P : V → V` satisfying `∀v∈V, P(P(v)) =_V P(v)`,
`∀v∈V, ((∃u∈V, P(u) =_V v) ∧ P(v) =_V 0_V(v)) → v =_V 0_V(v)`.
"""
function prove_idempotent_image_kernel_zero(
        theory::TheorySnapshot,
        V::AlgebraicCarrier,
        P_map::MapDeclaration,
        P_resp_ref::AdmissionAssumptionRef,
        zero_op::UnaryOperation,
        idemp_ev::AlgebraicEvidence;
        key::String = "$(P_map.semantic_key).idempotent_im_ker_zero",
        name::String = "Idempotent operator image-kernel intersection is zero")
    _verify_carrier_in_theory(theory, V, "prove_idempotent_image_kernel_zero V")
    _verify_total_map_in_theory(theory, P_map, P_resp_ref, V.decl, V.decl, "P")
    V_sym = V.symbol
    P_sym = formal_symbol(P_map)
    z_sym = zero_op.op_sym

    idemp_f = idempotent_map_formula(V_sym, P_sym)
    _verify_evidence(theory, idemp_ev, idemp_f, "P idempotent")

    target = idempotent_image_kernel_zero_formula(V_sym, P_sym, z_sym)

    v_p = ParameterTerm("ikz_v", ObjectKind)
    u_w = ParameterTerm("ikz_u", ObjectKind)
    ctx = FormationContext(membership_formula(v_p, V_sym), membership_formula(u_w, V_sym))

    Pv = apply_term(P_sym, v_p; context=ctx)
    zv = apply_term(z_sym, v_p; context=ctx)
    Pu = apply_term(P_sym, u_w; context=ctx)
    PPu = apply_term(P_sym, Pu; context=ctx)

    f_imp = substitute_bound(target.body, v_p)

    # Premises: 1: idemp, 2: P_resp, 3: V.sym, 4: V.trans
    # Bound: 5: v∈V, 6: (∃u, P(u)=v) ∧ P(v)=0(v), 7: u∈V, 8: P(u)=v
    b = _CertBuilder()
    h_idemp = _hyp!(b, 1)
    h_Presp = _hyp!(b, 2)
    h_sym = _hyp!(b, 3)
    h_trans = _hyp!(b, 4)

    h_ant = _hyp!(b, 6)
    ex_u = _and_l!(b, h_ant)
    Pv_eq_zv = _and_r!(b, h_ant)

    Pu_eq_v = _hyp!(b, 8)
    # P(P(u)) = P(v) via P_resp
    PPu_eq_Pv = _map_resp!(b, h_Presp, Pu, v_p, Pu_eq_v)
    # P(P(u)) = P(u) via idemp(u)
    PPu_eq_Pu = _forall_elim!(b, h_idemp, u_w)

    # Chain: v = P(u) = P(P(u)) = P(v) = 0(v)
    v_eq_zv = _eq_chain!(b, h_trans, h_sym, [
        (v_p, Pu, :sym, Pu_eq_v),
        (Pu, PPu, :sym, PPu_eq_Pu),
        (PPu, Pv, PPu_eq_Pv),
        (Pv, zv, Pv_eq_zv),
    ])

    el_u = _exists_elim!(b, ex_u, u_w, v_eq_zv)
    node = _fa_i!(b, target, v_p, _imp_i!(b, f_imp.antecedent, el_u))

    prems = (
        _premise_for(idemp_ev),
        AdmissionAssumptionPremise(P_resp_ref),
        AdmissionAssumptionPremise(V.sym_ref),
        AdmissionAssumptionPremise(V.trans_ref),
    )
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end

# ---------------------------------------------------------------------------
# 3. NEW KernelChecked Theorem (V2): Intersection of Additive-Closed Predicates
# ---------------------------------------------------------------------------

"""
    binary_op_predicate_closed_formula(op::BinaryOperation, pred_sym::Symbol) -> Formula

`∀p ∈ P, (pred(π₁(p)) ∧ pred(π₂(p))) → pred(op(p))`.
"""
function binary_op_predicate_closed_formula(op::BinaryOperation, U_sym)
    P_sym = op.presentation.product_carrier.symbol
    return forall_in(P_sym, p ->
        implies_formula(
            and_formula(
                membership_formula(apply_term(op.presentation.proj1_sym, p), U_sym),
                membership_formula(apply_term(op.presentation.proj2_sym, p), U_sym)
            ),
            membership_formula(apply_term(op.op_sym, p), U_sym)
        )
    )
end

"""
    binary_op_intersection_closed_formula(op::BinaryOperation, U_sym, W_sym) -> Formula

`∀p ∈ P, ((π₁(p) ∈ U ∧ π₁(p) ∈ W) ∧ (π₂(p) ∈ U ∧ π₂(p) ∈ W)) → (op(p) ∈ U ∧ op(p) ∈ W)`.
"""
function binary_op_intersection_closed_formula(op::BinaryOperation, U_sym, W_sym)
    P_sym = op.presentation.product_carrier.symbol
    return forall_in(P_sym, p ->
        implies_formula(
            and_formula(
                and_formula(
                    membership_formula(apply_term(op.presentation.proj1_sym, p), U_sym),
                    membership_formula(apply_term(op.presentation.proj1_sym, p), W_sym)
                ),
                and_formula(
                    membership_formula(apply_term(op.presentation.proj2_sym, p), U_sym),
                    membership_formula(apply_term(op.presentation.proj2_sym, p), W_sym)
                )
            ),
            and_formula(
                membership_formula(apply_term(op.op_sym, p), U_sym),
                membership_formula(apply_term(op.op_sym, p), W_sym)
            )
        )
    )
end

"""
    prove_subspace_intersection_add_closed(theory::TheorySnapshot, op::BinaryOperation,
        predU, predW,
        U_closed_ev::AlgebraicEvidence, W_closed_ev::AlgebraicEvidence; key, name) -> (TheorySnapshot, Theorem)

NEW `KernelChecked` theorem (Phase 4B, V2):
If subspaces `U` and `W` (represented by predicates `predU`, `predW`) are each closed under
addition `op`, then their intersection `U ∩ W` (`predU(x) ∧ predW(x)`) is closed under `op`.
"""
function prove_subspace_intersection_add_closed(
        theory::TheorySnapshot,
        op::BinaryOperation,
        predU,
        predW,
        U_closed_ev::AlgebraicEvidence,
        W_closed_ev::AlgebraicEvidence;
        key::String = "subspace_intersection_add_closed",
        name::String = "Intersection of subspaces is closed under addition")
    fU = binary_op_predicate_closed_formula(op, predU)
    fW = binary_op_predicate_closed_formula(op, predW)
    _verify_evidence(theory, U_closed_ev, fU, "U additive closure")
    _verify_evidence(theory, W_closed_ev, fW, "W additive closure")

    target = binary_op_intersection_closed_formula(op, predU, predW)
    p_p = ParameterTerm("sia_p", ObjectKind)
    f_imp = substitute_bound(target.body, p_p)

    # Premises: 1: U_closed, 2: W_closed
    # Bound: 3: p∈P, 4: (U(x)∧W(x)) ∧ (U(y)∧W(y))
    b = _CertBuilder()
    h_U = _hyp!(b, 1)
    h_W = _hyp!(b, 2)
    h_ant = _hyp!(b, 4)

    h_x = _and_l!(b, h_ant)
    h_y = _and_r!(b, h_ant)
    Ux = _and_l!(b, h_x); Wx = _and_r!(b, h_x)
    Uy = _and_l!(b, h_y); Wy = _and_r!(b, h_y)

    Uz = _imp_elim!(b, _forall_elim!(b, h_U, p_p), _and_intro!(b, Ux, Uy))
    Wz = _imp_elim!(b, _forall_elim!(b, h_W, p_p), _and_intro!(b, Wx, Wy))
    concl = _and_intro!(b, Uz, Wz)

    node = _fa_i!(b, target, p_p, _imp_i!(b, f_imp.antecedent, concl))
    prems = (_premise_for(U_closed_ev), _premise_for(W_closed_ev))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end
