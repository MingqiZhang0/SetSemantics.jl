# JMC-GEN2-E: Fixed-Point Subalgebra — Generic Construction Case Study.
#
# Given ANY user-defined multi-sorted algebra A = (S, Σ, E) and an endomorphism
# f : A → A preserving all operations in Σ, defines the fixed-point predicate
#   Fix_s(x) := f_s(x) =_s x
# and automatically generates KernelChecked proofs of:
# 1. Fixed-point closure for every operation ω ∈ Σ (nullary, unary, binary, het-binary).
# 2. Induced relational operations via GEN2-C (`construct_relational_subalgebra`).
# 3. Equational identity inheritance via GEN2-D (`inherit_equational_identity`).

"""
    fixed_point_predicate(S_car::AlgebraicCarrier, f_op::UnaryOperation, x::FormalTerm) -> FormalFormula

Formula: `f_s(x) =_s x`.
"""
function fixed_point_predicate(S_car::AlgebraicCarrier, f_op::UnaryOperation, x::FormalTerm;
        context::Union{Nothing, FormationContext} = nothing)
    fx = context === nothing ? apply_term(f_op.op_sym, x) : apply_term(f_op.op_sym, x; context=context)
    return context === nothing ?
        element_equality_formula(S_car.symbol, fx, x) :
        element_equality_formula(S_car.symbol, fx, x; formation_context=context)
end

"""
    fixed_point_image_soundness_formula(inc::SubcarrierInclusion, f_op::UnaryOperation) -> FormalFormula

Direction 1: `∀h∈H_s, f_s(ι_s(h)) =_s ι_s(h)`.
"""
function fixed_point_image_soundness_formula(inc::SubcarrierInclusion, f_op::UnaryOperation)
    H = inc.sub_carrier; S = inc.parent_carrier; iota = inc.inclusion_op.op_sym
    return forall_in(H.symbol, h ->
        element_equality_formula(S.symbol,
            apply_term(f_op.op_sym, apply_term(iota, h)),
            apply_term(iota, h))
    )
end

"""
    fixed_point_image_completeness_formula(inc::SubcarrierInclusion, f_op::UnaryOperation) -> FormalFormula

Direction 2 (exact image): `∀x∈S_s, f_s(x) =_s x ⇒ ∃h∈H_s, ι_s(h) =_s x`.
"""
function fixed_point_image_completeness_formula(inc::SubcarrierInclusion, f_op::UnaryOperation)
    H = inc.sub_carrier; S = inc.parent_carrier; iota = inc.inclusion_op.op_sym
    return forall_in(S.symbol, x ->
        implies_formula(
            element_equality_formula(S.symbol, apply_term(f_op.op_sym, x), x),
            exists_in(H.symbol, h ->
                element_equality_formula(S.symbol, apply_term(iota, h), x)
            )
        )
    )
end

"""
    prove_fixed_point_closure(theory::TheorySnapshot, op::UniversalOperation,
        carrier_maps::AbstractDict{String, UnaryOperation},
        preservation_ev::AlgebraicEvidence,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        image_sound_evs::AbstractDict{String, <:AlgebraicEvidence},
        image_complete_evs::AbstractDict{String, <:AlgebraicEvidence};
        key, name) -> (TheorySnapshot, Theorem)

Automatically prove the `substructure_closure_obligations` formula for `op` on
the fixed-point sub-carriers `(H_s, ι_s)` of endomorphism `f`.
"""
function prove_fixed_point_closure(theory::TheorySnapshot, op::UniversalOperation,
        carrier_maps::AbstractDict{String, UnaryOperation},
        preservation_ev::AlgebraicEvidence,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        image_sound_evs::AbstractDict{String, <:AlgebraicEvidence},
        image_complete_evs::AbstractDict{String, <:AlgebraicEvidence};
        key::String = "gen2.fix_closure.$(operation_key(op))",
        name::String = "Fixed-point closure for $(operation_key(op))")
    sig = operation_signature(op)
    T_car = output_sort(sig)
    T_key = T_car.decl.semantic_key
    inc_T = inclusions[T_key]
    H_T = inc_T.sub_carrier; iota_T = inc_T.inclusion_op.op_sym
    f_T = carrier_maps[T_key]

    # Verify exact-image completeness for target sort
    _verify_evidence(theory, image_complete_evs[T_key],
        fixed_point_image_completeness_formula(inc_T, f_T),
        "prove_fixed_point_closure target image completeness")

    if op isa NullaryOperation
        T_sing = op.singleton.carrier.symbol
        target = forall_in(T_sing, tw ->
            exists_in(H_T.symbol, h ->
                element_equality_formula(T_car.symbol, apply_term(iota_T, h), apply_term(op.op_sym, tw))
            )
        )
        # preservation_ev: ∀tA,tB∈T_sing, f_T(c(tA)) = c(tB)
        prems = (_premise_for(preservation_ev), _premise_for(image_complete_evs[T_key]))
        b = _CertBuilder()
        tw = ParameterTerm("fc_tw", ObjectKind)
        ctx = FormationContext(membership_formula(tw, T_sing))
        c_tw = apply_term(op.op_sym, tw; context=ctx)
        fix_c = _forall_elim!(b, _forall_elim!(b, _hyp!(b, 1), tw), tw)
        ex_h = _imp_elim!(b, _forall_elim!(b, _hyp!(b, 2), c_tw), fix_c)
        root = _forall_intro!(b, target, tw, ex_h)
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    elseif op isa UnaryOperation
        A_car = op.source_carrier; A_key = A_car.decl.semantic_key
        inc_A = inclusions[A_key]; H_A = inc_A.sub_carrier; iota_A = inc_A.inclusion_op.op_sym
        f_A = carrier_maps[A_key]
        _verify_evidence(theory, image_sound_evs[A_key],
            fixed_point_image_soundness_formula(inc_A, f_A),
            "prove_fixed_point_closure source image soundness")
        target = forall_in(H_A.symbol, h1 ->
            exists_in(H_T.symbol, h_out ->
                element_equality_formula(T_car.symbol,
                    apply_term(iota_T, h_out),
                    apply_term(op.op_sym, apply_term(iota_A, h1)))
            )
        )
        prems = (
            AdmissionAssumptionPremise(T_car.trans_ref),
            AdmissionAssumptionPremise(op.op_resp_ref),
            _premise_for(preservation_ev),
            _premise_for(image_sound_evs[A_key]),
            _premise_for(image_complete_evs[T_key])
        )
        b = _CertBuilder()
        h1 = ParameterTerm("fc_h1", ObjectKind)
        ctx = FormationContext(membership_formula(h1, H_A.symbol))
        ia_h1 = apply_term(iota_A, h1; context=ctx)
        fa_ia = apply_term(f_A.op_sym, ia_h1; context=ctx)
        op_ia = apply_term(op.op_sym, ia_h1; context=ctx)
        op_fa = apply_term(op.op_sym, fa_ia; context=ctx)
        ft_op = apply_term(f_T.op_sym, op_ia; context=ctx)

        pres_n = _forall_elim!(b, _hyp!(b, 3), ia_h1) # f_T(op(ιA(h1))) = op(f_A(ιA(h1)))
        fix_h1 = _forall_elim!(b, _hyp!(b, 4), h1)    # f_A(ιA(h1)) = ιA(h1)
        resp_n = _map_resp!(b, _hyp!(b, 2), fa_ia, ia_h1, fix_h1)
        fix_op = _eq_trans!(b, _hyp!(b, 1), ft_op, op_fa, op_ia, pres_n, resp_n)
        ex_h = _imp_elim!(b, _forall_elim!(b, _hyp!(b, 5), op_ia), fix_op)
        root = _forall_intro!(b, target, h1, ex_h)
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
        A_car = sig.input_sorts[1]; B_car = sig.input_sorts[2]
        A_key = A_car.decl.semantic_key; B_key = B_car.decl.semantic_key
        inc_A = inclusions[A_key]; inc_B = inclusions[B_key]
        H_A = inc_A.sub_carrier; H_B = inc_B.sub_carrier
        iota_A = inc_A.inclusion_op.op_sym; iota_B = inc_B.inclusion_op.op_sym
        f_A = carrier_maps[A_key]; f_B = carrier_maps[B_key]
        P_sym = op.presentation.product_carrier.symbol
        p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym

        _verify_evidence(theory, image_sound_evs[A_key],
            fixed_point_image_soundness_formula(inc_A, f_A),
            "prove_fixed_point_closure left image soundness")
        _verify_evidence(theory, image_sound_evs[B_key],
            fixed_point_image_soundness_formula(inc_B, f_B),
            "prove_fixed_point_closure right image soundness")

        target = forall_in(H_A.symbol, h1 ->
            forall_in(H_B.symbol, h2 ->
                forall_in(P_sym, p ->
                    implies_formula(
                        and_formula(
                            element_equality_formula(A_car.symbol, apply_term(p1_s, p), apply_term(iota_A, h1)),
                            element_equality_formula(B_car.symbol, apply_term(p2_s, p), apply_term(iota_B, h2))
                        ),
                        exists_in(H_T.symbol, h_out ->
                            element_equality_formula(T_car.symbol, apply_term(iota_T, h_out), apply_term(op.op_sym, p))
                        )
                    )
                )
            )
        )
        # preservation_ev: ∀p,q∈P, (p1(q)=fA(p1(p)) ∧ p2(q)=fB(p2(p))) ⇒ fT(op(p))=op(q)
        # Take q := p! We prove p1(p) = fA(p1(p)) via p1(p) = ιA(h1) = fA(ιA(h1)) = fA(p1(p))!
        prems = (
            AdmissionAssumptionPremise(A_car.sym_ref),
            AdmissionAssumptionPremise(A_car.trans_ref),
            AdmissionAssumptionPremise(B_car.sym_ref),
            AdmissionAssumptionPremise(B_car.trans_ref),
            AdmissionAssumptionPremise(f_A.op_resp_ref),
            AdmissionAssumptionPremise(f_B.op_resp_ref),
            _premise_for(preservation_ev),
            _premise_for(image_sound_evs[A_key]),
            _premise_for(image_sound_evs[B_key]),
            _premise_for(image_complete_evs[T_key])
        )
        b = _CertBuilder()
        h1 = ParameterTerm("fc_h1", ObjectKind)
        h2 = ParameterTerm("fc_h2", ObjectKind)
        pw = ParameterTerm("fc_p", ObjectKind)
        # hyps: 1..10=prems, 11=h1, 12=h2, 13=pw, 14=(p1(pw)=ιA(h1) ∧ p2(pw)=ιB(h2))
        fa1 = target; fa2 = substitute_bound(fa1.body, h1); fa3 = substitute_bound(fa2.body, h2)
        imp_f = substitute_bound(fa3.body, pw)
        ctx = FormationContext(membership_formula(h1, H_A.symbol),
            membership_formula(h2, H_B.symbol), membership_formula(pw, P_sym))
        p1p = apply_term(p1_s, pw; context=ctx); p2p = apply_term(p2_s, pw; context=ctx)
        ia1 = apply_term(iota_A, h1; context=ctx); ib2 = apply_term(iota_B, h2; context=ctx)
        fa_p1p = apply_term(f_A.op_sym, p1p; context=ctx); fb_p2p = apply_term(f_B.op_sym, p2p; context=ctx)
        fa_ia1 = apply_term(f_A.op_sym, ia1; context=ctx); fb_ib2 = apply_term(f_B.op_sym, ib2; context=ctx)

        h_p1 = _and_l!(b, _hyp!(b, 14)); h_p2 = _and_r!(b, _hyp!(b, 14))
        fix1 = _forall_elim!(b, _hyp!(b, 8), h1)  # fA(ιA(h1)) = ιA(h1)
        fix2 = _forall_elim!(b, _hyp!(b, 9), h2)  # fB(ιB(h2)) = ιB(h2)
        fa_eq = _map_resp!(b, _hyp!(b, 5), p1p, ia1, h_p1) # fA(p1(p)) = fA(ιA(h1))
        fb_eq = _map_resp!(b, _hyp!(b, 6), p2p, ib2, h_p2) # fB(p2(p)) = fB(ιB(h2))

        p1_fix = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (p1p, ia1, h_p1),
            (ia1, fa_ia1, :sym, fix1),
            (fa_ia1, fa_p1p, :sym, fa_eq)
        ])
        p2_fix = _eq_chain!(b, _hyp!(b, 4), _hyp!(b, 3), [
            (p2p, ib2, h_p2),
            (ib2, fb_ib2, :sym, fix2),
            (fb_ib2, fb_p2p, :sym, fb_eq)
        ])
        fix_op = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 7), pw), pw),
            _and_intro!(b, p1_fix, p2_fix))
        op_p = apply_term(op.op_sym, pw; context=ctx)
        ex_h = _imp_elim!(b, _forall_elim!(b, _hyp!(b, 10), op_p), fix_op)
        root = _forall_intro!(b, fa1, h1, _forall_intro!(b, fa2, h2,
            _forall_intro!(b, fa3, pw, _imp_intro!(b, imp_f.antecedent, ex_h))))
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    end
    error("Unsupported operation in prove_fixed_point_closure: $(typeof(op))")
end
