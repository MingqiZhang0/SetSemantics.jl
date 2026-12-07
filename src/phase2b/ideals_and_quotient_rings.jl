# Algebra Phase 2B — Part V: Left Ideals, Right Ideals, Two-Sided Ideals,
# Ideal-Induced Ring Congruences & Universal Quotient Rings.
#
# All quotient carriers, quotient operations, and equational law inheritance are
# delegated to ST3 `construct_quotient_algebra`. No hand-written quotient engine.

# ===========================================================================
# 1. Universal Quotient Projection Homomorphism Theorem (Structure-Agnostic!)
# ===========================================================================

"""
    quotient_projection_preservation_formula(qalg::QualifiedQuotientAlgebra,
        op::RelationalOperation) -> FormalFormula

For any parent `RelationalOperation` `ω : S1 × ... × Sn ↝ T` and its quotient
operation `ω̄ = qalg.op_map[ok]`, returns the homomorphism preservation formula:
    `∀x1∈S1, ..., ∀xn∈Sn, ∀v∈T, M_ω(x1,...,xn, v) ⇒ M_{ω̄}(q1(x1),...,qn(xn), qT(v))`.
"""
function quotient_projection_preservation_formula(
        qalg::QualifiedQuotientAlgebra, op::RelationalOperation)
    sig = op.signature
    n = arity(sig)
    T = output_sort(sig)
    q_op = qalg.op_map[operation_key(op)]
    pr_T = qalg.projections[T.decl.semantic_key]
    pi_T = pr_T.proj_op.op_sym

    function _build(idx::Int, xs::Vector{FormalTerm}, ctx::Union{Nothing, FormationContext})
        if idx > n
            return forall_in(T.symbol; name=:v, kind=ObjectKind, context=ctx) do v, ctx_v
                q_xs = FormalTerm[
                    apply_term(qalg.projections[sig.input_sorts[i].decl.semantic_key].proj_op.op_sym,
                        xs[i]; context=ctx_v) for i in 1:n]
                q_v = apply_term(pi_T, v; context=ctx_v)
                implies_formula(
                    instantiate_relation_schema(op.rel_schema, xs, v; context=ctx_v),
                    instantiate_relation_schema(q_op.rel_schema, q_xs, q_v; context=ctx_v))
            end
        end
        Si = sig.input_sorts[idx]
        return forall_in(Si.symbol; name=Symbol("x", idx), kind=ObjectKind, context=ctx) do xi, ctx_i
            _build(idx + 1, vcat(xs, FormalTerm[xi]), ctx_i)
        end
    end
    return _build(1, FormalTerm[], nothing)
end

"""
    prove_quotient_projection_preservation(theory::TheorySnapshot,
        qalg::QualifiedQuotientAlgebra, op::RelationalOperation;
        key, name) -> (TheorySnapshot, Theorem)

Universally prove (for ANY operation of ANY arity in ANY `QualifiedQuotientAlgebra`)
that the canonical quotient projection `q` preserves `op` as a `KernelChecked` theorem.
"""
function prove_quotient_projection_preservation(
        theory::TheorySnapshot,
        qalg::QualifiedQuotientAlgebra,
        op::RelationalOperation;
        key::String = "p2b.qproj_pres.$(operation_key(op))",
        name::String = "Canonical projection preserves $(operation_key(op))")
    sig = op.signature
    n = arity(sig)
    T = output_sort(sig)
    q_op = qalg.op_map[operation_key(op)]
    target = quotient_projection_preservation_formula(qalg, op)

    prems = Any[]
    q_refl_idx = Dict{String, Int}()
    for c in unique(vcat(collect(sig.input_sorts), [T]))
        ck = c.decl.semantic_key
        Qc = qalg.projections[ck].quotient_carrier
        push!(prems, AdmissionAssumptionPremise(Qc.refl_ref))
        q_refl_idx[ck] = length(prems)
    end

    b = _CertBuilder()
    xs = ParameterTerm[ParameterTerm("qpp_x_$(i)", ObjectKind) for i in 1:n]
    vv = ParameterTerm("qpp_v", ObjectKind)
    ctx_mems = FormalFormula[membership_formula(xs[i], sig.input_sorts[i].symbol) for i in 1:n]
    push!(ctx_mems, membership_formula(vv, T.symbol))
    ctx = FormationContext(ctx_mems...)

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target
    for i in 1:n
        push!(fa_stack, (cur_f, xs[i]))
        cur_f = substitute_bound(cur_f.body, xs[i])
    end
    push!(fa_stack, (cur_f, vv))
    imp_f = substitute_bound(cur_f.body, vv)::ImpliesFormula

    # hyp index of antecedent M_ω(xs..., vv)
    h_ma = _hyp!(b, length(prems) + n + 2)

    q_xs = FormalTerm[
        apply_term(qalg.projections[sig.input_sorts[i].decl.semantic_key].proj_op.op_sym,
            xs[i]; context=ctx) for i in 1:n]
    q_v = apply_term(qalg.projections[T.decl.semantic_key].proj_op.op_sym, vv; context=ctx)

    h_qv_refl = _eq_refl!(b, _hyp!(b, q_refl_idx[T.decl.semantic_key]), q_v)
    m_core = _and_i!(b, h_ma, h_qv_refl)
    inner = if n == 0
        m_core
    else
        peqs = Int[_eq_refl!(b, _hyp!(b, q_refl_idx[sig.input_sorts[i].decl.semantic_key]), q_xs[i]) for i in 1:n]
        _and_i!(b, _pack_left_and!(b, peqs), m_core)
    end

    mq_f = instantiate_relation_schema(q_op.rel_schema, q_xs, q_v; context=ctx)
    ex_fs = FormalFormula[]
    cf = mq_f
    for i in 1:n
        push!(ex_fs, cf)
        cf = substitute_bound(cf.body, xs[i])
    end
    node = _ex_i!(b, cf, vv, inner)
    for i in n:-1:1
        node = _ex_i!(b, ex_fs[i], xs[i], node)
    end

    node = _imp_i!(b, imp_f.antecedent, node)
    for i in length(fa_stack):-1:1
        node = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], node)
    end
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, Tuple(prems), _finish(b, node)))
end

# ===========================================================================
# 2. Left Ideal, Right Ideal, Two-Sided Ideal Formulas & Descriptors
# ===========================================================================

"""
    ideal_left_absorption_formula(R::Ring, I_car::AlgebraicCarrier, incl_sym::FormalTerm)

Formula: `∀r∈R, ∀i∈I, ∀p∈P_·, (p1(p) =_R r ∧ p2(p) =_R ι(i)) ⇒ ∃j∈I, ι(j) =_R mul(p)`.
"""
function ideal_left_absorption_formula(R::Ring, I_car::AlgebraicCarrier, incl_sym::FormalTerm)
    mul_op = multiplicative_operation(R)
    SR = algebra_carrier(R).symbol
    Pm = mul_op.presentation.product_carrier.symbol
    p1 = mul_op.presentation.proj1_sym; p2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    return forall_in(SR, r ->
        forall_in(I_car.symbol, i ->
            forall_in(Pm, p ->
                implies_formula(
                    and_formula(
                        element_equality_formula(SR, apply_term(p1, p), r),
                        element_equality_formula(SR, apply_term(p2, p), apply_term(incl_sym, i))),
                    exists_in(I_car.symbol, j ->
                        element_equality_formula(SR, apply_term(incl_sym, j), apply_term(mul, p)))))))
end

"""
    ideal_right_absorption_formula(R::Ring, I_car::AlgebraicCarrier, incl_sym::FormalTerm)

Formula: `∀i∈I, ∀r∈R, ∀p∈P_·, (p1(p) =_R ι(i) ∧ p2(p) =_R r) ⇒ ∃j∈I, ι(j) =_R mul(p)`.
"""
function ideal_right_absorption_formula(R::Ring, I_car::AlgebraicCarrier, incl_sym::FormalTerm)
    mul_op = multiplicative_operation(R)
    SR = algebra_carrier(R).symbol
    Pm = mul_op.presentation.product_carrier.symbol
    p1 = mul_op.presentation.proj1_sym; p2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    return forall_in(I_car.symbol, i ->
        forall_in(SR, r ->
            forall_in(Pm, p ->
                implies_formula(
                    and_formula(
                        element_equality_formula(SR, apply_term(p1, p), apply_term(incl_sym, i)),
                        element_equality_formula(SR, apply_term(p2, p), r)),
                    exists_in(I_car.symbol, j ->
                        element_equality_formula(SR, apply_term(incl_sym, j), apply_term(mul, p)))))))
end

struct LeftIdeal
    parent_ring::Ring
    additive_subgroup::SubgroupStructure
    left_absorption::AlgebraicEvidence

    function LeftIdeal(::_AlgebraToken, parent_ring::Ring,
            additive_subgroup::SubgroupStructure, left_absorption::AlgebraicEvidence)
        return new(parent_ring, additive_subgroup, left_absorption)
    end
end

struct RightIdeal
    parent_ring::Ring
    additive_subgroup::SubgroupStructure
    right_absorption::AlgebraicEvidence

    function RightIdeal(::_AlgebraToken, parent_ring::Ring,
            additive_subgroup::SubgroupStructure, right_absorption::AlgebraicEvidence)
        return new(parent_ring, additive_subgroup, right_absorption)
    end
end

struct TwoSidedIdeal
    parent_ring::Ring
    additive_subgroup::SubgroupStructure
    left_absorption::AlgebraicEvidence
    right_absorption::AlgebraicEvidence

    function TwoSidedIdeal(::_AlgebraToken, parent_ring::Ring,
            additive_subgroup::SubgroupStructure,
            left_absorption::AlgebraicEvidence, right_absorption::AlgebraicEvidence)
        return new(parent_ring, additive_subgroup, left_absorption, right_absorption)
    end
end

function _verify_ideal_additive_subgroup(theory::TheorySnapshot, R::Ring, sg::SubgroupStructure, label::String)
    _verify_ring_in_theory(theory, R, "$(label) parent ring")
    _verify_subgroup_in_theory(theory, sg, "$(label) additive subgroup")
    structure_identity(sg.parent_group) == structure_identity(forget_to_group(R.additive)) ||
        throw(ArgumentError("$(label): additive subgroup parent group does not match R.additive"))
    return sg
end

function left_ideal(theory::TheorySnapshot, R::Union{Ring, UnitalRing, CommutativeRing},
        add_sg::SubgroupStructure, left_abs_ev::AlgebraicEvidence)
    br = forget_to_ring(R)
    _verify_ideal_additive_subgroup(theory, br, add_sg, "LeftIdeal")
    _verify_evidence(theory, left_abs_ev,
        ideal_left_absorption_formula(br, add_sg.carrier, add_sg.inclusion_sym),
        "LeftIdeal left absorption")
    return LeftIdeal(_AlgebraToken(), br, add_sg, left_abs_ev)
end

function right_ideal(theory::TheorySnapshot, R::Union{Ring, UnitalRing, CommutativeRing},
        add_sg::SubgroupStructure, right_abs_ev::AlgebraicEvidence)
    br = forget_to_ring(R)
    _verify_ideal_additive_subgroup(theory, br, add_sg, "RightIdeal")
    _verify_evidence(theory, right_abs_ev,
        ideal_right_absorption_formula(br, add_sg.carrier, add_sg.inclusion_sym),
        "RightIdeal right absorption")
    return RightIdeal(_AlgebraToken(), br, add_sg, right_abs_ev)
end

function two_sided_ideal(theory::TheorySnapshot, R::Union{Ring, UnitalRing, CommutativeRing},
        add_sg::SubgroupStructure,
        left_abs_ev::AlgebraicEvidence, right_abs_ev::AlgebraicEvidence)
    br = forget_to_ring(R)
    _verify_ideal_additive_subgroup(theory, br, add_sg, "TwoSidedIdeal")
    _verify_evidence(theory, left_abs_ev,
        ideal_left_absorption_formula(br, add_sg.carrier, add_sg.inclusion_sym),
        "TwoSidedIdeal left absorption")
    _verify_evidence(theory, right_abs_ev,
        ideal_right_absorption_formula(br, add_sg.carrier, add_sg.inclusion_sym),
        "TwoSidedIdeal right absorption")
    return TwoSidedIdeal(_AlgebraToken(), br, add_sg, left_abs_ev, right_abs_ev)
end

# ===========================================================================
# 3. Ideal-Induced Ring Congruence (Non-Commutative!)
# ===========================================================================

"""
    ideal_congruence_schema(R::Ring, I::TwoSidedIdeal) -> FormalFormula

Relation schema for `a ~_I b := a - b ∈ I`, i.e.:
    `∀a,b∈R, ∃i∈I, ∃p∈P_+, (p1(p) =_R a ∧ p2(p) =_R -b) ∧ add(p) =_R ι(i)`.
"""
function ideal_congruence_schema(R::Union{Ring, UnitalRing, CommutativeRing}, I::TwoSidedIdeal)
    br = forget_to_ring(R)
    SR = algebra_carrier(br)
    add_op = additive_operation(br)
    Pa = add_op.presentation.product_carrier
    p1 = add_op.presentation.proj1_sym; p2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    neg = neg_sym(br)
    I_car = I.additive_subgroup.carrier
    iota = I.additive_subgroup.inclusion_sym
    sig = OperationSignature((SR,), SR)
    return build_relation_schema(sig, (a, b) ->
        exists_in(I_car.symbol, i ->
            exists_in(Pa.symbol, p ->
                and_formula(
                    and_formula(
                        element_equality_formula(SR.symbol, apply_term(p1, p), a),
                        element_equality_formula(SR.symbol, apply_term(p2, p), apply_term(neg, b))),
                    element_equality_formula(SR.symbol, apply_term(add, p), apply_term(iota, i))))))
end

"""
    _prove_ideal_congruence_refl(theory, R, I, rel_schema; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of reflexivity: `∀a∈R, a ~_I a` (since `a + (-a) = 0 ∈ I`).
"""
function _prove_ideal_congruence_refl(theory::TheorySnapshot, br::Ring, I::TwoSidedIdeal,
        rel_schema::FormalFormula; key::String, name::String)
    SR = algebra_carrier(br)
    add_op = additive_operation(br)
    Pa = add_op.presentation.product_carrier
    p1 = add_op.presentation.proj1_sym; p2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    neg = neg_sym(br); zero = zero_sym(br)
    I_car = I.additive_subgroup.carrier; iota = I.additive_subgroup.inclusion_sym

    target = SetSemantics._quotient_reflexivity_formula(SR.symbol, ObjectKind, rel_schema)
    prems = (
        AdmissionAssumptionPremise(SR.sym_ref),
        AdmissionAssumptionPremise(SR.trans_ref),
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_exists)),
        AdmissionAssumptionPremise(br.additive.group.inverse_resp_ref),
        _premise_for(br.additive.group.right_inverse),
        _premise_for(I.additive_subgroup.contains_identity),
    )
    b = _CertBuilder()
    av = ParameterTerm("icr_a", ObjectKind)
    iv = ParameterTerm("icr_i", ObjectKind)
    pv = ParameterTerm("icr_p", ObjectKind)
    ctx = FormationContext(membership_formula(av, SR.symbol), membership_formula(iv, I_car.symbol),
        membership_formula(pv, Pa.symbol))
    # prems: 1=sym, 2=trans, 3=pair_exists, 4=neg_resp, 5=right_inv, 6=I_has_0
    # hyps: 7=a∈R; ExistsElim(I_has_0, iv): 8=iv∈I, 9=(∀x∈R, ι(iv)=0(x))
    # ExistsElim(pair_exists(a, -a), pv): 10=pv∈Pa, 11=(p1(pv)=a ∧ p2(pv)=-a)
    nega = apply_term(neg, av; context=ctx)
    p1p = apply_term(p1, pv; context=ctx); p2p = apply_term(p2, pv; context=ctx); addp = apply_term(add, pv; context=ctx)
    negp1 = apply_term(neg, p1p; context=ctx)
    zp1 = apply_term(zero, p1p; context=ctx)
    ii = apply_term(iota, iv; context=ctx)

    h_p1_a = _and_l!(b, _hyp!(b, 11)); h_p2_na = _and_r!(b, _hyp!(b, 11))
    h_np1_na = _map_resp!(b, _hyp!(b, 4), p1p, av, h_p1_a)
    h_p2_np1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p2p, nega, h_p2_na), (nega, negp1, :sym, h_np1_na)])
    h_add_zp1 = _imp_e!(b, _fa_e!(b, _hyp!(b, 5), pv), h_p2_np1)
    h_ii_zp1 = _fa_e!(b, _hyp!(b, 9), p1p)
    h_add_ii = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(addp, zp1, h_add_zp1), (zp1, ii, :sym, h_ii_zp1)])

    ex_i_f = substitute_bound(target.body, av)
    ex_p_f = substitute_bound(ex_i_f.body, iv)
    h_ex_p = _fa_e!(b, _fa_e!(b, _hyp!(b, 3), av), nega)
    node = _fa_i!(b, target, av,
        _ex_e!(b, _hyp!(b, 6), iv,
            _ex_e!(b, h_ex_p, pv,
                _ex_i!(b, ex_i_f, iv,
                    _ex_i!(b, ex_p_f, pv, _and_i!(b, _hyp!(b, 11), h_add_ii))))))
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

"""
    _prove_ideal_congruence_eq_compat(theory, R, I, rel_schema; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof that `a =_R b ⇒ a ~_I b`.
"""
function _prove_ideal_congruence_eq_compat(theory::TheorySnapshot, br::Ring, I::TwoSidedIdeal,
        rel_schema::FormalFormula, refl_thm::Theorem; key::String, name::String)
    SR = algebra_carrier(br)
    add_op = additive_operation(br)
    Pa = add_op.presentation.product_carrier
    p1 = add_op.presentation.proj1_sym; p2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    neg = neg_sym(br)
    I_car = I.additive_subgroup.carrier

    target = SetSemantics._quotient_eq_compat_formula(SR.symbol, ObjectKind, rel_schema)
    prems = (
        AdmissionAssumptionPremise(SR.trans_ref),
        AdmissionAssumptionPremise(br.additive.group.inverse_resp_ref),
        TheoremPremise(declaration_ref(refl_thm)),
    )
    b = _CertBuilder()
    av = ParameterTerm("ice_a", ObjectKind); bv = ParameterTerm("ice_b", ObjectKind)
    iv = ParameterTerm("ice_i", ObjectKind); pv = ParameterTerm("ice_p", ObjectKind)
    ctx = FormationContext(membership_formula(av, SR.symbol), membership_formula(bv, SR.symbol),
        membership_formula(iv, I_car.symbol), membership_formula(pv, Pa.symbol))
    # prems: 1=trans, 2=neg_resp, 3=refl
    # hyps: 4=a, 5=b, 6=(a=b); ExistsElim(refl(a), iv): 7=iv, 8=(∃p,...); ExistsElim(pv): 9=pv, 10=((p1=a ∧ p2=-a) ∧ add=ι(i))
    p2p = apply_term(p2, pv; context=ctx)
    nega = apply_term(neg, av; context=ctx); negb = apply_term(neg, bv; context=ctx)
    h_na_nb = _map_resp!(b, _hyp!(b, 2), av, bv, _hyp!(b, 6))
    h_p2_nb = _eq_trans!(b, _hyp!(b, 1), p2p, nega, negb, _and_r!(b, _and_l!(b, _hyp!(b, 10))), h_na_nb)
    h_body = _and_i!(b, _and_i!(b, _and_l!(b, _and_l!(b, _hyp!(b, 10))), h_p2_nb), _and_r!(b, _hyp!(b, 10)))

    fa_a = target; fa_b = substitute_bound(fa_a.body, av); imp_f = substitute_bound(fa_b.body, bv)
    ex_i_f = imp_f.consequent
    ex_p_f = substitute_bound(ex_i_f.body, iv)
    node = _fa_i!(b, fa_a, av, _fa_i!(b, fa_b, bv, _imp_i!(b, imp_f.antecedent,
        _ex_e!(b, _fa_e!(b, _hyp!(b, 3), av), iv,
            _ex_e!(b, _hyp!(b, 8), pv,
                _ex_i!(b, ex_i_f, iv, _ex_i!(b, ex_p_f, pv, h_body)))))))
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

"""
    QualifiedQuotientRing

Qualified descriptor for a quotient ring `Q = R / I` constructed via ST3
`construct_quotient_algebra` from a `Ring` / `UnitalRing` / `CommutativeRing` `R`
and a `TwoSidedIdeal` `I`.
"""
struct QualifiedQuotientRing
    parent_ring::Union{Ring, UnitalRing, CommutativeRing}
    ideal::TwoSidedIdeal
    parent_spec::GenerativeTheorySpec
    parent_ops::NamedTuple
    congruence_schema::FormalFormula
    quotient_algebra::QualifiedQuotientAlgebra
    projection::QuotientProjection
    proj_hom_theorems::Dict{String, Theorem}
end

"""
    _prove_constant_op_congruence(theory, S, rel_schema, const_op, const_ev, refl_ev; key, name)
        -> (TheorySnapshot, Theorem)

Universally prove `congruence_obligation_formula(const_rel_op, Dict(S => rel_schema))`
for a constant unary operation `c : S → S` (such as `0_R`, `1_R`, or `e_G`) from
`constant_map_formula(S, c)` and `refl_ev` + `eq_compat_ev`.
"""
function _prove_constant_op_congruence(
        theory::TheorySnapshot,
        S::AlgebraicCarrier,
        rel_schema::FormalFormula,
        const_rel::RelationalOperation,
        const_sym::FormalTerm,
        const_ev::AlgebraicEvidence,
        eq_compat_ev::AlgebraicEvidence;
        key::String, name::String)
    rel_schemas = Dict(S.decl.semantic_key => rel_schema)
    target = congruence_obligation_formula(const_rel, rel_schemas)
    # target: ∀x1,x2∈S, ∀y1,y2∈S, (E(x1,x2) ∧ (y1 = c(x1) ∧ y2 = c(x2))) ⇒ E(y1,y2)
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        _premise_for(const_ev),
        _premise_for(eq_compat_ev),
    )
    b = _CertBuilder()
    x1 = ParameterTerm("cc_x1", ObjectKind); x2 = ParameterTerm("cc_x2", ObjectKind)
    y1 = ParameterTerm("cc_y1", ObjectKind); y2 = ParameterTerm("cc_y2", ObjectKind)
    ctx = FormationContext(
        membership_formula(x1, S.symbol), membership_formula(x2, S.symbol),
        membership_formula(y1, S.symbol), membership_formula(y2, S.symbol))
    # prems: 1=sym, 2=trans, 3=const_ev, 4=eq_compat
    # hyps: 5=x1, 6=x2, 7=y1, 8=y2, 9=ant
    h_ant = _hyp!(b, 9)
    h_y1 = _and_l!(b, _and_r!(b, h_ant))
    h_y2 = _and_r!(b, _and_r!(b, h_ant))
    cx1 = apply_term(const_sym, x1; context=ctx)
    cx2 = apply_term(const_sym, x2; context=ctx)
    h_cx = _fa_e!(b, _fa_e!(b, _hyp!(b, 3), x1), x2)
    h_y_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(y1, cx1, h_y1), (cx1, cx2, h_cx), (cx2, y2, :sym, h_y2)])
    h_E = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 4), y1), y2), h_y_eq)
    f1 = target; f2 = substitute_bound(f1.body, x1); f3 = substitute_bound(f2.body, x2)
    f4 = substitute_bound(f3.body, y1); imp_f = substitute_bound(f4.body, y2)
    node = _fa_i!(b, f1, x1, _fa_i!(b, f2, x2, _fa_i!(b, f3, y1, _fa_i!(b, f4, y2,
        _imp_i!(b, imp_f.antecedent, h_E)))))
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

"""
    quotient_ring(theory::TheorySnapshot, R::Union{Ring, UnitalRing, CommutativeRing},
        I::TwoSidedIdeal,
        sym_ev::AlgebraicEvidence, trans_ev::AlgebraicEvidence,
        add_cong_ev::AlgebraicEvidence, neg_cong_ev::AlgebraicEvidence,
        mul_cong_ev::AlgebraicEvidence;
        key_prefix, name) -> (TheorySnapshot, QualifiedQuotientRing)

Construct the universal quotient ring `Q = R / I` by:
1. Bridging `R` to a `GenerativeTheorySpec` via `ring_to_generative_spec`.
2. Automatically proving `refl`, `eq_compat`, `zero_cong`, and (if unital) `one_cong`
   as `KernelChecked` theorems, and verifying `sym`, `trans`, `add_cong`, `neg_cong`, `mul_cong`.
3. Delegating quotient carrier, quotient operations, and pure equational ring law
   inheritance to ST3 `construct_quotient_algebra`.
4. Automatically proving that the canonical projection `q : R → R/I` preserves every
   ring operation (`+`, `·`, `-`, `0`, and `1` if unital) as `KernelChecked` theorems.
"""
function quotient_ring(
        theory::TheorySnapshot,
        R::Union{Ring, UnitalRing, CommutativeRing},
        I::TwoSidedIdeal,
        sym_ev::AlgebraicEvidence,
        trans_ev::AlgebraicEvidence,
        add_cong_ev::AlgebraicEvidence,
        neg_cong_ev::AlgebraicEvidence,
        mul_cong_ev::AlgebraicEvidence;
        key_prefix::String = "p2b.qring.$(algebra_carrier(R).decl.semantic_key)",
        name::String = "QuotientRing($(algebra_carrier(R).decl.display_name))")
    br = forget_to_ring(R)
    S = algebra_carrier(br)
    sk = S.decl.semantic_key

    # 1. Bridge R -> GenerativeTheorySpec
    t, pspec, pops = ring_to_generative_spec(theory, R; key_prefix="$(key_prefix).src")

    # 2. Ideal congruence schema + automatic KernelChecked refl, eq_compat, zero_cong, one_cong
    rel_schema = ideal_congruence_schema(br, I)
    t, refl_thm = _prove_ideal_congruence_refl(t, br, I, rel_schema;
        key="$(key_prefix).cong.refl", name="$(name) Congruence Refl")
    t, eqc_thm = _prove_ideal_congruence_eq_compat(t, br, I, rel_schema, refl_thm;
        key="$(key_prefix).cong.eq_compat", name="$(name) Congruence EqCompat")
    t, zero_cong_thm = _prove_constant_op_congruence(t, S, rel_schema, pops.zero,
        zero_sym(br), br.additive.group.monoid.identity_constant, eqc_thm;
        key="$(key_prefix).cong.zero", name="$(name) Zero Congruence")

    equiv_data = Dict{String, NamedTuple}(
        sk => (rel_schema=rel_schema, refl_ev=refl_thm, sym_ev=sym_ev, trans_ev=trans_ev, eq_compat_ev=eqc_thm)
    )
    cong_evs = Dict{String, AlgebraicEvidence}(
        operation_key(pops.add) => add_cong_ev,
        operation_key(pops.zero) => zero_cong_thm,
        operation_key(pops.neg) => neg_cong_ev,
        operation_key(pops.mul) => mul_cong_ev,
    )
    if pops.one !== nothing
        ur = R isa CommutativeRing ? R.unital_ring : R
        t, one_cong_thm = _prove_constant_op_congruence(t, S, rel_schema, pops.one,
            one_sym(ur), ur.multiplicative_monoid.identity_constant, eqc_thm;
            key="$(key_prefix).cong.one", name="$(name) One Congruence")
        cong_evs[operation_key(pops.one)] = one_cong_thm
    end

    # 3. Delegate to ST3 universal quotient algebra construction!
    t, qalg = construct_quotient_algebra(t, pspec, equiv_data, cong_evs;
        key_prefix="$(key_prefix).st3", name=name)

    # 4. Universally prove canonical projection q : R → R/I preserves every ring operation
    proj_hom = Dict{String, Theorem}()
    for op in pspec.operations
        ok = operation_key(op)
        t, pthm = prove_quotient_projection_preservation(t, qalg, op;
            key="$(key_prefix).qhom.$(ok)", name="$(name) Projection preserves $(ok)")
        proj_hom[ok] = pthm
    end

    qring = QualifiedQuotientRing(R, I, pspec, pops, rel_schema, qalg, qalg.projections[sk], proj_hom)
    return t, qring
end
