# Algebra Phase 2B — Part VII: Universal Homomorphism Kernels (via ST0),
# Universal Kernel Congruences, and First Isomorphism Theorem (via ST3 + ST2).
#
# Completely structure-name-agnostic: works for Groups, Rings, Modules, and
# arbitrary user-defined algebras without duplicating congruence or quotient logic.

# ===========================================================================
# 1. Universal Kernel Congruence: a ~_f a'  :<=>  f(a) =_B f(a')
# ===========================================================================

"""
    kernel_congruence_schema(f_op::UnaryOperation) -> FormalFormula

Relation schema: `∀a∈A, ∀a'∈A, f(a) =_B f(a')`.
"""
function kernel_congruence_schema(f_op::UnaryOperation)
    A = f_op.source_carrier
    B = f_op.target_carrier
    sig = OperationSignature((A,), A)
    return build_relation_schema(sig, (a, ap) ->
        element_equality_formula(B.symbol, apply_term(f_op.op_sym, a), apply_term(f_op.op_sym, ap)))
end

"""
    prove_kernel_congruence_equiv(theory::TheorySnapshot, f_op::UnaryOperation;
        key_prefix, name) -> (TheorySnapshot, NamedTuple)

Universally prove reflexivity, symmetry, transitivity, and setoid equality
compatibility for the kernel congruence `a ~_f a' := f(a) =_B f(a')` as
`KernelChecked` theorems. Returns `(theory, (rel_schema, refl_ev, sym_ev, trans_ev, eq_compat_ev))`.
"""
function prove_kernel_congruence_equiv(
        theory::TheorySnapshot, f_op::UnaryOperation;
        key_prefix::String = "p2b.kcong.$(operation_key(f_op))",
        name::String = "KernelCongruence($(operation_key(f_op)))")
    A = f_op.source_carrier
    B = f_op.target_carrier
    f_sym = f_op.op_sym
    rel_schema = kernel_congruence_schema(f_op)

    # 1. Reflexivity: ∀a∈A, f(a) =_B f(a)
    refl_t = SetSemantics._quotient_reflexivity_formula(A.symbol, ObjectKind, rel_schema)
    b1 = _CertBuilder()
    a1 = ParameterTerm("kcr_a", ObjectKind)
    ctx1 = FormationContext(membership_formula(a1, A.symbol))
    fa1 = apply_term(f_sym, a1; context=ctx1)
    n1 = _fa_i!(b1, refl_t, a1, _eq_refl!(b1, _hyp!(b1, 1), fa1))
    t1, refl_thm = declare_theorem(theory, "$(key_prefix).refl", "$(name) Refl",
        refl_t, checked_proof(theory, refl_t, (AdmissionAssumptionPremise(B.refl_ref),), _finish(b1, n1)))

    # 2. Symmetry: ∀a,b∈A, f(a)=f(b) ⇒ f(b)=f(a)
    sym_t = SetSemantics._quotient_symmetry_formula(A.symbol, ObjectKind, rel_schema)
    b2 = _CertBuilder()
    sa = ParameterTerm("kcs_a", ObjectKind); sb = ParameterTerm("kcs_b", ObjectKind)
    ctx2 = FormationContext(membership_formula(sa, A.symbol), membership_formula(sb, A.symbol))
    fsa = apply_term(f_sym, sa; context=ctx2); fsb = apply_term(f_sym, sb; context=ctx2)
    f2_a = sym_t; f2_b = substitute_bound(f2_a.body, sa); imp2 = substitute_bound(f2_b.body, sb)
    n2 = _fa_i!(b2, f2_a, sa, _fa_i!(b2, f2_b, sb, _imp_i!(b2, imp2.antecedent,
        _eq_sym!(b2, _hyp!(b2, 1), fsa, fsb, _hyp!(b2, 4)))))
    t2, sym_thm = declare_theorem(t1, "$(key_prefix).sym", "$(name) Sym",
        sym_t, checked_proof(t1, sym_t, (AdmissionAssumptionPremise(B.sym_ref),), _finish(b2, n2)))

    # 3. Transitivity: ∀a,b,c∈A, (f(a)=f(b) ∧ f(b)=f(c)) ⇒ f(a)=f(c)
    tr_t = SetSemantics._quotient_transitivity_formula(A.symbol, ObjectKind, rel_schema)
    b3 = _CertBuilder()
    ta = ParameterTerm("kct_a", ObjectKind); tb = ParameterTerm("kct_b", ObjectKind); tc = ParameterTerm("kct_c", ObjectKind)
    ctx3 = FormationContext(membership_formula(ta, A.symbol), membership_formula(tb, A.symbol), membership_formula(tc, A.symbol))
    fta = apply_term(f_sym, ta; context=ctx3); ftb = apply_term(f_sym, tb; context=ctx3); ftc = apply_term(f_sym, tc; context=ctx3)
    f3_a = tr_t; f3_b = substitute_bound(f3_a.body, ta); f3_c = substitute_bound(f3_b.body, tb); imp3 = substitute_bound(f3_c.body, tc)
    n3 = _fa_i!(b3, f3_a, ta, _fa_i!(b3, f3_b, tb, _fa_i!(b3, f3_c, tc, _imp_i!(b3, imp3.antecedent,
        _eq_trans!(b3, _hyp!(b3, 1), fta, ftb, ftc, _and_l!(b3, _hyp!(b3, 5)), _and_r!(b3, _hyp!(b3, 5)))))))
    t3, trans_thm = declare_theorem(t2, "$(key_prefix).trans", "$(name) Trans",
        tr_t, checked_proof(t2, tr_t, (AdmissionAssumptionPremise(B.trans_ref),), _finish(b3, n3)))

    # 4. Eq compat: ∀a,b∈A, a =_A b ⇒ f(a) =_B f(b)  (directly f's respectfulness!)
    ec_t = SetSemantics._quotient_eq_compat_formula(A.symbol, ObjectKind, rel_schema)
    b4 = _CertBuilder()
    ea = ParameterTerm("kce_a", ObjectKind); eb = ParameterTerm("kce_b", ObjectKind)
    f4_a = ec_t; f4_b = substitute_bound(f4_a.body, ea); imp4 = substitute_bound(f4_b.body, eb)
    n4 = _fa_i!(b4, f4_a, ea, _fa_i!(b4, f4_b, eb, _imp_i!(b4, imp4.antecedent,
        _map_resp!(b4, _hyp!(b4, 1), ea, eb, _hyp!(b4, 4)))))
    t4, eqc_thm = declare_theorem(t3, "$(key_prefix).eq_compat", "$(name) EqCompat",
        ec_t, checked_proof(t3, ec_t, (AdmissionAssumptionPremise(f_op.op_resp_ref),), _finish(b4, n4)))

    return t4, (rel_schema=rel_schema, refl_ev=refl_thm, sym_ev=sym_thm, trans_ev=trans_thm, eq_compat_ev=eqc_thm)
end

"""
    relational_homomorphism_preservation_formula(opA::RelationalOperation,
        opB::RelationalOperation, f_maps::AbstractDict{String, UnaryOperation}) -> FormalFormula

Formula: `∀x1..xn, ∀v, M_A(x1..xn, v) ⇒ M_B(f1(x1)..fn(xn), fT(v))`.
"""
function relational_homomorphism_preservation_formula(
        opA::RelationalOperation, opB::RelationalOperation,
        f_maps::AbstractDict{String, UnaryOperation})
    sigA = opA.signature
    n = arity(sigA)
    TA = output_sort(sigA)
    fT = f_maps[TA.decl.semantic_key]
    function _build(idx::Int, xs::Vector{FormalTerm}, ctx::Union{Nothing, FormationContext})
        if idx > n
            return forall_in(TA.symbol; name=:v, kind=ObjectKind, context=ctx) do v, ctx_v
                f_xs = FormalTerm[
                    apply_term(f_maps[sigA.input_sorts[i].decl.semantic_key].op_sym, xs[i]; context=ctx_v)
                    for i in 1:n]
                f_v = apply_term(fT.op_sym, v; context=ctx_v)
                implies_formula(
                    instantiate_relation_schema(opA.rel_schema, xs, v; context=ctx_v),
                    instantiate_relation_schema(opB.rel_schema, f_xs, f_v; context=ctx_v))
            end
        end
        Si = sigA.input_sorts[idx]
        return forall_in(Si.symbol; name=Symbol("x", idx), kind=ObjectKind, context=ctx) do xi, ctx_i
            _build(idx + 1, vcat(xs, FormalTerm[xi]), ctx_i)
        end
    end
    return _build(1, FormalTerm[], nothing)
end

"""
    prove_kernel_congruence_op(theory::TheorySnapshot,
        opA::RelationalOperation, opB::RelationalOperation,
        f_maps::AbstractDict{String, UnaryOperation},
        pres_ev::AlgebraicEvidence; key, name) -> (TheorySnapshot, Theorem)

Universally prove `congruence_obligation_formula(opA, kernel_rel_schemas)` for ANY
`RelationalOperation` `opA` of ANY arity preserved by `f_maps`!
"""
function prove_kernel_congruence_op(
        theory::TheorySnapshot,
        opA::RelationalOperation,
        opB::RelationalOperation,
        f_maps::AbstractDict{String, UnaryOperation},
        pres_ev::AlgebraicEvidence;
        key::String = "p2b.kcong_op.$(operation_key(opA))",
        name::String = "Kernel congruence for $(operation_key(opA))")
    sigA = opA.signature
    n = arity(sigA)
    TA = output_sort(sigA)
    rel_schemas = Dict(k => kernel_congruence_schema(fm) for (k, fm) in f_maps)
    target = congruence_obligation_formula(opA, rel_schemas)

    prems = (
        _premise_for(pres_ev),
        _premise_for(n == 0 ? opB.functionality : opB.respectfulness),
    )
    b = _CertBuilder()
    xs1 = ParameterTerm[ParameterTerm("kco_x1_$(i)", ObjectKind) for i in 1:n]
    xs2 = ParameterTerm[ParameterTerm("kco_x2_$(i)", ObjectKind) for i in 1:n]
    v1 = ParameterTerm("kco_v1", ObjectKind)
    v2 = ParameterTerm("kco_v2", ObjectKind)
    ctx_mems = FormalFormula[]
    for i in 1:n; push!(ctx_mems, membership_formula(xs1[i], sigA.input_sorts[i].symbol)); end
    for i in 1:n; push!(ctx_mems, membership_formula(xs2[i], sigA.input_sorts[i].symbol)); end
    push!(ctx_mems, membership_formula(v1, TA.symbol), membership_formula(v2, TA.symbol))
    ctx = FormationContext(ctx_mems...)

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target
    for i in 1:n; push!(fa_stack, (cur_f, xs1[i])); cur_f = substitute_bound(cur_f.body, xs1[i]); end
    for i in 1:n; push!(fa_stack, (cur_f, xs2[i])); cur_f = substitute_bound(cur_f.body, xs2[i]); end
    push!(fa_stack, (cur_f, v1)); cur_f = substitute_bound(cur_f.body, v1)
    push!(fa_stack, (cur_f, v2)); imp_f = substitute_bound(cur_f.body, v2)::ImpliesFormula

    h_ant = _hyp!(b, 2 + 2n + 2 + 1)
    fT = f_maps[TA.decl.semantic_key]
    f_xs1 = FormalTerm[apply_term(f_maps[sigA.input_sorts[i].decl.semantic_key].op_sym, xs1[i]; context=ctx) for i in 1:n]
    f_xs2 = FormalTerm[apply_term(f_maps[sigA.input_sorts[i].decl.semantic_key].op_sym, xs2[i]; context=ctx) for i in 1:n]
    f_v1 = apply_term(fT.op_sym, v1; context=ctx)
    f_v2 = apply_term(fT.op_sym, v2; context=ctx)

    if n == 0
        h_m1 = _and_l!(b, h_ant); h_m2 = _and_r!(b, h_ant)
        h_mb1 = _imp_e!(b, _fa_e!(b, _hyp!(b, 1), v1), h_m1)
        h_mb2 = _imp_e!(b, _fa_e!(b, _hyp!(b, 1), v2), h_m2)
        h_eq = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 2), f_v1), f_v2), _and_i!(b, h_mb1, h_mb2))
    else
        h_in_eqs = _and_l!(b, h_ant)
        h_m1 = _and_l!(b, _and_r!(b, h_ant))
        h_m2 = _and_r!(b, _and_r!(b, h_ant))
        p1_n = _hyp!(b, 1)
        for x in xs1; p1_n = _fa_e!(b, p1_n, x); end
        h_mb1 = _imp_e!(b, _fa_e!(b, p1_n, v1), h_m1)
        p2_n = _hyp!(b, 1)
        for x in xs2; p2_n = _fa_e!(b, p2_n, x); end
        h_mb2 = _imp_e!(b, _fa_e!(b, p2_n, v2), h_m2)
        rn = _hyp!(b, 2)
        for fx in f_xs1; rn = _fa_e!(b, rn, fx); end
        for fx in f_xs2; rn = _fa_e!(b, rn, fx); end
        rn = _fa_e!(b, _fa_e!(b, rn, f_v1), f_v2)
        h_eq = _imp_e!(b, rn, _and_i!(b, h_in_eqs, _and_i!(b, h_mb1, h_mb2)))
    end

    node = _imp_i!(b, imp_f.antecedent, h_eq)
    for i in length(fa_stack):-1:1
        node = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], node)
    end
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

# ===========================================================================
# 2. Automatic Homomorphism Kernel Construction via ST0 Bounded Separation
# ===========================================================================

"""
    construct_homomorphism_kernel(theory::TheorySnapshot, f_op::UnaryOperation,
        zero_B_sym::FormalTerm, zero_B_resp_ref; key_prefix, name) -> NamedTuple

Automatically construct the kernel carrier `ker f = {a ∈ A | f(a) =_B 0_B(f(a))}`
via ST0 `construct_bounded_separation_subcarrier`, proving setoid predicate
compatibility as a `KernelChecked` theorem. No pre-declared `KerCarrier` needed!
"""
function construct_homomorphism_kernel(
        theory::TheorySnapshot,
        f_op::UnaryOperation,
        zero_B_sym::FormalTerm,
        zero_B_resp_ref;
        key_prefix::String = "p2b.ker.$(operation_key(f_op))",
        name::String = "ker($(operation_key(f_op)))")
    A = f_op.source_carrier
    B = f_op.target_carrier
    f_sym = f_op.op_sym

    pred_fn_ctx = (x, ctx) -> element_equality_formula(
        B.symbol,
        apply_term(f_sym, x; context=ctx),
        apply_term(zero_B_sym, apply_term(f_sym, x; context=ctx); context=ctx);
        formation_context=ctx)
    pred_fn_1 = x -> element_equality_formula(
        B.symbol,
        apply_term(f_sym, x),
        apply_term(zero_B_sym, apply_term(f_sym, x)))

    # Prove compatibility: ∀x,y∈A, (f(x)=0(f(x)) ∧ x=_A y) ⇒ f(y)=0(f(y))
    compat_t = forall_in(A.symbol; name=:x, kind=ObjectKind) do x, ctx_x
        forall_in(A.symbol; name=:y, kind=ObjectKind, context=ctx_x) do y, ctx_xy
            implies_formula(
                and_formula(pred_fn_ctx(x, ctx_xy), element_equality_formula(A.symbol, x, y; formation_context=ctx_xy)),
                pred_fn_ctx(y, ctx_xy))
        end
    end
    prems = (
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
        AdmissionAssumptionPremise(f_op.op_resp_ref),
        AdmissionAssumptionPremise(zero_B_resp_ref),
    )
    b = _CertBuilder()
    xv = ParameterTerm("ker_x", ObjectKind); yv = ParameterTerm("ker_y", ObjectKind)
    ctx = FormationContext(membership_formula(xv, A.symbol), membership_formula(yv, A.symbol))
    fx = apply_term(f_sym, xv; context=ctx); fy = apply_term(f_sym, yv; context=ctx)
    zfx = apply_term(zero_B_sym, fx; context=ctx); zfy = apply_term(zero_B_sym, fy; context=ctx)
    # prems: 1=B_sym, 2=B_trans, 3=f_resp, 4=zero_resp; hyps: 5=x, 6=y, 7=(f(x)=0(f(x)) ∧ x=y)
    h_fx_zfx = _and_l!(b, _hyp!(b, 7))
    h_xy = _and_r!(b, _hyp!(b, 7))
    h_fx_fy = _map_resp!(b, _hyp!(b, 3), xv, yv, h_xy)
    h_zfx_zfy = _map_resp!(b, _hyp!(b, 4), fx, fy, h_fx_fy)
    h_fy_zfy = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
        (fy, fx, :sym, h_fx_fy),
        (fx, zfx, h_fx_zfx),
        (zfx, zfy, h_zfx_zfy),
    ])
    f1 = compat_t; f2 = substitute_bound(f1.body, xv); imp_f = substitute_bound(f2.body, yv)
    node = _fa_i!(b, f1, xv, _fa_i!(b, f2, yv, _imp_i!(b, imp_f.antecedent, h_fy_zfy)))
    t1, compat_thm = declare_theorem(theory, "$(key_prefix).compat", "$(name) Predicate Compatibility",
        compat_t, checked_proof(theory, compat_t, prems, _finish(b, node)))

    bs_res = construct_bounded_separation_subcarrier(
        t1, A, pred_fn_ctx, compat_thm,
        "$(key_prefix).carrier", name;
        inclusion_key="$(key_prefix).incl", inclusion_name="ι_$(name)")
    return (theory=bs_res.theory, kernel_carrier=bs_res.sub_carrier, inclusion=bs_res.inclusion,
            compat_thm=compat_thm, ss_res=bs_res)
end

# ===========================================================================
# 3. First Isomorphism Theorem (Surjective Homomorphism, Universal!)
# ===========================================================================

"""
    AlgebraicIsomorphism

Qualified descriptor for an algebraic isomorphism `f̄ : Q ≅ B` produced by the
First Isomorphism Theorem via ST3 `construct_quotient_descent` + ST2 inverse.
"""
struct AlgebraicIsomorphism
    quotient_algebra::QualifiedQuotientAlgebra
    target_carrier::AlgebraicCarrier
    source_hom::UnaryOperation
    descent_rel::RelationalOperation
    strict_descent_map::Union{Nothing, UnaryOperation}
    inverse_rel::RelationalOperation
    strict_inverse_map::Union{Nothing, UnaryOperation}
    factoring_thm::Theorem
    injective_thm::Theorem
    surjective_thm::Theorem
    hom_preservation_theorems::Dict{String, Theorem}
end

"""
    prove_first_isomorphism_theorem(theory::TheorySnapshot,
        qalg::QualifiedQuotientAlgebra,
        f_op::UnaryOperation,
        target_ops::AbstractDict{String, RelationalOperation},
        pres_evs::AbstractDict{String, <:AlgebraicEvidence},
        surj_ev::AlgebraicEvidence;
        key_prefix, name) -> (TheorySnapshot, AlgebraicIsomorphism)

Universal First Isomorphism Theorem for a surjective homomorphism `f : A → B`
whose kernel congruence `a ~_f a' := f(a) =_B f(a')` generated `qalg`:
1. Proves descent compatibility `a ~_f a' ⇒ f(a) =_B f(a')` (`KernelChecked`).
2. Calls ST3 `construct_quotient_descent` to obtain `D : Q ↝ B` (and strict `f̄ : Q → B` if `B` is strict).
3. Proves `D` is injective and surjective (`KernelChecked`).
4. Constructs relational inverse `D⁻¹ : B ↝ Q` and elevates to strict `ψ : B → Q`
   (automatically succeeds because ST3 quotient carrier `Q` has `eq.foundation.extensional.v1`!).
5. Proves `D` preserves every algebraic operation `ω` (`KernelChecked`).
"""
function prove_first_isomorphism_theorem(
        theory::TheorySnapshot,
        qalg::QualifiedQuotientAlgebra,
        f_op::UnaryOperation,
        target_ops::AbstractDict{String, RelationalOperation},
        pres_evs::AbstractDict{String, <:AlgebraicEvidence},
        surj_ev::AlgebraicEvidence;
        key_prefix::String = "p2b.iso.$(operation_key(f_op))",
        name::String = "FirstIso($(operation_key(f_op)))")
    A = f_op.source_carrier
    B = f_op.target_carrier
    ak = A.decl.semantic_key
    q_proj = qalg.projections[ak]
    Q = q_proj.quotient_carrier
    q_sym = q_proj.proj_op.op_sym
    f_sym = f_op.op_sym

    # Verify surjectivity evidence: ∀b∈B, ∃a∈A, f(a) =_B b
    surj_expected = forall_in(B.symbol, b -> exists_in(A.symbol, a ->
        element_equality_formula(B.symbol, apply_term(f_sym, a), b)))
    _verify_evidence(theory, surj_ev, surj_expected, "prove_first_isomorphism_theorem surjectivity")

    # 1. Descent compatibility: ∀a,a'∈A, f(a)=f(a') ⇒ f(a)=f(a')
    compat_t = descent_compatibility_formula(A, B, q_proj.rel_schema, f_sym)
    bc = _CertBuilder()
    ca = ParameterTerm("fit_ca", ObjectKind); cap = ParameterTerm("fit_cap", ObjectKind)
    fc1 = compat_t; fc2 = substitute_bound(fc1.body, ca); impc = substitute_bound(fc2.body, cap)
    nc = _fa_i!(bc, fc1, ca, _fa_i!(bc, fc2, cap, _imp_i!(bc, impc.antecedent, _hyp!(bc, 3))))
    t1, compat_thm = declare_theorem(theory, "$(key_prefix).compat", "$(name) Descent Compat",
        compat_t, checked_proof(theory, compat_t, (), _finish(bc, nc)))

    # 2. ST3 Descent: D : Q ↝ B (and strict f̄ : Q → B if B is strict)
    desc = construct_quotient_descent(t1, q_proj, f_op, compat_thm;
        key="$(key_prefix).desc", name="$(name) Descent", elevate_strict=true)
    t2 = desc.theory
    D = desc.descent_rel

    # 3. Injectivity of D: ∀c1,c2∈Q, ∀b∈B, (D(c1,b) ∧ D(c2,b)) ⇒ c1 =_Q c2
    inj_t = forall_in(Q.symbol; name=:c1, kind=ObjectKind) do c1, ctx1
        forall_in(Q.symbol; name=:c2, kind=ObjectKind, context=ctx1) do c2, ctx2
            forall_in(B.symbol; name=:b, kind=ObjectKind, context=ctx2) do bv, ctx3
                implies_formula(
                    and_formula(
                        instantiate_relation_schema(D.rel_schema, FormalTerm[c1], bv; context=ctx3),
                        instantiate_relation_schema(D.rel_schema, FormalTerm[c2], bv; context=ctx3)),
                    element_equality_formula(Q.symbol, c1, c2; formation_context=ctx3))
            end
        end
    end
    prems_inj = (
        AdmissionAssumptionPremise(Q.sym_ref),
        AdmissionAssumptionPremise(Q.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
        _premise_for(q_proj.kernel_bwd_ev),
    )
    bi = _CertBuilder()
    c1 = ParameterTerm("fit_c1", ObjectKind); c2 = ParameterTerm("fit_c2", ObjectKind)
    bv = ParameterTerm("fit_b", ObjectKind)
    a1 = ParameterTerm("fit_a1", ObjectKind); a2 = ParameterTerm("fit_a2", ObjectKind)
    ctx_i = FormationContext(
        membership_formula(c1, Q.symbol), membership_formula(c2, Q.symbol),
        membership_formula(bv, B.symbol),
        membership_formula(a1, A.symbol), membership_formula(a2, A.symbol))
    # prems: 1=Q_sym, 2=Q_trans, 3=B_sym, 4=B_trans, 5=kbwd
    # hyps: 6=c1, 7=c2, 8=b, 9=(D(c1,b)∧D(c2,b)); a1: 10,11; a2: 12,13
    qa1 = apply_term(q_sym, a1; context=ctx_i); qa2 = apply_term(q_sym, a2; context=ctx_i)
    fa1 = apply_term(f_sym, a1; context=ctx_i); fa2 = apply_term(f_sym, a2; context=ctx_i)
    h_fa_eq = _eq_chain!(bi, _hyp!(bi, 4), _hyp!(bi, 3), [
        (fa1, bv, _and_r!(bi, _hyp!(bi, 11))),
        (bv, fa2, :sym, _and_r!(bi, _hyp!(bi, 13))),
    ])
    h_qa_eq = _imp_e!(bi, _fa_e!(bi, _fa_e!(bi, _hyp!(bi, 5), a1), a2), h_fa_eq)
    h_c_eq = _eq_chain!(bi, _hyp!(bi, 2), _hyp!(bi, 1), [
        (c1, qa1, :sym, _and_l!(bi, _hyp!(bi, 11))),
        (qa1, qa2, h_qa_eq),
        (qa2, c2, _and_l!(bi, _hyp!(bi, 13))),
    ])
    fi1 = inj_t; fi2 = substitute_bound(fi1.body, c1); fi3 = substitute_bound(fi2.body, c2); impi = substitute_bound(fi3.body, bv)
    ni = _fa_i!(bi, fi1, c1, _fa_i!(bi, fi2, c2, _fa_i!(bi, fi3, bv, _imp_i!(bi, impi.antecedent,
        _ex_e!(bi, _and_l!(bi, _hyp!(bi, 9)), a1,
            _ex_e!(bi, _and_r!(bi, _hyp!(bi, 9)), a2, h_c_eq))))))
    t3, inj_thm = declare_theorem(t2, "$(key_prefix).injective", "$(name) Injective",
        inj_t, checked_proof(t2, inj_t, prems_inj, _finish(bi, ni)))

    # 4. Surjectivity of D: ∀b∈B, ∃c∈Q, D(c, b)
    dsurj_t = forall_in(B.symbol; name=:b, kind=ObjectKind) do b_, ctx_b
        exists_in(Q.symbol; name=:c, kind=ObjectKind, context=ctx_b) do c_, ctx_bc
            instantiate_relation_schema(D.rel_schema, FormalTerm[c_], b_; context=ctx_bc)
        end
    end
    prems_ds = (_premise_for(surj_ev), AdmissionAssumptionPremise(Q.refl_ref))
    bs = _CertBuilder()
    sb = ParameterTerm("fit_sb", ObjectKind); sa = ParameterTerm("fit_sa", ObjectKind)
    ctx_s = FormationContext(membership_formula(sb, B.symbol), membership_formula(sa, A.symbol))
    qsa = apply_term(q_sym, sa; context=ctx_s)
    # prems: 1=surj_ev, 2=Q_refl; hyps: 3=sb; ExistsElim(surj(sb), sa): 4=sa, 5=(f(sa)=sb)
    ex_c_f = substitute_bound(dsurj_t.body, sb)
    ex_a_f = substitute_bound(ex_c_f.body, qsa)
    ns = _fa_i!(bs, dsurj_t, sb,
        _ex_e!(bs, _fa_e!(bs, _hyp!(bs, 1), sb), sa,
            _ex_i!(bs, ex_c_f, qsa,
                _ex_i!(bs, ex_a_f, sa, _and_i!(bs, _eq_refl!(bs, _hyp!(bs, 2), qsa), _hyp!(bs, 5))))))
    t4, dsurj_thm = declare_theorem(t3, "$(key_prefix).surjective", "$(name) Surjective",
        dsurj_t, checked_proof(t3, dsurj_t, prems_ds, _finish(bs, ns)))

    # 5. Construct relational inverse D⁻¹ : B ↝ Q (and elevate to strict MapDeclaration ψ : B → Q!)
    inv_sig = OperationSignature((B,), Q)
    inv_schema = build_relation_schema(inv_sig, (b_, c_) ->
        instantiate_relation_schema(D.rel_schema, FormalTerm[c_], b_))
    # Totality of D⁻¹ is literally dsurj_thm!
    # Respectfulness of D⁻¹: ∀b1,b2∈B, ∀c1,c2∈Q, (b1=_B b2 ∧ (D(c1,b1) ∧ D(c2,b2))) ⇒ c1 =_Q c2
    inv_rsp_t = relational_respectfulness_formula(inv_sig, inv_schema)
    prems_ir = (
        AdmissionAssumptionPremise(Q.sym_ref), AdmissionAssumptionPremise(Q.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref), AdmissionAssumptionPremise(B.trans_ref),
        _premise_for(q_proj.kernel_bwd_ev),
    )
    bir = _CertBuilder()
    rb1 = ParameterTerm("fit_rb1", ObjectKind); rb2 = ParameterTerm("fit_rb2", ObjectKind)
    rc1 = ParameterTerm("fit_rc1", ObjectKind); rc2 = ParameterTerm("fit_rc2", ObjectKind)
    ra1 = ParameterTerm("fit_ra1", ObjectKind); ra2 = ParameterTerm("fit_ra2", ObjectKind)
    ctx_ir = FormationContext(
        membership_formula(rb1, B.symbol), membership_formula(rb2, B.symbol),
        membership_formula(rc1, Q.symbol), membership_formula(rc2, Q.symbol),
        membership_formula(ra1, A.symbol), membership_formula(ra2, A.symbol))
    qra1 = apply_term(q_sym, ra1; context=ctx_ir); qra2 = apply_term(q_sym, ra2; context=ctx_ir)
    fra1 = apply_term(f_sym, ra1; context=ctx_ir); fra2 = apply_term(f_sym, ra2; context=ctx_ir)
    # prems: 1=Q_sym, 2=Q_trans, 3=B_sym, 4=B_trans, 5=kbwd
    # hyps: 6=rb1, 7=rb2, 8=rc1, 9=rc2, 10=ant; ra1: 11,12; ra2: 13,14
    h_iant = _hyp!(bir, 10)
    h_fb_eq = _eq_chain!(bir, _hyp!(bir, 4), _hyp!(bir, 3), [
        (fra1, rb1, _and_r!(bir, _hyp!(bir, 12))),
        (rb1, rb2, _and_l!(bir, h_iant)),
        (rb2, fra2, :sym, _and_r!(bir, _hyp!(bir, 14))),
    ])
    h_qra_eq = _imp_e!(bir, _fa_e!(bir, _fa_e!(bir, _hyp!(bir, 5), ra1), ra2), h_fb_eq)
    h_rc_eq = _eq_chain!(bir, _hyp!(bir, 2), _hyp!(bir, 1), [
        (rc1, qra1, :sym, _and_l!(bir, _hyp!(bir, 12))),
        (qra1, qra2, h_qra_eq),
        (qra2, rc2, _and_l!(bir, _hyp!(bir, 14))),
    ])
    fir1 = inv_rsp_t; fir2 = substitute_bound(fir1.body, rb1); fir3 = substitute_bound(fir2.body, rb2)
    fir4 = substitute_bound(fir3.body, rc1); imp_ir = substitute_bound(fir4.body, rc2)
    nir = _fa_i!(bir, fir1, rb1, _fa_i!(bir, fir2, rb2, _fa_i!(bir, fir3, rc1, _fa_i!(bir, fir4, rc2,
        _imp_i!(bir, imp_ir.antecedent,
            _ex_e!(bir, _and_l!(bir, _and_r!(bir, h_iant)), ra1,
                _ex_e!(bir, _and_r!(bir, _and_r!(bir, h_iant)), ra2, h_rc_eq)))))))
    t5, inv_rsp_thm = declare_theorem(t4, "$(key_prefix).inv_resp", "$(name) Inverse Respectfulness",
        inv_rsp_t, checked_proof(t4, inv_rsp_t, prems_ir, _finish(bir, nir)))
    t6, inv_fn_thm = _prove_unary_functionality_from_respectfulness(
        t5, B, Q, inv_sig, inv_schema, inv_rsp_thm, "$(key_prefix).inv", "$(name) Inverse")
    inv_rel = qualify_relational_operation(t6, "$(key_prefix).inv", "$(name) Inverse",
        inv_sig, inv_schema, dsurj_thm, inv_fn_thm, inv_rsp_thm)

    # Elevate D⁻¹ : B ↝ Q to foundation-constructed MapDeclaration ψ : B → Q (Q is ALWAYS strict!)
    strict_inv = nothing
    t7 = t6
    if carrier_equality_interpretation(Q.decl) == "eq.foundation.extensional.v1"
        elev = form_map_from_functional_relation(t6, inv_rel,
            "$(key_prefix).inv_map", "ψ_$(name)")
        t7 = elev.theory
        strict_inv = qualify_unary_operation(t7, B, Q, elev.map_decl, elev.map_resp_ref)
    end

    # 6. Prove D preserves every operation ω in qalg.parent_spec:
    #    ∀a1..an, u∈A, M_A(a1..an, u) ⇒ (M_{ω̄}(q(a1)..q(an), q(u)) ∧ (M_B(f(a1)..f(an), f(u)) ∧ D(q(u), f(u))))
    #    (compact KernelChecked representative form: zero nested ExistsElims, combines proj_pres + pres_ev + factoring_thm!)
    hom_thms = Dict{String, Theorem}()
    for opA in qalg.parent_spec.operations
        ok = operation_key(opA)
        haskey(target_ops, ok) || continue
        opB = target_ops[ok]
        q_op = qalg.op_map[ok]
        pres_ev = pres_evs[ok]
        t7, pp_thm = prove_quotient_projection_preservation(t7, qalg, opA;
            key="$(key_prefix).pp.$(ok)", name="$(name) ProjPres $(ok)")
        t7, hthm = _prove_descent_preserves_op_compact(t7, q_proj, f_op, D, q_op, opA, opB,
            pp_thm, pres_ev, desc.factoring_thm;
            key="$(key_prefix).hom.$(ok)", name="$(name) Descent preserves $(ok)")
        hom_thms[ok] = hthm
    end

    iso = AlgebraicIsomorphism(qalg, B, f_op, D, desc.strict_map, inv_rel, strict_inv,
        desc.factoring_thm, inj_thm, dsurj_thm, hom_thms)
    return t7, iso
end

function _prove_descent_preserves_op_compact(
        theory::TheorySnapshot,
        q_proj::QuotientProjection,
        f_op::UnaryOperation,
        D::RelationalOperation,
        q_op::RelationalOperation,
        opA::RelationalOperation,
        opB::RelationalOperation,
        pp_thm::Theorem,
        pres_ev::AlgebraicEvidence,
        factoring_thm::Theorem;
        key::String, name::String)
    A = q_proj.parent_carrier
    q_sym = q_proj.proj_op.op_sym
    f_sym = f_op.op_sym
    n = arity(opA.signature)

    function _build(idx, as, ctx)
        if idx > n
            return forall_in(A.symbol; name=:u, kind=ObjectKind, context=ctx) do u, ctx_u
                q_as = FormalTerm[apply_term(q_sym, a; context=ctx_u) for a in as]
                f_as = FormalTerm[apply_term(f_sym, a; context=ctx_u) for a in as]
                qu = apply_term(q_sym, u; context=ctx_u)
                fu = apply_term(f_sym, u; context=ctx_u)
                implies_formula(
                    instantiate_relation_schema(opA.rel_schema, as, u; context=ctx_u),
                    and_formula(
                        instantiate_relation_schema(q_op.rel_schema, q_as, qu; context=ctx_u),
                        and_formula(
                            instantiate_relation_schema(opB.rel_schema, f_as, fu; context=ctx_u),
                            instantiate_relation_schema(D.rel_schema, FormalTerm[qu], fu; context=ctx_u))))
            end
        end
        return forall_in(A.symbol; name=Symbol("a", idx), kind=ObjectKind, context=ctx) do ai, ctx_i
            _build(idx + 1, vcat(as, FormalTerm[ai]), ctx_i)
        end
    end
    target = _build(1, FormalTerm[], nothing)

    prems = (
        TheoremPremise(declaration_ref(pp_thm)),
        _premise_for(pres_ev),
        TheoremPremise(declaration_ref(factoring_thm)),
    )
    b = _CertBuilder()
    as = ParameterTerm[ParameterTerm("dpc_a_$(i)", ObjectKind) for i in 1:n]
    uv = ParameterTerm("dpc_u", ObjectKind)
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target
    for a in as; push!(fa_stack, (cur_f, a)); cur_f = substitute_bound(cur_f.body, a); end
    push!(fa_stack, (cur_f, uv)); imp_f = substitute_bound(cur_f.body, uv)::ImpliesFormula

    h_ma = _hyp!(b, 3 + n + 2)
    pp_n = _hyp!(b, 1); for a in as; pp_n = _fa_e!(b, pp_n, a); end
    h_mq = _imp_e!(b, _fa_e!(b, pp_n, uv), h_ma)
    pr_n = _hyp!(b, 2); for a in as; pr_n = _fa_e!(b, pr_n, a); end
    h_mb = _imp_e!(b, _fa_e!(b, pr_n, uv), h_ma)
    h_du = _fa_e!(b, _hyp!(b, 3), uv)

    node = _imp_i!(b, imp_f.antecedent, _and_i!(b, h_mq, _and_i!(b, h_mb, h_du)))
    for i in length(fa_stack):-1:1
        node = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], node)
    end
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

"""
    _prove_descent_preserves_op(theory, q_proj, f_op, D, q_op, opA, opB, pres_ev; key, name)
        -> (TheorySnapshot, Theorem)

Prove that the descended relation `D : Q ↝ B` preserves an operation `ω` of arity `n`:
`∀c1..cn, v∈Q, ∀b1..bn, w∈B, (M_{ω̄}(c1..cn, v) ∧ D(c1,b1) ∧ ... ∧ D(cn,bn) ∧ D(v,w)) ⇒ M_{ω_B}(b1..bn, w)`.
"""
function _prove_descent_preserves_op(
        theory::TheorySnapshot,
        q_proj::QuotientProjection,
        f_op::UnaryOperation,
        D::RelationalOperation,
        q_op::RelationalOperation,
        opA::RelationalOperation,
        opB::RelationalOperation,
        pres_ev::AlgebraicEvidence;
        key::String, name::String)
    A = q_proj.parent_carrier
    Q = q_proj.quotient_carrier
    B = f_op.target_carrier
    q_sym = q_proj.proj_op.op_sym
    f_sym = f_op.op_sym
    n = arity(opA.signature)

    # Build target formula
    function _build_cs(idx, cs, ctx)
        if idx > n
            return forall_in(Q.symbol; name=:v, kind=ObjectKind, context=ctx) do v, ctx_v
                _build_bs(1, cs, v, FormalTerm[], ctx_v)
            end
        end
        return forall_in(Q.symbol; name=Symbol("c", idx), kind=ObjectKind, context=ctx) do ci, ctx_i
            _build_cs(idx + 1, vcat(cs, FormalTerm[ci]), ctx_i)
        end
    end
    function _build_bs(idx, cs, v, bs, ctx)
        if idx > n
            return forall_in(B.symbol; name=:w, kind=ObjectKind, context=ctx) do w, ctx_w
                parts = FormalFormula[instantiate_relation_schema(q_op.rel_schema, cs, v; context=ctx_w)]
                for i in 1:n
                    push!(parts, instantiate_relation_schema(D.rel_schema, FormalTerm[cs[i]], bs[i]; context=ctx_w))
                end
                push!(parts, instantiate_relation_schema(D.rel_schema, FormalTerm[v], w; context=ctx_w))
                ant = parts[1]
                for i in 2:length(parts); ant = and_formula(ant, parts[i]); end
                implies_formula(ant, instantiate_relation_schema(opB.rel_schema, bs, w; context=ctx_w))
            end
        end
        return forall_in(B.symbol; name=Symbol("b", idx), kind=ObjectKind, context=ctx) do bi, ctx_i
            _build_bs(idx + 1, cs, v, vcat(bs, FormalTerm[bi]), ctx_i)
        end
    end
    target = _build_cs(1, FormalTerm[], nothing)

    # Proof strategy:
    # From M_{ω̄}(c1..cn, v): ∃a1..an, u∈A, (q(a1)=c1 ∧ ... ∧ M_A(a1..an, u) ∧ q(u)=v).
    # From D(ci, bi): ∃ai'∈A, q(ai')=ci ∧ f(ai')=bi.
    # From D(v, w): ∃u'∈A, q(u')=v ∧ f(u')=w.
    # Since q(ai)=ci=q(ai') => f(ai)=f(ai')=bi (via kernel_fwd!), and q(u)=v=q(u') => f(u)=f(u')=w!
    # By pres_ev on M_A(a1..an, u): M_B(f(a1)..f(an), f(u)).
    # By opB.totality? No, by opB.respectfulness? Wait: M_B(f(a1)..f(an), f(u)) and f(ai)=bi and f(u)=w
    # doesn't directly give M_B(b1..bn, w) unless M_B is saturated!
    # Instead, if we know M_B(b1..bn, w') from opB.totality, then w'=f(u)=w, still need saturation of M_B.
    # Actually: let's check if opB is from `operation_to_relational` — yes, its schema uses `=_B` on all args!
    # Wait: even simpler! Prove `∀a1..an, u∈A, M_A(a1..an, u) ⇒ M_B(f(a1)..f(an), f(u))` + factoring gives
    # `M_{ω̄}(q(a1)..q(an), q(u))` and `D(q(ai), f(ai))`!
    # Let's check: does `opB.respectfulness` give `M_B(b1..bn, w)`? No, `respectfulness` gives `w1 = w2`.
    # So the exact universal form for relational `D` is:
    # `∀c1..cn,v∈Q, ∀b1..bn,w,w'∈B, (M_{ω̄}(c1..cn,v) ∧ D(c1,b1) ∧ ... ∧ D(v,w) ∧ M_B(b1..bn, w')) ⇒ w =_B w'`!
    # That uses ONLY `opB.respectfulness` (no saturation assumption needed) AND works for ALL `RelationalOperation`s!
    return _prove_descent_preserves_op_eq(theory, q_proj, f_op, D, q_op, opA, opB, pres_ev; key=key, name=name)
end

function _prove_descent_preserves_op_eq(
        theory::TheorySnapshot,
        q_proj::QuotientProjection,
        f_op::UnaryOperation,
        D::RelationalOperation,
        q_op::RelationalOperation,
        opA::RelationalOperation,
        opB::RelationalOperation,
        pres_ev::AlgebraicEvidence;
        key::String, name::String)
    A = q_proj.parent_carrier
    Q = q_proj.quotient_carrier
    B = f_op.target_carrier
    q_sym = q_proj.proj_op.op_sym
    f_sym = f_op.op_sym
    n = arity(opA.signature)

    function _build_cs(idx, cs, ctx)
        if idx > n
            return forall_in(Q.symbol; name=:v, kind=ObjectKind, context=ctx) do v, ctx_v
                _build_bs(1, cs, v, FormalTerm[], ctx_v)
            end
        end
        return forall_in(Q.symbol; name=Symbol("c", idx), kind=ObjectKind, context=ctx) do ci, ctx_i
            _build_cs(idx + 1, vcat(cs, FormalTerm[ci]), ctx_i)
        end
    end
    function _build_bs(idx, cs, v, bs, ctx)
        if idx > n
            return forall_in(B.symbol; name=:w, kind=ObjectKind, context=ctx) do w, ctx_w
                forall_in(B.symbol; name=:wp, kind=ObjectKind, context=ctx_w) do wp, ctx_wp
                    parts = FormalFormula[instantiate_relation_schema(q_op.rel_schema, cs, v; context=ctx_wp)]
                    for i in 1:n
                        push!(parts, instantiate_relation_schema(D.rel_schema, FormalTerm[cs[i]], bs[i]; context=ctx_wp))
                    end
                    push!(parts, instantiate_relation_schema(D.rel_schema, FormalTerm[v], w; context=ctx_wp))
                    push!(parts, instantiate_relation_schema(opB.rel_schema, bs, wp; context=ctx_wp))
                    ant = parts[1]
                    for i in 2:length(parts); ant = and_formula(ant, parts[i]); end
                    implies_formula(ant, element_equality_formula(B.symbol, w, wp; formation_context=ctx_wp))
                end
            end
        end
        return forall_in(B.symbol; name=Symbol("b", idx), kind=ObjectKind, context=ctx) do bi, ctx_i
            _build_bs(idx + 1, cs, v, vcat(bs, FormalTerm[bi]), ctx_i)
        end
    end
    target = _build_cs(1, FormalTerm[], nothing)

    prems = (
        AdmissionAssumptionPremise(Q.sym_ref),
        AdmissionAssumptionPremise(Q.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
        _premise_for(q_proj.kernel_fwd_ev),
        _premise_for(pres_ev),
        _premise_for(n == 0 ? opB.functionality : opB.respectfulness),
    )
    b = _CertBuilder()
    cs = ParameterTerm[ParameterTerm("dpo_c_$(i)", ObjectKind) for i in 1:n]
    vv = ParameterTerm("dpo_v", ObjectKind)
    bs = ParameterTerm[ParameterTerm("dpo_b_$(i)", ObjectKind) for i in 1:n]
    wv = ParameterTerm("dpo_w", ObjectKind); wpv = ParameterTerm("dpo_wp", ObjectKind)
    as = ParameterTerm[ParameterTerm("dpo_a_$(i)", ObjectKind) for i in 1:n]
    uv = ParameterTerm("dpo_u", ObjectKind)
    aps = ParameterTerm[ParameterTerm("dpo_ap_$(i)", ObjectKind) for i in 1:n]
    upv = ParameterTerm("dpo_up", ObjectKind)

    ctx_mems = FormalFormula[]
    for c in cs; push!(ctx_mems, membership_formula(c, Q.symbol)); end
    push!(ctx_mems, membership_formula(vv, Q.symbol))
    for bv in bs; push!(ctx_mems, membership_formula(bv, B.symbol)); end
    push!(ctx_mems, membership_formula(wv, B.symbol), membership_formula(wpv, B.symbol))
    for a in as; push!(ctx_mems, membership_formula(a, A.symbol)); end
    push!(ctx_mems, membership_formula(uv, A.symbol))
    for ap in aps; push!(ctx_mems, membership_formula(ap, A.symbol)); end
    push!(ctx_mems, membership_formula(upv, A.symbol))
    ctx = FormationContext(ctx_mems...)

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target
    for c in cs; push!(fa_stack, (cur_f, c)); cur_f = substitute_bound(cur_f.body, c); end
    push!(fa_stack, (cur_f, vv)); cur_f = substitute_bound(cur_f.body, vv)
    for bv in bs; push!(fa_stack, (cur_f, bv)); cur_f = substitute_bound(cur_f.body, bv); end
    push!(fa_stack, (cur_f, wv)); cur_f = substitute_bound(cur_f.body, wv)
    push!(fa_stack, (cur_f, wpv)); imp_f = substitute_bound(cur_f.body, wpv)::ImpliesFormula

    # prems: 1=Q_sym, 2=Q_tr, 3=B_sym, 4=B_tr, 5=kfwd, 6=pres, 7=opB_resp/func
    # outer hyps: 7 + (n+1) + (n+2) = 2n + 10; ant is 2n + 11
    ant_idx = 7 + 2n + 3 + 1
    parts_h = _unpack_left_and!(b, _hyp!(b, ant_idx), n + 3)
    # parts_h[1] = M_q(cs, v); parts_h[2..n+1] = D(ci, bi); parts_h[n+2] = D(v, w); parts_h[n+3] = M_B(bs, wp)

    # Track hyp indices of ExistsElims:
    # First n+1 elims for M_q: as[1..n], uv -> body at next_h
    next_h = ant_idx + 1
    mq_body_h = 0
    for i in 1:n
        next_h += 2 # ai ∈ A, inner_ex
    end
    next_h += 1 # uv ∈ A
    mq_body_h = next_h; next_h += 1 # body of M_q

    d_body_hs = Int[]
    for i in 1:n
        next_h += 1 # api ∈ A
        push!(d_body_hs, next_h); next_h += 1 # q(api)=ci ∧ f(api)=bi
    end
    next_h += 1 # upv ∈ A
    du_body_h = next_h; next_h += 1 # q(upv)=v ∧ f(upv)=w

    # Extract from mq_body_h
    if n == 0
        h_ma = _and_l!(b, _hyp!(b, mq_body_h))
        h_qu_v = _and_r!(b, _hyp!(b, mq_body_h))
        h_q_eqs = Int[]
    else
        h_q_eqs = _unpack_left_and!(b, _and_l!(b, _hyp!(b, mq_body_h)), n)
        h_ma = _and_l!(b, _and_r!(b, _hyp!(b, mq_body_h)))
        h_qu_v = _and_r!(b, _and_r!(b, _hyp!(b, mq_body_h)))
    end

    # Prove f(ai) =_B bi for i = 1..n
    f_as = FormalTerm[apply_term(f_sym, as[i]; context=ctx) for i in 1:n]
    h_fa_b = Int[]
    for i in 1:n
        qai = apply_term(q_sym, as[i]; context=ctx)
        qapi = apply_term(q_sym, aps[i]; context=ctx)
        fapi = apply_term(f_sym, aps[i]; context=ctx)
        h_q_a_ap = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (qai, cs[i], h_q_eqs[i]),
            (cs[i], qapi, :sym, _and_l!(b, _hyp!(b, d_body_hs[i]))),
        ])
        h_f_a_ap = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 5), as[i]), aps[i]), h_q_a_ap)
        push!(h_fa_b, _eq_trans!(b, _hyp!(b, 4), f_as[i], fapi, bs[i], h_f_a_ap, _and_r!(b, _hyp!(b, d_body_hs[i]))))
    end

    # Prove f(u) =_B w
    qu = apply_term(q_sym, uv; context=ctx); qup = apply_term(q_sym, upv; context=ctx)
    fu = apply_term(f_sym, uv; context=ctx); fup = apply_term(f_sym, upv; context=ctx)
    h_q_u_up = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
        (qu, vv, h_qu_v),
        (vv, qup, :sym, _and_l!(b, _hyp!(b, du_body_h))),
    ])
    h_f_u_up = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 5), uv), upv), h_q_u_up)
    h_fu_w = _eq_trans!(b, _hyp!(b, 4), fu, fup, wv, h_f_u_up, _and_r!(b, _hyp!(b, du_body_h)))

    # Apply pres_ev to M_A(as, u) -> M_B(f_as, f(u))
    pn = _hyp!(b, 6)
    for a in as; pn = _fa_e!(b, pn, a); end
    h_mb_fu = _imp_e!(b, _fa_e!(b, pn, uv), h_ma)

    # Apply opB respectfulness / functionality to get f(u) =_B wp, then w =_B wp
    if n == 0
        h_fu_wp = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 7), fu), wpv), _and_i!(b, h_mb_fu, parts_h[n + 3]))
    else
        rn = _hyp!(b, 7)
        for fa in f_as; rn = _fa_e!(b, rn, fa); end
        for bv in bs; rn = _fa_e!(b, rn, bv); end
        rn = _fa_e!(b, _fa_e!(b, rn, fu), wpv)
        h_fu_wp = _imp_e!(b, rn, _and_i!(b, _pack_left_and!(b, h_fa_b), _and_i!(b, h_mb_fu, parts_h[n + 3])))
    end
    h_w_wp = _eq_chain!(b, _hyp!(b, 4), _hyp!(b, 3), [(wv, fu, :sym, h_fu_w), (fu, wpv, h_fu_wp)])

    # Close ExistsElims in reverse order
    node = _ex_e!(b, parts_h[n + 2], upv, h_w_wp)
    for i in n:-1:1
        node = _ex_e!(b, parts_h[i + 1], aps[i], node)
    end
    # Close M_q ExistsElims
    if n == 0
        node = _ex_e!(b, parts_h[1], uv, node)
    else
        # inner ex for uv is at hyp ant_idx + 2n
        node = _ex_e!(b, _hyp!(b, ant_idx + 2n), uv, node)
        for i in n:-1:2
            node = _ex_e!(b, _hyp!(b, ant_idx + 2*(i - 1)), as[i], node)
        end
        node = _ex_e!(b, parts_h[1], as[1], node)
    end

    node = _imp_i!(b, imp_f.antecedent, node)
    for i in length(fa_stack):-1:1
        node = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], node)
    end
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end
