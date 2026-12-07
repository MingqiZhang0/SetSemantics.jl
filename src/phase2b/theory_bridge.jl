# Algebra Phase 2B — Part III: Universal Operation Relationalization &
# Bridge from Mature Algebraic Structures (Group, Ring, UnitalRing, CommutativeRing, LeftModule)
# to Structure-Name-Agnostic `GenerativeTheorySpec`.
#
# Key principles:
# - `operation_to_relational` dispatches ONLY on operation representation
#   (`UnaryOperation`, `BinaryOperation`, `HeterogeneousBinaryOperation`, `NullaryOperation`),
#   never on algebra names.
# - Every converted `EquationalLaw` is proved as a `KernelChecked` theorem directly from
#   the mature structure's existing axiom evidence (zero re-declared duplicate axioms).

# ===========================================================================
# 1. Extend `operation_to_relational` to Binary, HeterogeneousBinary, Nullary
# ===========================================================================

"""
    operation_to_relational(theory::TheorySnapshot, op::BinaryOperation;
        key, name) -> (TheorySnapshot, RelationalOperation)

Convert a `BinaryOperation` `μ : S × S → S` (presented via `P, p1, p2`) into a
`RelationalOperation` with graph schema:
    `M(x, y, z) := ∃p∈P, (p1(p) =_S x ∧ p2(p) =_S y) ∧ μ(p) =_S z`
proving totality, respectfulness, and functionality as `KernelChecked` theorems.
"""
function operation_to_relational(
        theory::TheorySnapshot,
        op::BinaryOperation;
        key::String = "rel.$(operation_key(op))",
        name::String = "Rel($(op.op_map.display_name))")
    S = op.carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    sig = OperationSignature((S, S), S)

    schema = build_relation_schema(sig, (x, y, z) ->
        exists_in(P.symbol, p ->
            and_formula(
                and_formula(
                    element_equality_formula(S.symbol, apply_term(p1, p), x),
                    element_equality_formula(S.symbol, apply_term(p2, p), y)),
                element_equality_formula(S.symbol, apply_term(mu, p), z))))

    # 1. Totality: ∀x,y∈S, ∃z∈S, ∃p∈P, (p1(p)=x ∧ p2(p)=y) ∧ μ(p)=z
    tot_target = relational_totality_formula(sig, schema)
    prems_t = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        AdmissionAssumptionPremise(S.refl_ref),
    )
    bt = _CertBuilder()
    xv = ParameterTerm("b2r_x", ObjectKind)
    yv = ParameterTerm("b2r_y", ObjectKind)
    pv = ParameterTerm("b2r_p", ObjectKind)
    ctx_xyp = FormationContext(
        membership_formula(xv, S.symbol),
        membership_formula(yv, S.symbol),
        membership_formula(pv, P.symbol))
    mup = apply_term(mu, pv; context=ctx_xyp)
    # prems: 1=pair_exists, 2=S_refl; hyps: 3=x∈S, 4=y∈S; ExistsElim(p): 5=p∈P, 6=(p1(p)=x ∧ p2(p)=y)
    h_ex_p = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 1), xv), yv)
    h_refl = _eq_refl!(bt, _hyp!(bt, 2), mup)
    h_body = _and_i!(bt, _hyp!(bt, 6), h_refl)
    fa_x = tot_target
    fa_y = substitute_bound(fa_x.body, xv)
    ex_z = substitute_bound(fa_y.body, yv)
    ex_p_f = substitute_bound(ex_z.body, mup)
    node_t = _fa_i!(bt, fa_x, xv, _fa_i!(bt, fa_y, yv,
        _ex_e!(bt, h_ex_p, pv,
            _ex_i!(bt, ex_z, mup,
                _ex_i!(bt, ex_p_f, pv, h_body)))))
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, prems_t, _finish(bt, node_t)))

    # 2. Respectfulness:
    # ∀x1,y1,x2,y2∈S, ∀z1,z2∈S, ((x1=x2 ∧ y1=y2) ∧ (M(x1,y1,z1) ∧ M(x2,y2,z2))) ⇒ z1=z2
    rsp_target = relational_respectfulness_formula(sig, schema)
    prems_r = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)),
        AdmissionAssumptionPremise(op.op_resp_ref),
    )
    br = _CertBuilder()
    x1 = ParameterTerm("b2r_x1", ObjectKind); y1 = ParameterTerm("b2r_y1", ObjectKind)
    x2 = ParameterTerm("b2r_x2", ObjectKind); y2 = ParameterTerm("b2r_y2", ObjectKind)
    z1 = ParameterTerm("b2r_z1", ObjectKind); z2 = ParameterTerm("b2r_z2", ObjectKind)
    pa = ParameterTerm("b2r_pa", ObjectKind); pb = ParameterTerm("b2r_pb", ObjectKind)
    ctx_all = FormationContext(
        membership_formula(x1, S.symbol), membership_formula(y1, S.symbol),
        membership_formula(x2, S.symbol), membership_formula(y2, S.symbol),
        membership_formula(z1, S.symbol), membership_formula(z2, S.symbol),
        membership_formula(pa, P.symbol), membership_formula(pb, P.symbol))
    # prems: 1=S_sym, 2=S_trans, 3=pair_unique, 4=mu_resp
    # hyps: 5=x1, 6=y1, 7=x2, 8=y2, 9=z1, 10=z2, 11=ant
    # ExistsElim(pa): 12=pa∈P, 13=((p1(pa)=x1 ∧ p2(pa)=y1) ∧ μ(pa)=z1)
    # ExistsElim(pb): 14=pb∈P, 15=((p1(pb)=x2 ∧ p2(pb)=y2) ∧ μ(pb)=z2)
    h_ant = _hyp!(br, 11)
    h_in_eqs = _and_l!(br, h_ant)
    h_x_eq = _and_l!(br, h_in_eqs)
    h_y_eq = _and_r!(br, h_in_eqs)
    h_m1 = _and_l!(br, _and_r!(br, h_ant))
    h_m2 = _and_r!(br, _and_r!(br, h_ant))

    h_pa_proj = _and_l!(br, _hyp!(br, 13))
    h_pa_z1 = _and_r!(br, _hyp!(br, 13))
    h_pb_proj = _and_l!(br, _hyp!(br, 15))
    h_pb_z2 = _and_r!(br, _hyp!(br, 15))

    p1a = apply_term(p1, pa; context=ctx_all); p2a = apply_term(p2, pa; context=ctx_all)
    p1b = apply_term(p1, pb; context=ctx_all); p2b = apply_term(p2, pb; context=ctx_all)
    mua = apply_term(mu, pa; context=ctx_all); mub = apply_term(mu, pb; context=ctx_all)

    h_p1_eq = _eq_chain!(br, _hyp!(br, 2), _hyp!(br, 1), [
        (p1a, x1, _and_l!(br, h_pa_proj)),
        (x1, x2, h_x_eq),
        (x2, p1b, :sym, _and_l!(br, h_pb_proj)),
    ])
    h_p2_eq = _eq_chain!(br, _hyp!(br, 2), _hyp!(br, 1), [
        (p2a, y1, _and_r!(br, h_pa_proj)),
        (y1, y2, h_y_eq),
        (y2, p2b, :sym, _and_r!(br, h_pb_proj)),
    ])
    h_p_eq = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), pa), pb), _and_i!(br, h_p1_eq, h_p2_eq))
    h_mu_eq = _map_resp!(br, _hyp!(br, 4), pa, pb, h_p_eq)
    h_z_eq = _eq_chain!(br, _hyp!(br, 2), _hyp!(br, 1), [
        (z1, mua, :sym, h_pa_z1),
        (mua, mub, h_mu_eq),
        (mub, z2, h_pb_z2),
    ])

    f1 = rsp_target
    f2 = substitute_bound(f1.body, x1)
    f3 = substitute_bound(f2.body, y1)
    f4 = substitute_bound(f3.body, x2)
    f5 = substitute_bound(f4.body, y2)
    f6 = substitute_bound(f5.body, z1)
    imp_f = substitute_bound(f6.body, z2)
    node_r = _fa_i!(br, f1, x1, _fa_i!(br, f2, y1, _fa_i!(br, f3, x2, _fa_i!(br, f4, y2,
        _fa_i!(br, f5, z1, _fa_i!(br, f6, z2,
            _imp_i!(br, imp_f.antecedent,
                _ex_e!(br, h_m1, pa, _ex_e!(br, h_m2, pb, h_z_eq)))))))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_r, _finish(br, node_r)))

    # 3. Functionality from respectfulness + S_refl
    fn_target = relational_functionality_formula(sig, schema)
    prems_f = (
        TheoremPremise(declaration_ref(rsp_thm)),
        AdmissionAssumptionPremise(S.refl_ref),
    )
    bf = _CertBuilder()
    fx = ParameterTerm("b2rf_x", ObjectKind); fy = ParameterTerm("b2rf_y", ObjectKind)
    fz1 = ParameterTerm("b2rf_z1", ObjectKind); fz2 = ParameterTerm("b2rf_z2", ObjectKind)
    # prems: 1=rsp, 2=S_refl; hyps: 3=x, 4=y, 5=z1, 6=z2, 7=(M(x,y,z1) ∧ M(x,y,z2))
    h_r = _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _hyp!(bf, 1), fx), fy), fx), fy), fz1), fz2)
    h_eqs = _and_i!(bf, _eq_refl!(bf, _hyp!(bf, 2), fx), _eq_refl!(bf, _hyp!(bf, 2), fy))
    h_fz = _imp_e!(bf, h_r, _and_i!(bf, h_eqs, _hyp!(bf, 7)))
    ff1 = fn_target
    ff2 = substitute_bound(ff1.body, fx)
    ff3 = substitute_bound(ff2.body, fy)
    ff4 = substitute_bound(ff3.body, fz1)
    fimp = substitute_bound(ff4.body, fz2)
    node_f = _fa_i!(bf, ff1, fx, _fa_i!(bf, ff2, fy, _fa_i!(bf, ff3, fz1, _fa_i!(bf, ff4, fz2,
        _imp_i!(bf, fimp.antecedent, h_fz)))))
    t3, fn_thm = declare_theorem(t2, "$(key)_functionality", "$(name) Functionality",
        fn_target, checked_proof(t2, fn_target, prems_f, _finish(bf, node_f)))

    rel_op = qualify_relational_operation(t3, key, name, sig, schema, tot_thm, fn_thm, rsp_thm)
    return (t3, rel_op)
end

"""
    operation_to_relational(theory::TheorySnapshot, op::HeterogeneousBinaryOperation;
        key, name) -> (TheorySnapshot, RelationalOperation)

Convert a `HeterogeneousBinaryOperation` `α : A × B → C` into a `RelationalOperation`
with graph schema:
    `M(a, b, c) := ∃p∈P_{A×B}, (p1(p) =_A a ∧ p2(p) =_B b) ∧ α(p) =_C c`
proving totality, respectfulness, and functionality as `KernelChecked` theorems.
"""
function operation_to_relational(
        theory::TheorySnapshot,
        op::HeterogeneousBinaryOperation;
        key::String = "rel.$(operation_key(op))",
        name::String = "Rel($(op.op_map.display_name))")
    A = op.presentation.left_carrier
    B = op.presentation.right_carrier
    C = op.output_carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    smul = op.op_sym
    sig = OperationSignature((A, B), C)

    schema = build_relation_schema(sig, (a, b, c) ->
        exists_in(P.symbol, p ->
            and_formula(
                and_formula(
                    element_equality_formula(A.symbol, apply_term(p1, p), a),
                    element_equality_formula(B.symbol, apply_term(p2, p), b)),
                element_equality_formula(C.symbol, apply_term(smul, p), c))))

    # 1. Totality
    tot_target = relational_totality_formula(sig, schema)
    prems_t = (
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        AdmissionAssumptionPremise(C.refl_ref),
    )
    bt = _CertBuilder()
    av = ParameterTerm("hb2r_a", ObjectKind)
    bv = ParameterTerm("hb2r_b", ObjectKind)
    pv = ParameterTerm("hb2r_p", ObjectKind)
    ctx_abp = FormationContext(
        membership_formula(av, A.symbol),
        membership_formula(bv, B.symbol),
        membership_formula(pv, P.symbol))
    sp = apply_term(smul, pv; context=ctx_abp)
    h_ex_p = _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 1), av), bv)
    h_body = _and_i!(bt, _hyp!(bt, 6), _eq_refl!(bt, _hyp!(bt, 2), sp))
    fa_a = tot_target
    fa_b = substitute_bound(fa_a.body, av)
    ex_c = substitute_bound(fa_b.body, bv)
    ex_p_f = substitute_bound(ex_c.body, sp)
    node_t = _fa_i!(bt, fa_a, av, _fa_i!(bt, fa_b, bv,
        _ex_e!(bt, h_ex_p, pv,
            _ex_i!(bt, ex_c, sp,
                _ex_i!(bt, ex_p_f, pv, h_body)))))
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, prems_t, _finish(bt, node_t)))

    # 2. Respectfulness
    rsp_target = relational_respectfulness_formula(sig, schema)
    prems_r = (
        AdmissionAssumptionPremise(A.sym_ref), AdmissionAssumptionPremise(A.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref), AdmissionAssumptionPremise(B.trans_ref),
        AdmissionAssumptionPremise(C.sym_ref), AdmissionAssumptionPremise(C.trans_ref),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)),
        AdmissionAssumptionPremise(op.op_resp_ref),
    )
    br = _CertBuilder()
    a1 = ParameterTerm("hb2r_a1", ObjectKind); b1 = ParameterTerm("hb2r_b1", ObjectKind)
    a2 = ParameterTerm("hb2r_a2", ObjectKind); b2 = ParameterTerm("hb2r_b2", ObjectKind)
    c1 = ParameterTerm("hb2r_c1", ObjectKind); c2 = ParameterTerm("hb2r_c2", ObjectKind)
    pa = ParameterTerm("hb2r_pa", ObjectKind); pb = ParameterTerm("hb2r_pb", ObjectKind)
    ctx_all = FormationContext(
        membership_formula(a1, A.symbol), membership_formula(b1, B.symbol),
        membership_formula(a2, A.symbol), membership_formula(b2, B.symbol),
        membership_formula(c1, C.symbol), membership_formula(c2, C.symbol),
        membership_formula(pa, P.symbol), membership_formula(pb, P.symbol))
    # prems: 1=A_sym,2=A_tr, 3=B_sym,4=B_tr, 5=C_sym,6=C_tr, 7=pair_uniq, 8=smul_resp
    # hyps: 9=a1,10=b1,11=a2,12=b2,13=c1,14=c2,15=ant; pa: 16,17; pb: 18,19
    h_ant = _hyp!(br, 15)
    h_in = _and_l!(br, h_ant)
    h_a_eq = _and_l!(br, h_in); h_b_eq = _and_r!(br, h_in)
    h_m1 = _and_l!(br, _and_r!(br, h_ant)); h_m2 = _and_r!(br, _and_r!(br, h_ant))
    h_pa_proj = _and_l!(br, _hyp!(br, 17)); h_pa_c1 = _and_r!(br, _hyp!(br, 17))
    h_pb_proj = _and_l!(br, _hyp!(br, 19)); h_pb_c2 = _and_r!(br, _hyp!(br, 19))

    p1a = apply_term(p1, pa; context=ctx_all); p2a = apply_term(p2, pa; context=ctx_all)
    p1b = apply_term(p1, pb; context=ctx_all); p2b = apply_term(p2, pb; context=ctx_all)
    sa = apply_term(smul, pa; context=ctx_all); sb = apply_term(smul, pb; context=ctx_all)

    h_p1_eq = _eq_chain!(br, _hyp!(br, 2), _hyp!(br, 1), [
        (p1a, a1, _and_l!(br, h_pa_proj)), (a1, a2, h_a_eq), (a2, p1b, :sym, _and_l!(br, h_pb_proj))
    ])
    h_p2_eq = _eq_chain!(br, _hyp!(br, 4), _hyp!(br, 3), [
        (p2a, b1, _and_r!(br, h_pa_proj)), (b1, b2, h_b_eq), (b2, p2b, :sym, _and_r!(br, h_pb_proj))
    ])
    h_p_eq = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 7), pa), pb), _and_i!(br, h_p1_eq, h_p2_eq))
    h_s_eq = _map_resp!(br, _hyp!(br, 8), pa, pb, h_p_eq)
    h_c_eq = _eq_chain!(br, _hyp!(br, 6), _hyp!(br, 5), [
        (c1, sa, :sym, h_pa_c1), (sa, sb, h_s_eq), (sb, c2, h_pb_c2)
    ])

    f1 = rsp_target
    f2 = substitute_bound(f1.body, a1); f3 = substitute_bound(f2.body, b1)
    f4 = substitute_bound(f3.body, a2); f5 = substitute_bound(f4.body, b2)
    f6 = substitute_bound(f5.body, c1); imp_f = substitute_bound(f6.body, c2)
    node_r = _fa_i!(br, f1, a1, _fa_i!(br, f2, b1, _fa_i!(br, f3, a2, _fa_i!(br, f4, b2,
        _fa_i!(br, f5, c1, _fa_i!(br, f6, c2,
            _imp_i!(br, imp_f.antecedent,
                _ex_e!(br, h_m1, pa, _ex_e!(br, h_m2, pb, h_c_eq)))))))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_r, _finish(br, node_r)))

    # 3. Functionality
    fn_target = relational_functionality_formula(sig, schema)
    prems_f = (
        TheoremPremise(declaration_ref(rsp_thm)),
        AdmissionAssumptionPremise(A.refl_ref),
        AdmissionAssumptionPremise(B.refl_ref),
    )
    bf = _CertBuilder()
    fa = ParameterTerm("hb2rf_a", ObjectKind); fb = ParameterTerm("hb2rf_b", ObjectKind)
    fc1 = ParameterTerm("hb2rf_c1", ObjectKind); fc2 = ParameterTerm("hb2rf_c2", ObjectKind)
    # prems: 1=rsp, 2=A_refl, 3=B_refl; hyps: 4=a, 5=b, 6=c1, 7=c2, 8=(M1 ∧ M2)
    h_r = _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _fa_e!(bf, _hyp!(bf, 1), fa), fb), fa), fb), fc1), fc2)
    h_eqs = _and_i!(bf, _eq_refl!(bf, _hyp!(bf, 2), fa), _eq_refl!(bf, _hyp!(bf, 3), fb))
    h_fc = _imp_e!(bf, h_r, _and_i!(bf, h_eqs, _hyp!(bf, 8)))
    ff1 = fn_target
    ff2 = substitute_bound(ff1.body, fa); ff3 = substitute_bound(ff2.body, fb)
    ff4 = substitute_bound(ff3.body, fc1); fimp = substitute_bound(ff4.body, fc2)
    node_f = _fa_i!(bf, ff1, fa, _fa_i!(bf, ff2, fb, _fa_i!(bf, ff3, fc1, _fa_i!(bf, ff4, fc2,
        _imp_i!(bf, fimp.antecedent, h_fc)))))
    t3, fn_thm = declare_theorem(t2, "$(key)_functionality", "$(name) Functionality",
        fn_target, checked_proof(t2, fn_target, prems_f, _finish(bf, node_f)))

    rel_op = qualify_relational_operation(t3, key, name, sig, schema, tot_thm, fn_thm, rsp_thm)
    return (t3, rel_op)
end

# ===========================================================================
# 2. Equational Law Lifting Helpers (Traditional Axioms -> Relational Laws)
# ===========================================================================
# Given a mature structure whose axioms are formulated using `BinaryOperation`
# (with product presentations) and constant self-maps `e : S → S`, we prove
# the exact `elaborate_term_equation` formula for the relationalized operations
# as a `KernelChecked` theorem directly from the existing axiom evidence!

function _prove_rel_associativity(
        theory::TheorySnapshot, op::BinaryOperation, rel_op::RelationalOperation,
        assoc_ev::AlgebraicEvidence; key::String, name::String)
    S = op.carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    x = alg_var("x", S); y = alg_var("y", S); z = alg_var("z", S)
    lhs = alg_app(rel_op, alg_app(rel_op, x, y), z)
    rhs = alg_app(rel_op, x, alg_app(rel_op, y, z))
    target = elaborate_term_equation(lhs, rhs)
    # Post-order of lhs: (x*y) -> y1, ((x*y)*z) -> y2
    # Post-order of rhs: (y*z) -> y3, (x*(y*z)) -> y4
    # target: ∀x,y,z∈S, ∀y1,y2,y3,y4∈S, (((M(x,y,y1) ∧ M(y1,z,y2)) ∧ M(y,z,y3)) ∧ M(x,y3,y4)) ⇒ y2 =_S y4
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        _premise_for(assoc_ev),
    )
    b = _CertBuilder()
    xv = ParameterTerm("ra_x", ObjectKind); yv = ParameterTerm("ra_y", ObjectKind); zv = ParameterTerm("ra_z", ObjectKind)
    v1 = ParameterTerm("ra_v1", ObjectKind); v2 = ParameterTerm("ra_v2", ObjectKind)
    v3 = ParameterTerm("ra_v3", ObjectKind); v4 = ParameterTerm("ra_v4", ObjectKind)
    pa = ParameterTerm("ra_pa", ObjectKind); pb = ParameterTerm("ra_pb", ObjectKind)
    pc = ParameterTerm("ra_pc", ObjectKind); pd = ParameterTerm("ra_pd", ObjectKind)
    ctx = FormationContext(
        membership_formula(xv, S.symbol), membership_formula(yv, S.symbol), membership_formula(zv, S.symbol),
        membership_formula(v1, S.symbol), membership_formula(v2, S.symbol),
        membership_formula(v3, S.symbol), membership_formula(v4, S.symbol),
        membership_formula(pa, P.symbol), membership_formula(pb, P.symbol),
        membership_formula(pc, P.symbol), membership_formula(pd, P.symbol))
    # prems: 1=sym, 2=trans, 3=assoc
    # hyps: 4=x,5=y,6=z, 7=v1,8=v2,9=v3,10=v4, 11=ant
    # ExistsElim pa: 12=pa, 13=((p1(pa)=x ∧ p2(pa)=y) ∧ μ(pa)=v1)
    # ExistsElim pb: 14=pb, 15=((p1(pb)=v1 ∧ p2(pb)=z) ∧ μ(pb)=v2)
    # ExistsElim pc: 16=pc, 17=((p1(pc)=y ∧ p2(pc)=z) ∧ μ(pc)=v3)
    # ExistsElim pd: 18=pd, 19=((p1(pd)=x ∧ p2(pd)=v3) ∧ μ(pd)=v4)
    gs = _unpack_left_and!(b, _hyp!(b, 11), 4)
    p1a = apply_term(p1, pa; context=ctx); p2a = apply_term(p2, pa; context=ctx); mua = apply_term(mu, pa; context=ctx)
    p1b = apply_term(p1, pb; context=ctx); p2b = apply_term(p2, pb; context=ctx); mub = apply_term(mu, pb; context=ctx)
    p1c = apply_term(p1, pc; context=ctx); p2c = apply_term(p2, pc; context=ctx); muc = apply_term(mu, pc; context=ctx)
    p1d = apply_term(p1, pd; context=ctx); p2d = apply_term(p2, pd; context=ctx); mud = apply_term(mu, pd; context=ctx)

    ha_p = _and_l!(b, _hyp!(b, 13)); ha_v = _and_r!(b, _hyp!(b, 13))
    hb_p = _and_l!(b, _hyp!(b, 15)); hb_v = _and_r!(b, _hyp!(b, 15))
    hc_p = _and_l!(b, _hyp!(b, 17)); hc_v = _and_r!(b, _hyp!(b, 17))
    hd_p = _and_l!(b, _hyp!(b, 19)); hd_v = _and_r!(b, _hyp!(b, 19))

    # associativity_formula(op):
    # ∀p,q,u,v∈P, ((p2(p)=p1(q) ∧ p1(u)=μ(p)) ∧ (p2(u)=p2(q) ∧ (p1(v)=p1(p) ∧ p2(v)=μ(q)))) ⇒ μ(u)=μ(v)
    # Here p=pa, q=pc, u=pb, v=pd!
    c1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p2a, yv, _and_r!(b, ha_p)), (yv, p1c, :sym, _and_l!(b, hc_p))])
    c2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p1b, v1, _and_l!(b, hb_p)), (v1, mua, :sym, ha_v)])
    c3 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p2b, zv, _and_r!(b, hb_p)), (zv, p2c, :sym, _and_r!(b, hc_p))])
    c4 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p1d, xv, _and_l!(b, hd_p)), (xv, p1a, :sym, _and_l!(b, ha_p))])
    c5 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p2d, v3, _and_r!(b, hd_p)), (v3, muc, :sym, hc_v)])
    assoc_ant = _and_i!(b, _and_i!(b, c1, c2), _and_i!(b, c3, _and_i!(b, c4, c5)))
    h_mu_eq = _imp_e!(b, _fa_e!(b, _fa_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 3), pa), pc), pb), pd), assoc_ant)
    h_v_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(v2, mub, :sym, hb_v), (mub, mud, h_mu_eq), (mud, v4, hd_v)])

    f = target
    fs = Tuple{FormalFormula, ParameterTerm}[]
    for pv_ in (xv, yv, zv, v1, v2, v3, v4)
        push!(fs, (f, pv_))
        f = substitute_bound(f.body, pv_)
    end
    node = _ex_e!(b, gs[1], pa, _ex_e!(b, gs[2], pb, _ex_e!(b, gs[3], pc, _ex_e!(b, gs[4], pd, h_v_eq))))
    node = _imp_i!(b, f.antecedent, node)
    for i in length(fs):-1:1
        node = _fa_i!(b, fs[i][1], fs[i][2], node)
    end
    t1, thm = declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
    return t1, register_equational_law(t1, name, thm, lhs, rhs)
end

function _prove_rel_commutativity(
        theory::TheorySnapshot, op::BinaryOperation, rel_op::RelationalOperation,
        comm_ev::AlgebraicEvidence; key::String, name::String)
    S = op.carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    x = alg_var("x", S); y = alg_var("y", S)
    lhs = alg_app(rel_op, x, y)
    rhs = alg_app(rel_op, y, x)
    target = elaborate_term_equation(lhs, rhs)
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        _premise_for(comm_ev),
    )
    b = _CertBuilder()
    xv = ParameterTerm("rc_x", ObjectKind); yv = ParameterTerm("rc_y", ObjectKind)
    v1 = ParameterTerm("rc_v1", ObjectKind); v2 = ParameterTerm("rc_v2", ObjectKind)
    pa = ParameterTerm("rc_pa", ObjectKind); pb = ParameterTerm("rc_pb", ObjectKind)
    ctx = FormationContext(
        membership_formula(xv, S.symbol), membership_formula(yv, S.symbol),
        membership_formula(v1, S.symbol), membership_formula(v2, S.symbol),
        membership_formula(pa, P.symbol), membership_formula(pb, P.symbol))
    # prems: 1=sym, 2=trans, 3=comm; hyps: 4=x,5=y,6=v1,7=v2,8=ant; pa: 9,10; pb: 11,12
    gs = _unpack_left_and!(b, _hyp!(b, 8), 2)
    p1a = apply_term(p1, pa; context=ctx); p2a = apply_term(p2, pa; context=ctx); mua = apply_term(mu, pa; context=ctx)
    p1b = apply_term(p1, pb; context=ctx); p2b = apply_term(p2, pb; context=ctx); mub = apply_term(mu, pb; context=ctx)
    ha_p = _and_l!(b, _hyp!(b, 10)); ha_v = _and_r!(b, _hyp!(b, 10))
    hb_p = _and_l!(b, _hyp!(b, 12)); hb_v = _and_r!(b, _hyp!(b, 12))
    c1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p1a, xv, _and_l!(b, ha_p)), (xv, p2b, :sym, _and_r!(b, hb_p))])
    c2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p2a, yv, _and_r!(b, ha_p)), (yv, p1b, :sym, _and_l!(b, hb_p))])
    h_mu_eq = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 3), pa), pb), _and_i!(b, c1, c2))
    h_v_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(v1, mua, :sym, ha_v), (mua, mub, h_mu_eq), (mub, v2, hb_v)])
    f = target
    fs = Tuple{FormalFormula, ParameterTerm}[]
    for pv_ in (xv, yv, v1, v2)
        push!(fs, (f, pv_))
        f = substitute_bound(f.body, pv_)
    end
    node = _imp_i!(b, f.antecedent, _ex_e!(b, gs[1], pa, _ex_e!(b, gs[2], pb, h_v_eq)))
    for i in length(fs):-1:1
        node = _fa_i!(b, fs[i][1], fs[i][2], node)
    end
    t1, thm = declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
    return t1, register_equational_law(t1, name, thm, lhs, rhs)
end

function _prove_rel_identity_law(
        theory::TheorySnapshot, op::BinaryOperation, rel_op::RelationalOperation,
        id_rel::RelationalOperation, id_sym::FormalTerm,
        id_ev::AlgebraicEvidence, side::Symbol; key::String, name::String)
    S = op.carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    x = alg_var("x", S)
    lhs = side === :left ? alg_app(rel_op, alg_app(id_rel, x), x) : alg_app(rel_op, x, alg_app(id_rel, x))
    rhs = x
    target = elaborate_term_equation(lhs, rhs)
    # target: ∀x∈S, ∀v1,v2∈S, (v1 = e(x) ∧ ∃p∈P, (p1(p)=v1 ∧ p2(p)=x) ∧ μ(p)=v2) ⇒ v2 = x  (for :left)
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        _premise_for(id_ev),
    )
    b = _CertBuilder()
    xv = ParameterTerm("rid_x", ObjectKind)
    v1 = ParameterTerm("rid_v1", ObjectKind); v2 = ParameterTerm("rid_v2", ObjectKind)
    pa = ParameterTerm("rid_pa", ObjectKind)
    ctx = FormationContext(
        membership_formula(xv, S.symbol), membership_formula(v1, S.symbol),
        membership_formula(v2, S.symbol), membership_formula(pa, P.symbol))
    # prems: 1=sym, 2=trans, 3=id_ev; hyps: 4=x, 5=v1, 6=v2, 7=ant; pa: 8=pa, 9=((p1(pa)=.. ∧ p2(pa)=..) ∧ μ(pa)=v2)
    gs = _unpack_left_and!(b, _hyp!(b, 7), 2)
    h_v1_ex = gs[1]
    ex = apply_term(id_sym, xv; context=ctx)
    p1a = apply_term(p1, pa; context=ctx); p2a = apply_term(p2, pa; context=ctx); mua = apply_term(mu, pa; context=ctx)
    ha_p = _and_l!(b, _hyp!(b, 9)); ha_v = _and_r!(b, _hyp!(b, 9))
    # monoid_left_identity_formula: ∀p∈P, p1(p) = e(p2(p)) ⇒ μ(p) = p2(p)
    # Wait: we have p2(pa) = x, so e(x) vs e(p2(pa)) — we need e_resp or e_const!
    # Actually we can use e_const or e_resp. Let's check: id_ev is monoid_left_identity_formula(op, id_sym)
    # which has `p1(p) = e(p2(p)) ⇒ μ(p) = p2(p)`.
    # With e_resp: p2(pa) = x => e(p2(pa)) = e(x) => p1(pa) = v1 = e(x) = e(p2(pa))!
    error("internal: use _prove_rel_identity_law_with_resp")
end

function _prove_rel_identity_law_with_resp(
        theory::TheorySnapshot, op::BinaryOperation, rel_op::RelationalOperation,
        id_rel::RelationalOperation, id_sym::FormalTerm, id_resp_ref,
        id_ev::AlgebraicEvidence, side::Symbol; key::String, name::String)
    S = op.carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    x = alg_var("x", S)
    lhs = side === :left ? alg_app(rel_op, alg_app(id_rel, x), x) : alg_app(rel_op, x, alg_app(id_rel, x))
    rhs = x
    target = elaborate_term_equation(lhs, rhs)
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        AdmissionAssumptionPremise(id_resp_ref),
        _premise_for(id_ev),
    )
    b = _CertBuilder()
    xv = ParameterTerm("rid_x", ObjectKind)
    v1 = ParameterTerm("rid_v1", ObjectKind); v2 = ParameterTerm("rid_v2", ObjectKind)
    pa = ParameterTerm("rid_pa", ObjectKind)
    ctx = FormationContext(
        membership_formula(xv, S.symbol), membership_formula(v1, S.symbol),
        membership_formula(v2, S.symbol), membership_formula(pa, P.symbol))
    # prems: 1=sym, 2=trans, 3=id_resp, 4=id_ev; hyps: 5=x, 6=v1, 7=v2, 8=ant; pa: 9=pa, 10=((p1=..∧p2=..)∧μ=v2)
    gs = _unpack_left_and!(b, _hyp!(b, 8), 2)
    h_v1_ex = gs[1]
    ex = apply_term(id_sym, xv; context=ctx)
    p1a = apply_term(p1, pa; context=ctx); p2a = apply_term(p2, pa; context=ctx); mua = apply_term(mu, pa; context=ctx)
    ha_p = _and_l!(b, _hyp!(b, 10)); ha_v = _and_r!(b, _hyp!(b, 10))
    if side === :left
        # p1a = v1 = e(x) = e(p2a)
        ep2 = apply_term(id_sym, p2a; context=ctx)
        h_e_eq = _map_resp!(b, _hyp!(b, 3), p2a, xv, _and_r!(b, ha_p))
        h_p1_ep2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (p1a, v1, _and_l!(b, ha_p)),
            (v1, ex, h_v1_ex),
            (ex, ep2, :sym, h_e_eq),
        ])
        h_mu_p2 = _imp_e!(b, _fa_e!(b, _hyp!(b, 4), pa), h_p1_ep2)
        h_v2_x = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (v2, mua, :sym, ha_v),
            (mua, p2a, h_mu_p2),
            (p2a, xv, _and_r!(b, ha_p)),
        ])
    else
        # p2a = v1 = e(x) = e(p1a)
        ep1 = apply_term(id_sym, p1a; context=ctx)
        h_e_eq = _map_resp!(b, _hyp!(b, 3), p1a, xv, _and_l!(b, ha_p))
        h_p2_ep1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (p2a, v1, _and_r!(b, ha_p)),
            (v1, ex, h_v1_ex),
            (ex, ep1, :sym, h_e_eq),
        ])
        h_mu_p1 = _imp_e!(b, _fa_e!(b, _hyp!(b, 4), pa), h_p2_ep1)
        h_v2_x = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (v2, mua, :sym, ha_v),
            (mua, p1a, h_mu_p1),
            (p1a, xv, _and_l!(b, ha_p)),
        ])
    end
    f = target
    fs = Tuple{FormalFormula, ParameterTerm}[]
    for pv_ in (xv, v1, v2)
        push!(fs, (f, pv_))
        f = substitute_bound(f.body, pv_)
    end
    node = _imp_i!(b, f.antecedent, _ex_e!(b, gs[2], pa, h_v2_x))
    for i in length(fs):-1:1
        node = _fa_i!(b, fs[i][1], fs[i][2], node)
    end
    t1, thm = declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
    return t1, register_equational_law(t1, name, thm, lhs, rhs)
end

function _prove_rel_inverse_law(
        theory::TheorySnapshot, op::BinaryOperation, rel_op::RelationalOperation,
        id_rel::RelationalOperation, id_sym::FormalTerm, id_resp_ref,
        inv_rel::RelationalOperation, inv_sym::FormalTerm, inv_resp_ref,
        inv_ev::AlgebraicEvidence, side::Symbol; key::String, name::String)
    S = op.carrier
    P = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    x = alg_var("x", S)
    lhs = side === :left ? alg_app(rel_op, alg_app(inv_rel, x), x) : alg_app(rel_op, x, alg_app(inv_rel, x))
    rhs = alg_app(id_rel, x)
    target = elaborate_term_equation(lhs, rhs)
    # guards: 1: v1 = inv(x), 2: M(v1,x,v2) [or M(x,v1,v2)], 3: v3 = e(x)  => v2 = v3
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        AdmissionAssumptionPremise(id_resp_ref),
        AdmissionAssumptionPremise(inv_resp_ref),
        _premise_for(inv_ev),
    )
    b = _CertBuilder()
    xv = ParameterTerm("rinv_x", ObjectKind)
    v1 = ParameterTerm("rinv_v1", ObjectKind); v2 = ParameterTerm("rinv_v2", ObjectKind); v3 = ParameterTerm("rinv_v3", ObjectKind)
    pa = ParameterTerm("rinv_pa", ObjectKind)
    ctx = FormationContext(
        membership_formula(xv, S.symbol), membership_formula(v1, S.symbol),
        membership_formula(v2, S.symbol), membership_formula(v3, S.symbol),
        membership_formula(pa, P.symbol))
    # prems: 1=sym,2=trans,3=id_resp,4=inv_resp,5=inv_ev; hyps: 6=x,7=v1,8=v2,9=v3,10=ant; pa: 11,12
    gs = _unpack_left_and!(b, _hyp!(b, 10), 3)
    invx = apply_term(inv_sym, xv; context=ctx)
    ex = apply_term(id_sym, xv; context=ctx)
    p1a = apply_term(p1, pa; context=ctx); p2a = apply_term(p2, pa; context=ctx); mua = apply_term(mu, pa; context=ctx)
    ha_p = _and_l!(b, _hyp!(b, 12)); ha_v = _and_r!(b, _hyp!(b, 12))
    if side === :left
        invp2 = apply_term(inv_sym, p2a; context=ctx)
        ep2 = apply_term(id_sym, p2a; context=ctx)
        h_inv_eq = _map_resp!(b, _hyp!(b, 4), p2a, xv, _and_r!(b, ha_p))
        h_p1_invp2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (p1a, v1, _and_l!(b, ha_p)), (v1, invx, gs[1]), (invx, invp2, :sym, h_inv_eq)
        ])
        h_mu_ep2 = _imp_e!(b, _fa_e!(b, _hyp!(b, 5), pa), h_p1_invp2)
        h_ep2_ex = _map_resp!(b, _hyp!(b, 3), p2a, xv, _and_r!(b, ha_p))
        h_v2_v3 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (v2, mua, :sym, ha_v), (mua, ep2, h_mu_ep2), (ep2, ex, h_ep2_ex), (ex, v3, :sym, gs[3])
        ])
    else
        invp1 = apply_term(inv_sym, p1a; context=ctx)
        ep1 = apply_term(id_sym, p1a; context=ctx)
        h_inv_eq = _map_resp!(b, _hyp!(b, 4), p1a, xv, _and_l!(b, ha_p))
        h_p2_invp1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (p2a, v1, _and_r!(b, ha_p)), (v1, invx, gs[1]), (invx, invp1, :sym, h_inv_eq)
        ])
        h_mu_ep1 = _imp_e!(b, _fa_e!(b, _hyp!(b, 5), pa), h_p2_invp1)
        h_ep1_ex = _map_resp!(b, _hyp!(b, 3), p1a, xv, _and_l!(b, ha_p))
        h_v2_v3 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (v2, mua, :sym, ha_v), (mua, ep1, h_mu_ep1), (ep1, ex, h_ep1_ex), (ex, v3, :sym, gs[3])
        ])
    end
    f = target
    fs = Tuple{FormalFormula, ParameterTerm}[]
    for pv_ in (xv, v1, v2, v3)
        push!(fs, (f, pv_))
        f = substitute_bound(f.body, pv_)
    end
    node = _imp_i!(b, f.antecedent, _ex_e!(b, gs[2], pa, h_v2_v3))
    for i in length(fs):-1:1
        node = _fa_i!(b, fs[i][1], fs[i][2], node)
    end
    t1, thm = declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
    return t1, register_equational_law(t1, name, thm, lhs, rhs)
end

function _prove_rel_distributivity(
        theory::TheorySnapshot, add_op::BinaryOperation, mul_op::BinaryOperation,
        add_rel::RelationalOperation, mul_rel::RelationalOperation,
        dist_ev::AlgebraicEvidence, side::Symbol; key::String, name::String)
    S = add_op.carrier
    Pa = add_op.presentation.product_carrier
    a1 = add_op.presentation.proj1_sym; a2 = add_op.presentation.proj2_sym; add = add_op.op_sym
    Pm = mul_op.presentation.product_carrier
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    x = alg_var("x", S); y = alg_var("y", S); z = alg_var("z", S)
    lhs = side === :left ?
        alg_app(mul_rel, x, alg_app(add_rel, y, z)) :
        alg_app(mul_rel, alg_app(add_rel, x, y), z)
    rhs = side === :left ?
        alg_app(add_rel, alg_app(mul_rel, x, y), alg_app(mul_rel, x, z)) :
        alg_app(add_rel, alg_app(mul_rel, x, z), alg_app(mul_rel, y, z))
    target = elaborate_term_equation(lhs, rhs)
    # 5 AlgApp nodes in post-order:
    # lhs: s1 = y+z (or x+y) -> v1, m1 = x*v1 (or v1*z) -> v2
    # rhs: m2 = x*y (or x*z) -> v3, m3 = x*z (or y*z) -> v4, s2 = v3+v4 -> v5
    prems = (
        AdmissionAssumptionPremise(S.sym_ref),
        AdmissionAssumptionPremise(S.trans_ref),
        _premise_for(dist_ev),
    )
    b = _CertBuilder()
    xv = ParameterTerm("rd_x", ObjectKind); yv = ParameterTerm("rd_y", ObjectKind); zv = ParameterTerm("rd_z", ObjectKind)
    v1 = ParameterTerm("rd_v1", ObjectKind); v2 = ParameterTerm("rd_v2", ObjectKind)
    v3 = ParameterTerm("rd_v3", ObjectKind); v4 = ParameterTerm("rd_v4", ObjectKind); v5 = ParameterTerm("rd_v5", ObjectKind)
    ps1 = ParameterTerm("rd_s1", ObjectKind); pm1 = ParameterTerm("rd_m1", ObjectKind)
    pm2 = ParameterTerm("rd_m2", ObjectKind); pm3 = ParameterTerm("rd_m3", ObjectKind); ps2 = ParameterTerm("rd_s2", ObjectKind)
    ctx = FormationContext(
        membership_formula(xv, S.symbol), membership_formula(yv, S.symbol), membership_formula(zv, S.symbol),
        membership_formula(v1, S.symbol), membership_formula(v2, S.symbol),
        membership_formula(v3, S.symbol), membership_formula(v4, S.symbol), membership_formula(v5, S.symbol),
        membership_formula(ps1, Pa.symbol), membership_formula(pm1, Pm.symbol),
        membership_formula(pm2, Pm.symbol), membership_formula(pm3, Pm.symbol), membership_formula(ps2, Pa.symbol))
    # prems: 1=sym, 2=trans, 3=dist
    # hyps: 4=x,5=y,6=z, 7=v1,8=v2,9=v3,10=v4,11=v5, 12=ant
    # ExistsElim: ps1(13,14), pm1(15,16), pm2(17,18), pm3(19,20), ps2(21,22)
    gs = _unpack_left_and!(b, _hyp!(b, 12), 5)
    hs1_p = _and_l!(b, _hyp!(b, 14)); hs1_v = _and_r!(b, _hyp!(b, 14))
    hm1_p = _and_l!(b, _hyp!(b, 16)); hm1_v = _and_r!(b, _hyp!(b, 16))
    hm2_p = _and_l!(b, _hyp!(b, 18)); hm2_v = _and_r!(b, _hyp!(b, 18))
    hm3_p = _and_l!(b, _hyp!(b, 20)); hm3_v = _and_r!(b, _hyp!(b, 20))
    hs2_p = _and_l!(b, _hyp!(b, 22)); hs2_v = _and_r!(b, _hyp!(b, 22))

    a1s1 = apply_term(a1, ps1; context=ctx); a2s1 = apply_term(a2, ps1; context=ctx); adds1 = apply_term(add, ps1; context=ctx)
    m1m1 = apply_term(m1, pm1; context=ctx); m2m1 = apply_term(m2, pm1; context=ctx); mulm1 = apply_term(mul, pm1; context=ctx)
    m1m2 = apply_term(m1, pm2; context=ctx); m2m2 = apply_term(m2, pm2; context=ctx); mulm2 = apply_term(mul, pm2; context=ctx)
    m1m3 = apply_term(m1, pm3; context=ctx); m2m3 = apply_term(m2, pm3; context=ctx); mulm3 = apply_term(mul, pm3; context=ctx)
    a1s2 = apply_term(a1, ps2; context=ctx); a2s2 = apply_term(a2, ps2; context=ctx); adds2 = apply_term(add, ps2; context=ctx)

    if side === :left
        # left_distributivity_formula(add_op, mul_op):
        # ∀s∈Pa, ∀m1,m2,m3∈Pm, ∀s2∈Pa,
        # ((m2(m1)=add(s) ∧ (m1(m2)=m1(m1) ∧ m2(m2)=a1(s))) ∧
        #  ((m1(m3)=m1(m1) ∧ m2(m3)=a2(s)) ∧ (a1(s2)=mul(m2) ∧ a2(s2)=mul(m3)))) ⇒ mul(m1)=add(s2)
        c1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m2m1, v1, _and_r!(b, hm1_p)), (v1, adds1, :sym, hs1_v)])
        c2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m1m2, xv, _and_l!(b, hm2_p)), (xv, m1m1, :sym, _and_l!(b, hm1_p))])
        c3 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m2m2, yv, _and_r!(b, hm2_p)), (yv, a1s1, :sym, _and_l!(b, hs1_p))])
        c4 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m1m3, xv, _and_l!(b, hm3_p)), (xv, m1m1, :sym, _and_l!(b, hm1_p))])
        c5 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m2m3, zv, _and_r!(b, hm3_p)), (zv, a2s1, :sym, _and_r!(b, hs1_p))])
        c6 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(a1s2, v3, _and_l!(b, hs2_p)), (v3, mulm2, :sym, hm2_v)])
        c7 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(a2s2, v4, _and_r!(b, hs2_p)), (v4, mulm3, :sym, hm3_v)])
    else
        # right_distributivity_formula(add_op, mul_op):
        # ((m1(m1)=add(s) ∧ (m1(m2)=a1(s) ∧ m2(m2)=m2(m1))) ∧
        #  ((m1(m3)=a2(s) ∧ m2(m3)=m2(m1)) ∧ (a1(s2)=mul(m2) ∧ a2(s2)=mul(m3)))) ⇒ mul(m1)=add(s2)
        c1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m1m1, v1, _and_l!(b, hm1_p)), (v1, adds1, :sym, hs1_v)])
        c2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m1m2, xv, _and_l!(b, hm2_p)), (xv, a1s1, :sym, _and_l!(b, hs1_p))])
        c3 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m2m2, zv, _and_r!(b, hm2_p)), (zv, m2m1, :sym, _and_r!(b, hm1_p))])
        c4 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m1m3, yv, _and_l!(b, hm3_p)), (yv, a2s1, :sym, _and_r!(b, hs1_p))])
        c5 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(m2m3, zv, _and_r!(b, hm3_p)), (zv, m2m1, :sym, _and_r!(b, hm1_p))])
        c6 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(a1s2, v3, _and_l!(b, hs2_p)), (v3, mulm2, :sym, hm2_v)])
        c7 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(a2s2, v4, _and_r!(b, hs2_p)), (v4, mulm3, :sym, hm3_v)])
    end
    dist_ant = _and_i!(b, _and_i!(b, c1, _and_i!(b, c2, c3)), _and_i!(b, _and_i!(b, c4, c5), _and_i!(b, c6, c7)))
    h_eq = _imp_e!(b, _fa_e!(b, _fa_e!(b, _fa_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 3), ps1), pm1), pm2), pm3), ps2), dist_ant)
    h_v_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(v2, mulm1, :sym, hm1_v), (mulm1, adds2, h_eq), (adds2, v5, hs2_v)])

    f = target
    fs = Tuple{FormalFormula, ParameterTerm}[]
    for pv_ in (xv, yv, zv, v1, v2, v3, v4, v5)
        push!(fs, (f, pv_))
        f = substitute_bound(f.body, pv_)
    end
    node = _ex_e!(b, gs[1], ps1, _ex_e!(b, gs[2], pm1, _ex_e!(b, gs[3], pm2, _ex_e!(b, gs[4], pm3, _ex_e!(b, gs[5], ps2, h_v_eq)))))
    node = _imp_i!(b, f.antecedent, node)
    for i in length(fs):-1:1
        node = _fa_i!(b, fs[i][1], fs[i][2], node)
    end
    t1, thm = declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
    return t1, register_equational_law(t1, name, thm, lhs, rhs)
end

# ===========================================================================
# 3. Mature Structure -> GenerativeTheorySpec Bridges
# ===========================================================================

"""
    group_to_generative_spec(theory::TheorySnapshot, G::Group; key_prefix)
        -> (TheorySnapshot, GenerativeTheorySpec, NamedTuple)

Extract a verified, structure-name-agnostic `GenerativeTheorySpec` from a
qualified `Group`, converting `mul`, `inv`, and `e` to `RelationalOperation`s
and proving all 5 group laws as `KernelChecked` `EquationalLaw`s directly from
`G`'s existing axiom evidence (no duplicate axioms declared).
"""
function group_to_generative_spec(theory::TheorySnapshot, G::Group;
        key_prefix::String = "p2b.grp.$(algebra_carrier(G).decl.semantic_key)")
    _verify_group_in_theory(theory, G, "group_to_generative_spec")
    S = algebra_carrier(G)
    t, mul_rel = operation_to_relational(theory, operation(G); key="$(key_prefix).mul", name="mul")
    e_uop = qualify_unary_operation(t, S, S, G.monoid.identity_map, G.monoid.identity_resp_ref)
    t, e_rel = operation_to_relational(t, e_uop; key="$(key_prefix).e", name="e")
    inv_uop = qualify_unary_operation(t, S, S, G.inverse_map, G.inverse_resp_ref)
    t, inv_rel = operation_to_relational(t, inv_uop; key="$(key_prefix).inv", name="inv")

    t, l_assoc = _prove_rel_associativity(t, operation(G), mul_rel, G.monoid.semigroup.associativity;
        key="$(key_prefix).law.assoc", name="associativity")
    t, l_lid = _prove_rel_identity_law_with_resp(t, operation(G), mul_rel, e_rel, G.monoid.identity_sym,
        G.monoid.identity_resp_ref, G.monoid.left_identity, :left;
        key="$(key_prefix).law.left_id", name="left_identity")
    t, l_rid = _prove_rel_identity_law_with_resp(t, operation(G), mul_rel, e_rel, G.monoid.identity_sym,
        G.monoid.identity_resp_ref, G.monoid.right_identity, :right;
        key="$(key_prefix).law.right_id", name="right_identity")
    t, l_linv = _prove_rel_inverse_law(t, operation(G), mul_rel, e_rel, G.monoid.identity_sym,
        G.monoid.identity_resp_ref, inv_rel, G.inverse_sym, G.inverse_resp_ref, G.left_inverse, :left;
        key="$(key_prefix).law.left_inv", name="left_inverse")
    t, l_rinv = _prove_rel_inverse_law(t, operation(G), mul_rel, e_rel, G.monoid.identity_sym,
        G.monoid.identity_resp_ref, inv_rel, G.inverse_sym, G.inverse_resp_ref, G.right_inverse, :right;
        key="$(key_prefix).law.right_inv", name="right_inverse")

    spec = generative_theory_spec(t, [S], [mul_rel, e_rel, inv_rel],
        [l_assoc, l_lid, l_rid, l_linv, l_rinv])
    info = (mul=mul_rel, e=e_rel, inv=inv_rel)
    return t, spec, info
end

"""
    abelian_group_to_generative_spec(theory::TheorySnapshot, AG::AbelianGroup; key_prefix)
        -> (TheorySnapshot, GenerativeTheorySpec, NamedTuple)
"""
function abelian_group_to_generative_spec(theory::TheorySnapshot, AG::AbelianGroup;
        key_prefix::String = "p2b.abgrp.$(algebra_carrier(AG).decl.semantic_key)")
    _verify_abelian_group_in_theory(theory, AG, "abelian_group_to_generative_spec")
    t, gspec, info = group_to_generative_spec(theory, AG.group; key_prefix=key_prefix)
    t, l_comm = _prove_rel_commutativity(t, operation(AG), info.mul, AG.commutativity;
        key="$(key_prefix).law.comm", name="commutativity")
    spec = generative_theory_spec(t, gspec.carriers, gspec.operations, vcat(gspec.laws, [l_comm]))
    return t, spec, info
end

"""
    ring_to_generative_spec(theory::TheorySnapshot, R::Union{Ring, UnitalRing, CommutativeRing}; key_prefix)
        -> (TheorySnapshot, GenerativeTheorySpec, NamedTuple)

Extract a verified `GenerativeTheorySpec` from `Ring`, `UnitalRing`, or `CommutativeRing`,
converting `+`, `·`, `-`, `0` (and `1` if unital) to `RelationalOperation`s and proving all
ring equational laws as `KernelChecked` theorems directly from `R`'s existing axiom evidence.
"""
function ring_to_generative_spec(theory::TheorySnapshot, R::Union{Ring, UnitalRing, CommutativeRing};
        key_prefix::String = "p2b.ring.$(algebra_carrier(R).decl.semantic_key)")
    base_ring = forget_to_ring(R)
    S = algebra_carrier(base_ring)
    t, add_spec, add_info = abelian_group_to_generative_spec(theory, base_ring.additive;
        key_prefix="$(key_prefix).add")
    add_rel = add_info.mul
    zero_rel = add_info.e
    neg_rel = add_info.inv

    t, mul_rel = operation_to_relational(t, multiplicative_operation(base_ring);
        key="$(key_prefix).mul", name="mul")
    t, l_mul_assoc = _prove_rel_associativity(t, multiplicative_operation(base_ring), mul_rel,
        base_ring.multiplicative.associativity;
        key="$(key_prefix).law.mul_assoc", name="mul_associativity")
    t, l_ldist = _prove_rel_distributivity(t, additive_operation(base_ring), multiplicative_operation(base_ring),
        add_rel, mul_rel, base_ring.left_distributivity, :left;
        key="$(key_prefix).law.left_dist", name="left_distributivity")
    t, l_rdist = _prove_rel_distributivity(t, additive_operation(base_ring), multiplicative_operation(base_ring),
        add_rel, mul_rel, base_ring.right_distributivity, :right;
        key="$(key_prefix).law.right_dist", name="right_distributivity")

    ops = UniversalOperation[add_rel, zero_rel, neg_rel, mul_rel]
    laws = EquationalLaw[add_spec.laws..., l_mul_assoc, l_ldist, l_rdist]
    one_rel = nothing

    if R isa UnitalRing || R isa CommutativeRing
        ur = R isa CommutativeRing ? R.unital_ring : R
        one_uop = qualify_unary_operation(t, S, S, ur.multiplicative_monoid.identity_map, ur.multiplicative_monoid.identity_resp_ref)
        t, one_rel = operation_to_relational(t, one_uop; key="$(key_prefix).one", name="one")
        t, l_mul_lid = _prove_rel_identity_law_with_resp(t, multiplicative_operation(base_ring), mul_rel,
            one_rel, ur.multiplicative_monoid.identity_sym, ur.multiplicative_monoid.identity_resp_ref,
            ur.multiplicative_monoid.left_identity, :left;
            key="$(key_prefix).law.mul_left_id", name="mul_left_identity")
        t, l_mul_rid = _prove_rel_identity_law_with_resp(t, multiplicative_operation(base_ring), mul_rel,
            one_rel, ur.multiplicative_monoid.identity_sym, ur.multiplicative_monoid.identity_resp_ref,
            ur.multiplicative_monoid.right_identity, :right;
            key="$(key_prefix).law.mul_right_id", name="mul_right_identity")
        push!(ops, one_rel)
        push!(laws, l_mul_lid, l_mul_rid)
    end

    if R isa CommutativeRing
        t, l_mul_comm = _prove_rel_commutativity(t, multiplicative_operation(base_ring), mul_rel, R.mul_commutativity;
            key="$(key_prefix).law.mul_comm", name="mul_commutativity")
        push!(laws, l_mul_comm)
    end

    spec = generative_theory_spec(t, [S], ops, laws)
    info = (add=add_rel, zero=zero_rel, neg=neg_rel, mul=mul_rel, one=one_rel)
    return t, spec, info
end
