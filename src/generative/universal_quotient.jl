# JMC-ST3: Universal Quotient Carriers, Mathematical Descent & Universal Quotient Algebras
#
# Covers:
#   - ST3-A..D bridge: `construct_quotient_carrier` (foundation-constructed Q = A/E + q : A → Q)
#   - ST3-E: Universal property of quotients (relational & strict descent `f̄ ∘ q = f`)
#   - ST3-F: Automatic quotient-valued map `f : A → B/=_B` from setoid-functional `R : A ↝ B`
#   - ST3-G/H: Multi-sorted congruence obligations & universal quotient operations
#   - ST3-I: KernelChecked pure equational identity inheritance for quotient algebras
#            (with explicit rejection of conditional/quasi-identities!)
#   - ST3-J: Recursive quotient algebra consumption (e.g. Sub(Q), Q/~', Q×B)

# ===========================================================================
# 0. Helper: Convert UnaryOperation to RelationalOperation
# ===========================================================================

"""
    operation_to_relational(theory::TheorySnapshot, op::UnaryOperation;
        key, name) -> (TheorySnapshot, RelationalOperation)

Convert a `UnaryOperation` `f : A → B` into a `RelationalOperation` with graph
schema `M(x, y) := y =_B f(x)`, proving totality, respectfulness, and functionality
as `KernelChecked` theorems.
"""
function operation_to_relational(
        theory::TheorySnapshot,
        op::UnaryOperation;
        key::String = "rel.$(op.op_map.semantic_key)",
        name::String = "Rel($(op.op_map.display_name))")
    A = op.source_carrier
    B = op.target_carrier
    f_sym = op.op_sym
    sig = OperationSignature((A,), B)
    schema = build_relation_schema(sig, (x, y) ->
        element_equality_formula(B.symbol, y, apply_term(f_sym, x)))

    # 1. Totality: ∀x∈A, ∃y∈B, y =_B f(x)
    tot_target = relational_totality_formula(sig, schema)
    bt = _CertBuilder()
    xv = ParameterTerm("u2r_x", ObjectKind)
    ctx_x = FormationContext(membership_formula(xv, A.symbol))
    fx = apply_term(f_sym, xv; context=ctx_x)
    ex_y = substitute_bound(tot_target.body, xv)
    node_t = _fa_i!(bt, tot_target, xv, _ex_i!(bt, ex_y, fx, _eq_refl!(bt, _hyp!(bt, 1), fx)))
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, (AdmissionAssumptionPremise(B.refl_ref),), _finish(bt, node_t)))

    # 2. Respectfulness: ∀x1,x2∈A, ∀y1,y2∈B, (x1 =_A x2 ∧ (y1 =_B f(x1) ∧ y2 =_B f(x2))) ⇒ y1 =_B y2
    rsp_target = relational_respectfulness_formula(sig, schema)
    prems_r = (
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
        AdmissionAssumptionPremise(op.op_resp_ref),
    )
    br = _CertBuilder()
    x1 = ParameterTerm("u2r_x1", ObjectKind); x2 = ParameterTerm("u2r_x2", ObjectKind)
    y1 = ParameterTerm("u2r_y1", ObjectKind); y2 = ParameterTerm("u2r_y2", ObjectKind)
    ctx_all = FormationContext(
        membership_formula(x1, A.symbol), membership_formula(x2, A.symbol),
        membership_formula(y1, B.symbol), membership_formula(y2, B.symbol))
    fx1 = apply_term(f_sym, x1; context=ctx_all); fx2 = apply_term(f_sym, x2; context=ctx_all)
    # prems: 1=B_sym, 2=B_trans, 3=f_resp; hyps: 4=x1, 5=x2, 6=y1, 7=y2, 8=ant
    h_ant = _hyp!(br, 8)
    h_xeq = _and_l!(br, h_ant)
    h_y1 = _and_l!(br, _and_r!(br, h_ant))
    h_y2 = _and_r!(br, _and_r!(br, h_ant))
    h_fxeq = _map_resp!(br, _hyp!(br, 3), x1, x2, h_xeq)
    h_yeq = _eq_chain!(br, _hyp!(br, 2), _hyp!(br, 1), [
        (y1, fx1, h_y1),
        (fx1, fx2, h_fxeq),
        (fx2, y2, :sym, h_y2),
    ])
    fa_x1 = rsp_target
    fa_x2 = substitute_bound(fa_x1.body, x1)
    fa_y1 = substitute_bound(fa_x2.body, x2)
    fa_y2 = substitute_bound(fa_y1.body, y1)
    imp_f = substitute_bound(fa_y2.body, y2)
    node_r = _fa_i!(br, fa_x1, x1, _fa_i!(br, fa_x2, x2, _fa_i!(br, fa_y1, y1, _fa_i!(br, fa_y2, y2,
        _imp_i!(br, imp_f.antecedent, h_yeq)))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_r, _finish(br, node_r)))

    # 3. Functionality from respectfulness + A.refl_ref
    t3, fn_thm = _prove_unary_functionality_from_respectfulness(
        t2, A, B, sig, schema, rsp_thm, key, name)

    rel_op = qualify_relational_operation(t3, key, name, sig, schema, tot_thm, fn_thm, rsp_thm)
    return (t3, rel_op)
end

# ===========================================================================
# 1. Foundation-Constructed Quotient Carrier Bridge (ST3-A..D)
# ===========================================================================

"""
    construct_quotient_carrier(theory::TheorySnapshot, A::AlgebraicCarrier,
        rel_schema::FormalFormula,
        refl_ev::AlgebraicEvidence, sym_ev::AlgebraicEvidence,
        trans_ev::AlgebraicEvidence, eq_compat_ev::AlgebraicEvidence;
        key, name, proj_key, proj_name)
        -> (TheorySnapshot, AlgebraicCarrier, QuotientProjection, NamedTuple)

Automatically construct the foundation-certified quotient carrier `Q = A / E`
and canonical projection `q : A → Q` via `settheory.quotient_carrier.v1`.
Does NOT pre-declare `Q` as a primitive `SetDeclaration`.
"""
function construct_quotient_carrier(
        theory::TheorySnapshot,
        A::AlgebraicCarrier,
        rel_schema::FormalFormula,
        refl_ev::AlgebraicEvidence,
        sym_ev::AlgebraicEvidence,
        trans_ev::AlgebraicEvidence,
        eq_compat_ev::AlgebraicEvidence;
        key::String = "st3.quot.$(A.decl.semantic_key)",
        name::String = "Quotient($(A.decl.display_name))",
        proj_key::String = "$(key).proj",
        proj_name::String = "q_$(A.decl.display_name)")
    prov = SetSemantics._st3_set_theory_provider()
    spec = SetSemantics._build_quotient_carrier_spec(
        theory, A.decl, rel_schema,
        declaration_ref(refl_ev), declaration_ref(sym_ev),
        declaration_ref(trans_ev), declaration_ref(eq_compat_ev))
    ss_res = SetSemantics._admit_quotient_carrier(
        theory, spec, prov.capabilities, prov.issuers,
        "settheory.quotient_carrier.v1", key;
        display_name=name, proj_key=proj_key, proj_name=proj_name)

    t1 = ss_res.theory
    Q_car = qualified_carrier_from_declaration(t1, ss_res.carrier)
    q_op = qualify_unary_operation(t1, A, Q_car, ss_res.proj_map, ss_res.proj_resp_ref)
    q_proj = quotient_projection(
        t1, A, Q_car, q_op, rel_schema,
        ss_res.surjectivity_axiom, ss_res.kernel_fwd_axiom, ss_res.kernel_bwd_axiom)
    return (t1, Q_car, q_proj, ss_res)
end

# ===========================================================================
# 2. Universal Property of Quotients: Mathematical Descent (ST3-E)
# ===========================================================================

"""
    descent_compatibility_formula(A::AlgebraicCarrier, B::AlgebraicCarrier,
        rel_schema::FormalFormula, f_sym::FormalTerm) -> FormalFormula

Formula: `∀a∈A, ∀a'∈A, E(a, a') ⇒ f(a) =_B f(a')`.
"""
function descent_compatibility_formula(
        A::AlgebraicCarrier, B::AlgebraicCarrier,
        rel_schema::FormalFormula, f_sym::FormalTerm)
    return forall_in(A.symbol; name=:a, kind=ObjectKind) do a, ctx_a
        forall_in(A.symbol; name=:ap, kind=ObjectKind, context=ctx_a) do ap, ctx_aa
            implies_formula(
                instantiate_relation_schema(rel_schema, FormalTerm[a], ap; context=ctx_aa),
                element_equality_formula(B.symbol,
                    apply_term(f_sym, a; context=ctx_aa),
                    apply_term(f_sym, ap; context=ctx_aa);
                    formation_context=ctx_aa))
        end
    end
end

"""
    descent_relation_schema(proj::QuotientProjection, f::UnaryOperation) -> FormalFormula

Schema: `∀c∈Q, ∀b∈B, ∃a∈A, q(a) =_Q c ∧ f(a) =_B b`.
"""
function descent_relation_schema(proj::QuotientProjection, f::UnaryOperation)
    A = proj.parent_carrier
    Q = proj.quotient_carrier
    B = f.target_carrier
    f.source_carrier.decl == A.decl || throw(ArgumentError("descent_relation_schema: f source mismatch"))
    q_sym = proj.proj_op.op_sym
    f_sym = f.op_sym
    sig = OperationSignature((Q,), B)
    return build_relation_schema(sig, (c, b) ->
        exists_in(A.symbol, a ->
            and_formula(
                element_equality_formula(Q.symbol, apply_term(q_sym, a), c),
                element_equality_formula(B.symbol, apply_term(f_sym, a), b))))
end

"""
    construct_quotient_descent(theory::TheorySnapshot, proj::QuotientProjection,
        f::UnaryOperation, compat_ev::AlgebraicEvidence;
        key, name, elevate_strict=true) -> NamedTuple

Construct the descended relation `D : Q ↝ B` for `f : A → B` with `E(a,a') ⇒ f(a) =_B f(a')`.
Proves totality, respectfulness, functionality, and factoring (`∀a∈A, D(q(a), f(a))`)
as `KernelChecked` theorems without global representative choice.
If `elevate_strict=true` and `B` has certified strict equality, also elevates `D` via
ST2 `elevate_relational_to_map` to a foundation-constructed `MapDeclaration` `f̄ : Q → B`
and proves `∀a∈A, f̄(q(a)) =_B f(a)` (`KernelChecked`).
"""
function construct_quotient_descent(
        theory::TheorySnapshot,
        proj::QuotientProjection,
        f::UnaryOperation,
        compat_ev::AlgebraicEvidence;
        key::String = "st3.descent.$(f.key)",
        name::String = "Descent($(f.key))",
        elevate_strict::Bool = true)
    A = proj.parent_carrier
    Q = proj.quotient_carrier
    B = f.target_carrier
    f.source_carrier.decl == A.decl || throw(ArgumentError("descent f source mismatch"))
    q_sym = proj.proj_op.op_sym
    f_sym = f.op_sym

    _verify_evidence(theory, compat_ev,
        descent_compatibility_formula(A, B, proj.rel_schema, f_sym),
        "construct_quotient_descent compatibility")

    sig = OperationSignature((Q,), B)
    D_schema = descent_relation_schema(proj, f)

    # 1. Totality: ∀c∈Q, ∃b∈B, ∃a∈A, q(a) =_Q c ∧ f(a) =_B b
    tot_target = relational_totality_formula(sig, D_schema)
    prems_tot = (_premise_for(proj.surjective_ev), AdmissionAssumptionPremise(B.refl_ref))
    bt = _CertBuilder()
    c_v = ParameterTerm("desc_tot_c", ObjectKind)
    a_v = ParameterTerm("desc_tot_a", ObjectKind)
    ctx_ca = FormationContext(membership_formula(c_v, Q.symbol), membership_formula(a_v, A.symbol))
    ctx_c = FormationContext(membership_formula(c_v, Q.symbol))
    fa_t = apply_term(f_sym, a_v; context=ctx_ca)
    # prems: 1=surj, 2=B_refl; 3=(c∈Q); ExistsElim(surj(c), a_v) -> 4=(a∈A), 5=(q(a)=_Q c)
    h_surj = _fa_e!(bt, _hyp!(bt, 1), c_v)
    h_fa_refl = _eq_refl!(bt, _hyp!(bt, 2), fa_t)
    h_conj = _and_i!(bt, _hyp!(bt, 5), h_fa_refl)
    ex_a_f = exists_in(A.symbol; context=ctx_ca) do a_, ctx_
        and_formula(
            element_equality_formula(Q.symbol, apply_term(q_sym, a_; context=ctx_), c_v; formation_context=ctx_),
            element_equality_formula(B.symbol, apply_term(f_sym, a_; context=ctx_), fa_t; formation_context=ctx_))
    end
    ex_b_f = exists_in(B.symbol; context=ctx_c) do b_, ctx_b
        exists_in(A.symbol; context=ctx_b) do a_, ctx_
            and_formula(
                element_equality_formula(Q.symbol, apply_term(q_sym, a_; context=ctx_), c_v; formation_context=ctx_),
                element_equality_formula(B.symbol, apply_term(f_sym, a_; context=ctx_), b_; formation_context=ctx_))
        end
    end
    node_t = _fa_i!(bt, tot_target, c_v,
        _ex_e!(bt, h_surj, a_v,
            _ex_i!(bt, ex_b_f, fa_t,
                _ex_i!(bt, ex_a_f, a_v, h_conj))))
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, prems_tot, _finish(bt, node_t)))

    # 2. Respectfulness:
    # ∀c1,c2∈Q, ∀b1,b2∈B, (c1 =_Q c2 ∧ (D(c1,b1) ∧ D(c2,b2))) ⇒ b1 =_B b2
    rsp_target = relational_respectfulness_formula(sig, D_schema)
    prems_rsp = (
        AdmissionAssumptionPremise(Q.sym_ref),
        AdmissionAssumptionPremise(Q.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
        _premise_for(proj.kernel_fwd_ev),
        _premise_for(compat_ev),
    )
    br = _CertBuilder()
    c1 = ParameterTerm("dr_c1", ObjectKind); c2 = ParameterTerm("dr_c2", ObjectKind)
    b1 = ParameterTerm("dr_b1", ObjectKind); b2 = ParameterTerm("dr_b2", ObjectKind)
    a1 = ParameterTerm("dr_a1", ObjectKind); a2 = ParameterTerm("dr_a2", ObjectKind)
    # prems: 1=Q_sym, 2=Q_trans, 3=B_sym, 4=B_trans, 5=kfwd, 6=compat
    # hyps: 7=c1∈Q, 8=c2∈Q, 9=b1∈B, 10=b2∈B, 11=ant
    # ExistsElim(D(c1,b1), a1): 12=a1∈A, 13=(q(a1)=c1 ∧ f(a1)=b1)
    # ExistsElim(D(c2,b2), a2): 14=a2∈A, 15=(q(a2)=c2 ∧ f(a2)=b2)
    ctx_all = FormationContext(
        membership_formula(c1, Q.symbol), membership_formula(c2, Q.symbol),
        membership_formula(b1, B.symbol), membership_formula(b2, B.symbol),
        membership_formula(a1, A.symbol), membership_formula(a2, A.symbol))
    qa1 = apply_term(q_sym, a1; context=ctx_all); qa2 = apply_term(q_sym, a2; context=ctx_all)
    fa1 = apply_term(f_sym, a1; context=ctx_all); fa2 = apply_term(f_sym, a2; context=ctx_all)

    h_ant = _hyp!(br, 11)
    h_c_eq = _and_l!(br, h_ant)
    h_d1 = _and_l!(br, _and_r!(br, h_ant))
    h_d2 = _and_r!(br, _and_r!(br, h_ant))
    h_qa1_c1 = _and_l!(br, _hyp!(br, 13)); h_fa1_b1 = _and_r!(br, _hyp!(br, 13))
    h_qa2_c2 = _and_l!(br, _hyp!(br, 15)); h_fa2_b2 = _and_r!(br, _hyp!(br, 15))

    # q(a1) = c1 = c2 = q(a2)
    h_qa_eq = _eq_chain!(br, _hyp!(br, 2), _hyp!(br, 1), [
        (qa1, c1, h_qa1_c1),
        (c1, c2, h_c_eq),
        (c2, qa2, :sym, h_qa2_c2),
    ])
    # E(a1, a2) from kernel_fwd
    h_E = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 5), a1), a2), h_qa_eq)
    # f(a1) =_B f(a2) from compat_ev
    h_fa_eq = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 6), a1), a2), h_E)
    # b1 = f(a1) = f(a2) = b2
    h_b_eq = _eq_chain!(br, _hyp!(br, 4), _hyp!(br, 3), [
        (b1, fa1, :sym, h_fa1_b1),
        (fa1, fa2, h_fa_eq),
        (fa2, b2, h_fa2_b2),
    ])

    fa_c1 = rsp_target
    fa_c2 = substitute_bound(fa_c1.body, c1)
    fa_b1 = substitute_bound(fa_c2.body, c2)
    fa_b2 = substitute_bound(fa_b1.body, b1)
    imp_f = substitute_bound(fa_b2.body, b2)

    node_r = _fa_i!(br, fa_c1, c1,
        _fa_i!(br, fa_c2, c2,
            _fa_i!(br, fa_b1, b1,
                _fa_i!(br, fa_b2, b2,
                    _imp_i!(br, imp_f.antecedent,
                        _ex_e!(br, h_d1, a1,
                            _ex_e!(br, h_d2, a2, h_b_eq)))))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_rsp, _finish(br, node_r)))

    # 3. Functionality from respectfulness + Q.refl_ref
    t3, fn_thm = _prove_unary_functionality_from_respectfulness(
        t2, Q, B, sig, D_schema, rsp_thm, key, name)

    desc_rel = qualify_relational_operation(t3, key, name, sig, D_schema, tot_thm, fn_thm, rsp_thm)

    # 4. Factoring theorem: ∀a∈A, D(q(a), f(a))
    fac_target = forall_in(A.symbol; name=:a, kind=ObjectKind) do a, ctx_a
        instantiate_relation_schema(D_schema,
            FormalTerm[apply_term(q_sym, a; context=ctx_a)],
            apply_term(f_sym, a; context=ctx_a);
            context=ctx_a)
    end
    prems_fac = (AdmissionAssumptionPremise(Q.refl_ref), AdmissionAssumptionPremise(B.refl_ref))
    bf = _CertBuilder()
    a_f = ParameterTerm("dfac_a", ObjectKind)
    ctx_af = FormationContext(membership_formula(a_f, A.symbol))
    qaf = apply_term(q_sym, a_f; context=ctx_af)
    faf = apply_term(f_sym, a_f; context=ctx_af)
    ex_fac = substitute_bound(fac_target.body, a_f)
    h_fconj = _and_i!(bf, _eq_refl!(bf, _hyp!(bf, 1), qaf), _eq_refl!(bf, _hyp!(bf, 2), faf))
    node_f = _fa_i!(bf, fac_target, a_f, _ex_i!(bf, ex_fac, a_f, h_fconj))
    t4, fac_thm = declare_theorem(t3, "$(key)_factoring", "$(name) Factoring",
        fac_target, checked_proof(t3, fac_target, prems_fac, _finish(bf, node_f)))

    # 5. Optional strict elevation if B has certified strict equality
    strict_map = nothing
    strict_factor_thm = nothing
    elev_res = nothing
    if elevate_strict && SetSemantics._is_strict_equality_interpretation(carrier_equality_interpretation(B.decl))
        elev_res = form_map_from_functional_relation(t4, desc_rel,
            "$(key)_strict_map", "$(name)_Map";
            provider=SetSemantics._st3_set_theory_provider())
        t4 = elev_res.theory
        strict_map = qualify_unary_operation(t4, Q, B,
            elev_res.map_decl, elev_res.map_resp_ref)
        fbar_sym = strict_map.op_sym
        # Prove ∀a∈A, f̄(q(a)) =_B f(a) from graph correspondence + factoring
        sf_target = forall_in(A.symbol; name=:a, kind=ObjectKind) do a, ctx_a
            element_equality_formula(B.symbol,
                apply_term(fbar_sym, apply_term(q_sym, a; context=ctx_a); context=ctx_a),
                apply_term(f_sym, a; context=ctx_a);
                formation_context=ctx_a)
        end
        prems_sf = (
            TheoremPremise(declaration_ref(fac_thm)),
            TopLevelAxiomPremise(declaration_ref(elev_res.correspondence_axiom)),
            AdmissionAssumptionPremise(B.sym_ref),
        )
        bsf = _CertBuilder()
        a_s = ParameterTerm("dsf_a", ObjectKind)
        ctx_as = FormationContext(membership_formula(a_s, A.symbol))
        qas = apply_term(q_sym, a_s; context=ctx_as)
        fas = apply_term(f_sym, a_s; context=ctx_as)
        fbar_qas = apply_term(fbar_sym, qas; context=ctx_as)
        h_d_qa_fa = _fa_e!(bsf, _hyp!(bsf, 1), a_s)
        h_iff = _fa_e!(bsf, _fa_e!(bsf, _hyp!(bsf, 2), qas), fas)
        h_fa_eq_fbar = _imp_e!(bsf, _and_l!(bsf, h_iff), h_d_qa_fa)
        h_fbar_eq_fa = _eq_sym!(bsf, _hyp!(bsf, 3), fas, fbar_qas, h_fa_eq_fbar)
        node_sf = _fa_i!(bsf, sf_target, a_s, h_fbar_eq_fa)
        t4, strict_factor_thm = declare_theorem(t4, "$(key)_strict_factoring", "$(name) Strict Factoring",
            sf_target, checked_proof(t4, sf_target, prems_sf, _finish(bsf, node_sf)))
    end

    return (
        theory = t4,
        descent_rel = desc_rel,
        factoring_thm = fac_thm,
        strict_map = strict_map,
        strict_factoring_thm = strict_factor_thm,
        elevation_result = elev_res,
    )
end

# ===========================================================================
# 3. Automatic Quotient-Valued Map (ST3-F)
# ===========================================================================

"""
    construct_automatic_quotient_valued_map(theory::TheorySnapshot,
        R::RelationalOperation; key, name) -> NamedTuple

Given a unary setoid-functional `R : A ↝ B` (where `B` may be a non-trivial setoid),
automatically:
1. Constructs the foundation-certified quotient carrier `Q = B / =_B` and `q : B → Q`
   (using `B`'s own setoid equality `=_B` as the equivalence relation; no pre-declared `Q`!).
2. Composes `R_Q = q ∘ R : A ↝ Q` via ST2 `compose_relational_operations`.
3. Elevates `R_Q : A ↝ Q` via ST2 `elevate_relational_to_map` into a foundation-constructed
   `MapDeclaration` `f : A → Q` (valid because `Q` has certified strict extensional equality!).
Zero Choice, zero LEM.
"""
function construct_automatic_quotient_valued_map(
        theory::TheorySnapshot,
        R::RelationalOperation;
        key::String = "st3.qval.$(R.key)",
        name::String = "QuotientValued($(R.name))")
    arity(R.signature) == 1 || throw(ArgumentError("construct_automatic_quotient_valued_map requires unary R"))
    B = R.signature.output_sort
    # Equivalence relation E(x, y) := (x =_B y)
    eq_schema = forall_in(B.symbol; name=:x, kind=ObjectKind) do x, ctx_x
        forall_in(B.symbol; name=:y, kind=ObjectKind, context=ctx_x) do y, ctx_xy
            element_equality_formula(B.symbol, x, y; formation_context=ctx_xy)
        end
    end
    # Prove trivial eq_compat: ∀x,y∈B, x =_B y ⇒ x =_B y
    compat_f = SetSemantics._quotient_eq_compat_formula(B.symbol, ObjectKind, eq_schema)
    bc = _CertBuilder()
    x_v = ParameterTerm("qv_x", ObjectKind); y_v = ParameterTerm("qv_y", ObjectKind)
    fa_y = substitute_bound(compat_f.body, x_v)
    imp_f = substitute_bound(fa_y.body, y_v)
    # hyps: 1=(x∈B), 2=(y∈B), 3=(x=_B y)
    node_c = _fa_i!(bc, compat_f, x_v, _fa_i!(bc, fa_y, y_v, _imp_i!(bc, imp_f.antecedent, _hyp!(bc, 3))))
    t1, compat_thm = declare_theorem(theory, "$(key)_eq_compat", "$(name) EqCompat",
        compat_f, checked_proof(theory, compat_f, (), _finish(bc, node_c)))

    # Promote B's admission assumptions (refl, sym, trans) into KernelChecked theorems so
    # they have DeclarationRefs for `_build_quotient_carrier_spec`
    refl_f = SetSemantics._quotient_reflexivity_formula(B.symbol, ObjectKind, eq_schema)
    sym_f  = SetSemantics._quotient_symmetry_formula(B.symbol, ObjectKind, eq_schema)
    trans_f = SetSemantics._quotient_transitivity_formula(B.symbol, ObjectKind, eq_schema)
    b1 = _CertBuilder(); t2, refl_thm = declare_theorem(t1, "$(key)_refl", "$(name) Refl",
        refl_f, checked_proof(t1, refl_f, (AdmissionAssumptionPremise(B.refl_ref),), _finish(b1, _hyp!(b1, 1))))
    b2 = _CertBuilder(); t3, sym_thm = declare_theorem(t2, "$(key)_sym", "$(name) Sym",
        sym_f, checked_proof(t2, sym_f, (AdmissionAssumptionPremise(B.sym_ref),), _finish(b2, _hyp!(b2, 1))))
    b3 = _CertBuilder(); t4, trans_thm = declare_theorem(t3, "$(key)_trans", "$(name) Trans",
        trans_f, checked_proof(t3, trans_f, (AdmissionAssumptionPremise(B.trans_ref),), _finish(b3, _hyp!(b3, 1))))

    # 1. Construct Q = B / =_B
    t5, Q_car, q_proj, q_ss = construct_quotient_carrier(
        t4, B, eq_schema, refl_thm, sym_thm, trans_thm, compat_thm;
        key="$(key)_Q", name="$(name)_Q", proj_key="$(key)_q", proj_name="$(name)_q")

    # 2. Compose R_Q = q ∘ R : A ↝ Q
    t6, q_rel = operation_to_relational(t5, q_proj.proj_op; key="$(key)_q_rel", name="$(name) q_rel")
    t7, R_Q = compose_relational_operations(t6, q_rel, R, "$(key)_R_Q", "$(name) R_Q")

    # 3. Elevate R_Q : A ↝ Q to strict MapDeclaration f : A → Q via ST2
    elev = form_map_from_functional_relation(t7, R_Q, "$(key)_map", "$(name)_Map";
        provider=SetSemantics._st3_set_theory_provider())
    t8 = elev.theory
    map_op = qualify_unary_operation(t8, R.signature.input_sorts[1], Q_car,
        elev.map_decl, elev.map_resp_ref)

    return (
        theory = t8,
        quotient_carrier = Q_car,
        projection = q_proj,
        quotient_ss_result = q_ss,
        composed_rel = R_Q,
        map_op = map_op,
        elevation_result = elev,
    )
end

# ===========================================================================
# 4. Universal Multi-Sorted Quotient Algebras (ST3-G, ST3-H, ST3-I)
# ===========================================================================

"""
    congruence_obligation_formula(op::UniversalOperation,
        rel_schemas::AbstractDict{String, FormalFormula}) -> FormalFormula

Generate the relational congruence obligation for `op` under per-sort equivalence
relations `rel_schemas[sort_key]`:
- Nullary: `∀y1,y2∈T, (M(y1) ∧ M(y2)) ⇒ y1 ~_T y2`
- n-ary:   `∀x1..xn, ∀x1'..xn', ∀y1,y2∈T, ((⋀_i x_i ~_i x_i') ∧ (M(x,y1) ∧ M(x',y2))) ⇒ y1 ~_T y2`
"""
function congruence_obligation_formula(
        op::UniversalOperation,
        rel_schemas::AbstractDict{String, <:FormalFormula})
    sig = operation_signature(op)
    n = arity(sig)
    T = output_sort(sig)
    rel_T = rel_schemas[T.decl.semantic_key]
    M_A = operation_graph_schema(op)
    if n == 0
        return forall_in(T.symbol, y1 ->
            forall_in(T.symbol, y2 ->
                implies_formula(
                    and_formula(
                        instantiate_relation_schema(M_A, FormalTerm[], y1),
                        instantiate_relation_schema(M_A, FormalTerm[], y2)),
                    instantiate_relation_schema(rel_T, FormalTerm[y1], y2))))
    end
    function bind_xs(idx::Int, xs::Vector{FormalTerm})
        if idx > n
            return bind_xps(1, xs, FormalTerm[])
        end
        return forall_in(sig.input_sorts[idx].symbol, x -> bind_xs(idx + 1, vcat(xs, FormalTerm[x])))
    end
    function bind_xps(idx::Int, xs::Vector{FormalTerm}, xps::Vector{FormalTerm})
        if idx > n
            return forall_in(T.symbol, y1 ->
                forall_in(T.symbol, y2 -> begin
                    rel_ins = [instantiate_relation_schema(
                        rel_schemas[sig.input_sorts[i].decl.semantic_key],
                        FormalTerm[xs[i]], xps[i]) for i in 1:n]
                    rel_conj = foldl((a, b) -> and_formula(a, b), rel_ins)
                    m_conj = and_formula(
                        instantiate_relation_schema(M_A, xs, y1),
                        instantiate_relation_schema(M_A, xps, y2))
                    implies_formula(
                        and_formula(rel_conj, m_conj),
                        instantiate_relation_schema(rel_T, FormalTerm[y1], y2))
                end))
        end
        return forall_in(sig.input_sorts[idx].symbol, xp -> bind_xps(idx + 1, xs, vcat(xps, FormalTerm[xp])))
    end
    return bind_xs(1, FormalTerm[])
end

struct QualifiedQuotientAlgebra
    parent_spec::GenerativeTheorySpec
    quotient_spec::GenerativeTheorySpec
    projections::Dict{String, QuotientProjection}
    op_map::Dict{String, RelationalOperation}
    ss_results::Dict{String, NamedTuple}
    inherited_laws::Vector{EquationalLaw}
    skipped_conditional_laws::Vector{EquationalLaw}
end

"""Translate a parent-algebra `AlgTerm` `t` into `t_Q` over the quotient operations."""
function lift_term_to_quotient(qalg::QualifiedQuotientAlgebra, t::AlgTerm)
    if t isa AlgVar
        proj = qalg.projections[t.carrier.decl.semantic_key]
        return AlgVar(t.name, proj.quotient_carrier)
    elseif t isa AlgApp
        rel_op = qalg.op_map[operation_key(t.op)]
        lifted_args = Tuple(lift_term_to_quotient(qalg, a) for a in t.args)
        return AlgApp(rel_op, lifted_args)
    end
    error("Unsupported AlgTerm in lift_term_to_quotient: $(typeof(t))")
end

struct _QuotEvalNode
    p_term::AlgTerm
    q_val::FormalTerm     # value in Q_s for this subterm
    m_slot::Int           # hyp index for M_Q(children_q_vals, q_val)
    children::Vector{_QuotEvalNode}
end

"""
    inherit_quotient_equational_identity(theory::TheorySnapshot,
        qalg::QualifiedQuotientAlgebra, parent_law::EquationalLaw;
        key, name) -> (TheorySnapshot, Theorem)

Automatically inherit a PURE equational identity (`isempty(parent_law.conditions)`)
from `qalg.parent_spec` to `qalg.quotient_spec`, producing a `KernelChecked` `Theorem`
for `t_Q = u_Q` in `theory`.

Explicitly REJECTS conditional / quasi-identities (`!isempty(parent_law.conditions)`),
which are NOT preserved in general under quotient homomorphisms.
"""
function inherit_quotient_equational_identity(
        theory::TheorySnapshot,
        qalg::QualifiedQuotientAlgebra,
        parent_law::EquationalLaw;
        key::String = "st3.qinherit.$(parent_law.name)",
        name::String = "Quotient inherited identity $(parent_law.name)",
        proj_pres_thms::AbstractDict{String, Theorem} = Dict{String, Theorem}())
    isempty(parent_law.conditions) || throw(ArgumentError(
        "ST3-I soundness boundary: conditional/quasi-identity '$(parent_law.name)' " *
        "cannot be unconditionally inherited by a quotient algebra (quotients preserve " *
        "pure equational identities, not general quasi-identities)."))
    _verify_evidence(theory, parent_law.evidence, parent_law.formula,
        "inherit_quotient_equational_identity parent_law")

    t_parent = parent_law.lhs
    u_parent = parent_law.rhs
    t_quot = lift_term_to_quotient(qalg, t_parent)
    u_quot = lift_term_to_quotient(qalg, u_parent)
    target = elaborate_term_equation(t_quot, u_quot)

    out_p_car = term_carrier(t_parent)
    proj_out = qalg.projections[out_p_car.decl.semantic_key]
    Q_out = proj_out.quotient_carrier

    # Collect parent carriers and parent operations
    p_cars = AlgebraicCarrier[]; seen_c = Set{String}()
    p_ops = UniversalOperation[]; seen_o = Set{String}()
    _collect_term_carriers!(p_cars, seen_c, t_parent)
    _collect_term_carriers!(p_cars, seen_c, u_parent)
    _collect_term_ops!(p_ops, seen_o, t_parent)
    _collect_term_ops!(p_ops, seen_o, u_parent)

    prems = Any[_premise_for(parent_law.evidence)]
    law_idx = 1

    q_refl_idx  = Dict{String, Int}()
    q_sym_idx   = Dict{String, Int}()
    q_trans_idx = Dict{String, Int}()
    surj_idx    = Dict{String, Int}()
    pi_resp_idx = Dict{String, Int}()
    for c in p_cars
        ck = c.decl.semantic_key
        pr = qalg.projections[ck]
        Qc = pr.quotient_carrier
        push!(prems, AdmissionAssumptionPremise(Qc.refl_ref));  q_refl_idx[ck]  = length(prems)
        push!(prems, AdmissionAssumptionPremise(Qc.sym_ref));   q_sym_idx[ck]   = length(prems)
        push!(prems, AdmissionAssumptionPremise(Qc.trans_ref)); q_trans_idx[ck] = length(prems)
        push!(prems, _premise_for(pr.surjective_ev));           surj_idx[ck]    = length(prems)
        push!(prems, AdmissionAssumptionPremise(pr.proj_op.op_resp_ref)); pi_resp_idx[ck] = length(prems)
    end

    p_tot_idx  = Dict{String, Int}()
    q_resp_idx = Dict{String, Int}()
    proj_pres_idx = Dict{String, Int}()
    for op in p_ops
        ok = operation_key(op)
        q_op = qalg.op_map[ok]
        push!(prems, _premise_for(arity(q_op) == 0 ? q_op.functionality : q_op.respectfulness))
        q_resp_idx[ok] = length(prems)
        if op isa RelationalOperation
            push!(prems, _premise_for(op.totality))
            p_tot_idx[ok] = length(prems)
        else
            error("inherit_quotient_equational_identity: parent operation $ok must be RelationalOperation")
        end
        if haskey(proj_pres_thms, ok)
            push!(prems, TheoremPremise(declaration_ref(proj_pres_thms[ok])))
            proj_pres_idx[ok] = length(prems)
        end
    end

    vars_q = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars_q, seen_v, t_quot)
    _collect_vars!(vars_q, seen_v, u_quot)
    vars_p = AlgVar[]; seen_vp = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars_p, seen_vp, t_parent)
    _collect_vars!(vars_p, seen_vp, u_parent)
    p_var_car = Dict(v.name => v.carrier for v in vars_p)

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    ctx_mems = FormalFormula[]

    # 1. Outer ∀q_i ∈ Q_{s_i}
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    env_q = Dict{String, FormalTerm}()
    cur_f = target
    for v in vars_q
        qv = ParameterTerm("qi_$(v.name)", ObjectKind)
        push!(fa_stack, (cur_f, qv))
        env_q[v.name] = qv
        push!(ctx_mems, membership_formula(qv, v.carrier.symbol))
        next_h += 1
        cur_f = substitute_bound(cur_f.body, qv)
    end

    # 2. Walk t_parent and u_parent in exact `elaborate_term_equation` post-order,
    #    stripping ∀y_w ∈ Q_T binders and recording guard indices.
    guard_count = Ref(0)
    function _walk_elab(t_p::AlgTerm)
        if t_p isa AlgVar
            return _QuotEvalNode(t_p, env_q[t_p.name], 0, _QuotEvalNode[])
        end
        app = t_p::AlgApp
        children = _QuotEvalNode[_walk_elab(a) for a in app.args]
        yw = fresh_p("qi_y")
        Tc = qalg.projections[term_carrier(app).decl.semantic_key].quotient_carrier
        push!(fa_stack, (cur_f, yw))
        push!(ctx_mems, membership_formula(yw, Tc.symbol))
        next_h += 1
        cur_f = substitute_bound(cur_f.body, yw)
        guard_count[] += 1
        return _QuotEvalNode(t_p, yw, guard_count[], children)
    end

    lhs_node = _walk_elab(t_parent)
    rhs_node = _walk_elab(u_parent)
    has_guards = guard_count[] > 0
    imp_ant = has_guards ? (cur_f::ImpliesFormula).antecedent : nothing
    ant_h = 0
    if has_guards
        ant_h = next_h
        next_h += 1
    end

    # 3. Plan surjectivity witness eliminations for each variable q_i -> x_i ∈ S_{s_i}
    env_p = Dict{String, FormalTerm}()
    var_peq_h = Dict{String, Int}()
    surj_elims = Tuple{Int, ParameterTerm, String}[]
    for v in vars_q
        pc = p_var_car[v.name]
        xi = fresh_p("qi_x_$(v.name)")
        env_p[v.name] = xi
        push!(ctx_mems, membership_formula(xi, pc.symbol))
        next_h += 1 # xi ∈ S
        var_peq_h[v.name] = next_h; next_h += 1 # π(xi) = q_i
        push!(surj_elims, (surj_idx[pc.decl.semantic_key], xi, v.name))
    end

    # Helper to construct M_Q(π(a1)..π(ak), π(v)) from M_A(a1..ak, v)
    function _build_mq_from_ma(op::UniversalOperation, a_vals::Vector{FormalTerm}, v_val::FormalTerm,
            h_ma::Int, ctx::FormationContext)
        sig = operation_signature(op)
        n = arity(sig)
        T = output_sort(sig)
        pr_T = qalg.projections[T.decl.semantic_key]
        pi_T = pr_T.proj_op.op_sym
        pi_v = apply_term(pi_T, v_val; context=ctx)
        pi_as = FormalTerm[apply_term(qalg.projections[sig.input_sorts[i].decl.semantic_key].proj_op.op_sym,
            a_vals[i]; context=ctx) for i in 1:n]

        h_piv_refl = _eq_refl!(b, _hyp!(b, q_refl_idx[T.decl.semantic_key]), pi_v)
        m_core = _and_i!(b, h_ma, h_piv_refl)
        inner = if n == 0
            m_core
        else
            peqs = Int[_eq_refl!(b, _hyp!(b, q_refl_idx[sig.input_sorts[i].decl.semantic_key]), pi_as[i]) for i in 1:n]
            _and_i!(b, _pack_left_and!(b, peqs), m_core)
        end

        q_op = qalg.op_map[operation_key(op)]
        mq_f = instantiate_relation_schema(q_op.rel_schema, pi_as, pi_v; context=ctx)
        ex_fs = FormalFormula[]
        cf = mq_f
        for i in 1:n
            push!(ex_fs, cf)
            cf = substitute_bound(cf.body, a_vals[i])
        end
        node = _ex_i!(b, cf, v_val, inner)
        for i in n:-1:1
            node = _ex_i!(b, ex_fs[i], a_vals[i], node)
        end
        return node, pi_as, pi_v
    end

    # Flatten all AlgApp nodes in post-order (exact same order as parent_law's ∀v_j binders & guards!)
    all_apps = _QuotEvalNode[]
    function _collect_apps!(nd::_QuotEvalNode)
        for ch in nd.children; _collect_apps!(ch); end
        if nd.p_term isa AlgApp
            push!(all_apps, nd)
        end
    end
    _collect_apps!(lhs_node)
    _collect_apps!(rhs_node)

    # Plan totality ExistsElim for each AlgApp node in post-order
    p_val_of = Dict{_QuotEvalNode, FormalTerm}()
    ma_h_of  = Dict{_QuotEvalNode, Int}()
    tot_elims = Tuple{_QuotEvalNode, ParameterTerm}[]
    for nd in all_apps
        T = term_carrier(nd.p_term)
        vp = fresh_p("qi_v")
        p_val_of[nd] = vp
        push!(ctx_mems, membership_formula(vp, T.symbol))
        next_h += 1 # vp ∈ T
        ma_h_of[nd] = next_h; next_h += 1 # M_A(child_p_vals, vp)
        push!(tot_elims, (nd, vp))
    end

    ctx = FormationContext(ctx_mems...)
    g_nodes = has_guards ? _unpack_left_and!(b, _hyp!(b, ant_h), guard_count[]) : Int[]

    # Compute `π(p_val) = q_val` for every node in post-order
    eq_of = Dict{_QuotEvalNode, Int}()
    function _get_p_val(nd::_QuotEvalNode)
        nd.p_term isa AlgVar && return env_p[(nd.p_term::AlgVar).name]
        return p_val_of[nd]
    end
    function _prove_match!(nd::_QuotEvalNode)
        if nd.p_term isa AlgVar
            eq_of[nd] = _hyp!(b, var_peq_h[(nd.p_term::AlgVar).name])
            return
        end
        for ch in nd.children; _prove_match!(ch); end
        app = nd.p_term::AlgApp
        op = app.op
        ok = operation_key(op)
        a_vals = FormalTerm[_get_p_val(ch) for ch in nd.children]
        a_eqs  = Int[eq_of[ch] for ch in nd.children]
        vp = p_val_of[nd]
        if haskey(proj_pres_idx, ok)
            sig = operation_signature(op)
            T = output_sort(sig)
            pi_as = FormalTerm[apply_term(qalg.projections[sig.input_sorts[i].decl.semantic_key].proj_op.op_sym,
                a_vals[i]; context=ctx) for i in 1:length(a_vals)]
            pi_v = apply_term(qalg.projections[T.decl.semantic_key].proj_op.op_sym, vp; context=ctx)
            pn = _hyp!(b, proj_pres_idx[ok])
            for a in a_vals; pn = _fa_e!(b, pn, a); end
            h_mq_piv = _imp_e!(b, _fa_e!(b, pn, vp), _hyp!(b, ma_h_of[nd]))
        else
            h_mq_piv, pi_as, pi_v = _build_mq_from_ma(op, a_vals, vp, _hyp!(b, ma_h_of[nd]), ctx)
        end
        h_mq_g = g_nodes[nd.m_slot]
        if isempty(nd.children)
            eq_of[nd] = _imp_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, q_resp_idx[ok]), pi_v), nd.q_val),
                _and_i!(b, h_mq_piv, h_mq_g))
        else
            rn = _hyp!(b, q_resp_idx[ok])
            for pa in pi_as; rn = _fa_e!(b, rn, pa); end
            for ch in nd.children; rn = _fa_e!(b, rn, ch.q_val); end
            rn = _fa_e!(b, _fa_e!(b, rn, pi_v), nd.q_val)
            eq_of[nd] = _imp_e!(b, rn, _and_i!(b, _pack_left_and!(b, a_eqs), _and_i!(b, h_mq_piv, h_mq_g)))
        end
    end
    _prove_match!(lhs_node)
    _prove_match!(rhs_node)

    # Apply parent_law to vars_p, all_apps' p_vals, and their M_A guards -> v_lhs = v_rhs
    ln = _hyp!(b, law_idx)
    for vp in vars_p; ln = _fa_e!(b, ln, env_p[vp.name]); end
    for nd in all_apps; ln = _fa_e!(b, ln, p_val_of[nd]); end
    h_p_eq = if isempty(all_apps)
        ln
    else
        ma_hs = Int[_hyp!(b, ma_h_of[nd]) for nd in all_apps]
        _imp_e!(b, ln, _pack_left_and!(b, ma_hs))
    end

    # Chain: lhs.q_val = π(v_lhs) = π(v_rhs) = rhs.q_val
    out_k = out_p_car.decl.semantic_key
    pi_out = proj_out.proj_op.op_sym
    v_lhs = _get_p_val(lhs_node); v_rhs = _get_p_val(rhs_node)
    h_pi_eq = _map_resp!(b, _hyp!(b, pi_resp_idx[out_k]), v_lhs, v_rhs, h_p_eq)
    pi_lhs = apply_term(pi_out, v_lhs; context=ctx)
    pi_rhs = apply_term(pi_out, v_rhs; context=ctx)
    node = _eq_chain!(b, _hyp!(b, q_trans_idx[out_k]), _hyp!(b, q_sym_idx[out_k]), [
        (lhs_node.q_val, pi_lhs, :sym, eq_of[lhs_node]),
        (pi_lhs, pi_rhs, h_pi_eq),
        (pi_rhs, rhs_node.q_val, eq_of[rhs_node]),
    ])

    # Close totality ExistsElims in reverse order
    for i in length(tot_elims):-1:1
        nd, vp = tot_elims[i]
        ok = operation_key((nd.p_term::AlgApp).op)
        tot_n = _hyp!(b, p_tot_idx[ok])
        for ch in nd.children; tot_n = _fa_e!(b, tot_n, _get_p_val(ch)); end
        node = _ex_e!(b, tot_n, vp, node)
    end

    # Close surjectivity ExistsElims in reverse order
    for i in length(surj_elims):-1:1
        s_idx, xi, vname = surj_elims[i]
        node = _ex_e!(b, _fa_e!(b, _hyp!(b, s_idx), env_q[vname]), xi, node)
    end

    # Close ImpliesIntro (if guards) and ForAllIntros in reverse order
    if has_guards
        node = _imp_i!(b, imp_ant, node)
    end
    for i in length(fa_stack):-1:1
        node = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], node)
    end

    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, Tuple(prems), _finish(b, node)))
end

"""
    construct_quotient_algebra(theory::TheorySnapshot, spec::GenerativeTheorySpec,
        equiv_data::AbstractDict{String, <:NamedTuple},
        cong_evs::AbstractDict{String, <:AlgebraicEvidence};
        key_prefix, name) -> (TheorySnapshot, QualifiedQuotientAlgebra)

End-to-end universal quotient algebra construction for ANY multi-sorted
`GenerativeTheorySpec`:
1. Constructs foundation-certified quotient carriers `Q_s = S_s / ~_s` and
   canonical projections `q_s : S_s → Q_s` for every sort `s`.
2. Verifies congruence obligations and constructs universal quotient operations
   `M_{ω̄}` for every operation `ω` in `spec`.
3. Automatically inherits all PURE equational laws in `spec.laws` as `KernelChecked`
   theorems (explicitly skipping/separating conditional/quasi-identities).
4. Forms a complete new `GenerativeTheorySpec` ready for further theorem proving
   and recursive constructions (`Sub(Q)`, `Q/~'`, `Q×B`).
"""
function construct_quotient_algebra(
        theory::TheorySnapshot,
        spec::GenerativeTheorySpec,
        equiv_data::AbstractDict{String, <:NamedTuple},
        cong_evs::AbstractDict{String, <:AlgebraicEvidence};
        key_prefix::String = "st3.qalg",
        name::String = "QuotientAlgebra")
    t = theory
    projections = Dict{String, QuotientProjection}()
    ss_results = Dict{String, NamedTuple}()
    q_carriers = AlgebraicCarrier[]
    rel_schemas = Dict{String, FormalFormula}()

    # 1. Construct quotient carrier Q_s = S_s / ~_s for each sort
    for car in spec.carriers
        ck = car.decl.semantic_key
        ed = equiv_data[ck]
        rel_schemas[ck] = ed.rel_schema
        t, Q_car, q_proj, ss_res = construct_quotient_carrier(
            t, car, ed.rel_schema, ed.refl_ev, ed.sym_ev, ed.trans_ev, ed.eq_compat_ev;
            key="$(key_prefix).Q.$(ck)", name="Q_$(car.decl.display_name)",
            proj_key="$(key_prefix).q.$(ck)", proj_name="q_$(car.decl.display_name)")
        projections[ck] = q_proj
        ss_results[ck] = ss_res
        push!(q_carriers, Q_car)
    end

    # 2. Construct universal quotient operation for each op in spec
    op_map = Dict{String, RelationalOperation}()
    q_ops = UniversalOperation[]
    for op in spec.operations
        ok = operation_key(op)
        rel_op = if op isa RelationalOperation
            op
        else
            t, ro = operation_to_relational(t, op; key="$(key_prefix).rel.$(ok)", name="Rel($(ok))")
            ro
        end
        cev = cong_evs[ok]
        _verify_evidence(t, cev, congruence_obligation_formula(rel_op, rel_schemas),
            "construct_quotient_algebra congruence for $ok")
        t, q_op = construct_quotient_relational_operation(
            t, rel_op, projections, cev;
            key_prefix="$(key_prefix).op.$(ok)", name="Q($(ok))")
        op_map[ok] = q_op
        push!(q_ops, q_op)
    end

    # Build preliminary QualifiedQuotientAlgebra for identity inheritance
    tmp_spec = generative_theory_spec(t, q_carriers, q_ops, EquationalLaw[])
    tmp_qalg = QualifiedQuotientAlgebra(spec, tmp_spec, projections, op_map, ss_results,
        EquationalLaw[], EquationalLaw[])

    # Pre-prove universal projection preservation lemma once per operation (lemma decomposition)
    proj_pres_thms = Dict{String, Theorem}()
    for op in spec.operations
        ok = operation_key(op)
        rel_op = op isa RelationalOperation ? op : nothing
        if rel_op !== nothing
            t, pthm = prove_quotient_projection_preservation(t, tmp_qalg, rel_op;
                key="$(key_prefix).proj_pres.$(ok)", name="$(name) ProjPres $(ok)")
            proj_pres_thms[ok] = pthm
        end
    end

    # 3. Inherit pure equational laws; separate conditional/quasi-identities
    inherited = EquationalLaw[]
    skipped = EquationalLaw[]
    for law in spec.laws
        if isempty(law.conditions)
            t, inh_thm = inherit_quotient_equational_identity(
                t, tmp_qalg, law;
                key="$(key_prefix).law.$(law.name)",
                name="$(name) $(law.name)",
                proj_pres_thms=proj_pres_thms)
            t_q = lift_term_to_quotient(tmp_qalg, law.lhs)
            u_q = lift_term_to_quotient(tmp_qalg, law.rhs)
            push!(inherited, register_equational_law(t, law.name, inh_thm, t_q, u_q))
        else
            push!(skipped, law)
        end
    end

    final_spec = generative_theory_spec(t, q_carriers, q_ops, inherited)
    final_qalg = QualifiedQuotientAlgebra(spec, final_spec, projections, op_map, ss_results,
        inherited, skipped)
    return (t, final_qalg)
end
