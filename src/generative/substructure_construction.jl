# JMC-GEN2-C: Generic Substructure Construction & Induced Relational Operations.
#
# Given ANY user-defined multi-sorted `GenerativeTheorySpec`, candidate sub-carriers
# `(H_s, ι_s : H_s → S_s)` with verified injectivity, and closure evidences for each
# operation `ω : S_1 × ... × S_n → T`, this module automatically generates:
# 1. The formal induced operation relation schema `M_{ω_H}(h_1, ..., h_n, h)`.
# 2. KernelChecked totality theorem: `∀h_1,...,h_n, ∃h, M_{ω_H}(h_1,...,h_n,h)`.
# 3. KernelChecked functionality theorem: `M_{ω_H}(h, y_1) ∧ M_{ω_H}(h, y_2) ⇒ y_1 =_{H_T} y_2`.
# 4. KernelChecked input-compatibility (respectfulness) theorem.
# 5. A qualified `RelationalOperation` and `QualifiedRelationalSubalgebra` whose
#    `sub_spec` is a genuine `GenerativeTheorySpec` ready for equational reasoning.
#
# Note: This produces a Qualified Relational Subalgebra over existing admitted
# sub-carriers; it does NOT claim to construct new SetDeclarations via Bounded
# Separation or new MapDeclarations via Choice.

struct SubcarrierInclusion
    parent_carrier::AlgebraicCarrier
    sub_carrier::AlgebraicCarrier
    inclusion_op::UnaryOperation
    injective_ev::AlgebraicEvidence

    function SubcarrierInclusion(::_AlgebraToken, parent_carrier::AlgebraicCarrier,
            sub_carrier::AlgebraicCarrier, inclusion_op::UnaryOperation,
            injective_ev::AlgebraicEvidence)
        return new(parent_carrier, sub_carrier, inclusion_op, injective_ev)
    end
end

"""
    subcarrier_inclusion(theory::TheorySnapshot, parent_carrier::AlgebraicCarrier,
        sub_carrier::AlgebraicCarrier, inclusion_op::UnaryOperation,
        injective_ev::AlgebraicEvidence) -> SubcarrierInclusion

Qualify a candidate sub-carrier inclusion `ι : H → S` with verified totality,
respectfulness, and setoid injectivity in `theory`.
"""
function subcarrier_inclusion(theory::TheorySnapshot, parent_carrier::AlgebraicCarrier,
        sub_carrier::AlgebraicCarrier, inclusion_op::UnaryOperation,
        injective_ev::AlgebraicEvidence)
    _verify_carrier_in_theory(theory, parent_carrier, "SubcarrierInclusion parent")
    _verify_carrier_in_theory(theory, sub_carrier, "SubcarrierInclusion sub")
    inclusion_op.source_carrier.decl == sub_carrier.decl ||
        throw(ArgumentError("Inclusion source carrier mismatch"))
    inclusion_op.target_carrier.decl == parent_carrier.decl ||
        throw(ArgumentError("Inclusion target carrier mismatch"))
    _verify_total_map_in_theory(theory, inclusion_op.op_map, inclusion_op.op_resp_ref,
        sub_carrier.decl, parent_carrier.decl, "SubcarrierInclusion map")
    _verify_evidence(theory, injective_ev,
        injective_map_formula(sub_carrier.symbol, parent_carrier.symbol, inclusion_op.op_sym),
        "SubcarrierInclusion injectivity")
    return SubcarrierInclusion(_AlgebraToken(), parent_carrier, sub_carrier, inclusion_op, injective_ev)
end

"""
    induced_operation_schema(op::UniversalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion}) -> (OperationSignature, FormalFormula)

Build the induced operation signature `ω_H : H_{S_1} × ... × H_{S_n} → H_T` and
its frozen SetSemantics relation schema `M_{ω_H}(h_1, ..., h_n, h)`.
"""
function induced_operation_schema(op::UniversalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion})
    sig = operation_signature(op)
    T_car = output_sort(sig)
    inc_T = inclusions[T_car.decl.semantic_key]
    H_T = inc_T.sub_carrier
    iota_T = inc_T.inclusion_op.op_sym

    H_ins = Tuple(inclusions[c.decl.semantic_key].sub_carrier for c in sig.input_sorts)
    sub_sig = OperationSignature(H_ins, H_T; totality=:total)

    schema = if op isa NullaryOperation
        T_sing = op.singleton.carrier.symbol
        build_relation_schema(sub_sig, h ->
            exists_in(T_sing, tw ->
                element_equality_formula(T_car.symbol, apply_term(iota_T, h), apply_term(op.op_sym, tw))
            )
        )
    elseif op isa UnaryOperation
        inc_A = inclusions[op.source_carrier.decl.semantic_key]
        iota_A = inc_A.inclusion_op.op_sym
        build_relation_schema(sub_sig, (h1, h) ->
            element_equality_formula(T_car.symbol,
                apply_term(iota_T, h),
                apply_term(op.op_sym, apply_term(iota_A, h1)))
        )
    elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
        A_car = sig.input_sorts[1]; B_car = sig.input_sorts[2]
        iota_A = inclusions[A_car.decl.semantic_key].inclusion_op.op_sym
        iota_B = inclusions[B_car.decl.semantic_key].inclusion_op.op_sym
        P_sym = op.presentation.product_carrier.symbol
        p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym
        build_relation_schema(sub_sig, (h1, h2, h) ->
            exists_in(P_sym, p ->
                and_formula(
                    and_formula(
                        element_equality_formula(A_car.symbol, apply_term(p1, p), apply_term(iota_A, h1)),
                        element_equality_formula(B_car.symbol, apply_term(p2, p), apply_term(iota_B, h2))
                    ),
                    element_equality_formula(T_car.symbol, apply_term(iota_T, h), apply_term(op.op_sym, p))
                )
            )
        )
    elseif op isa RelationalOperation
        iotas = [inclusions[c.decl.semantic_key].inclusion_op.op_sym for c in sig.input_sorts]
        build_relation_schema(sub_sig, (args...) -> begin
            hs = args[1:end-1]; h_out = args[end]
            mapped_in = FormalTerm[apply_term(iotas[i], hs[i]) for i in 1:length(hs)]
            exists_in(T_car.symbol, v ->
                and_formula(
                    instantiate_relation_schema(op.rel_schema, mapped_in, v),
                    element_equality_formula(T_car.symbol, v, apply_term(iota_T, h_out))
                )
            )
        end)
    else
        error("Unsupported operation in induced_operation_schema: $(typeof(op))")
    end
    return sub_sig, schema
end

"""
    direct_restricted_operation_schema(op::RelationalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion}) -> (OperationSignature, FormalFormula)

Unsaturated direct restriction `M_A(ι_1(h_1), ..., ι_n(h_n), ι_T(h))`.
Only valid for totality when `op.rel_schema` is proven output-saturated;
provided for explicit contrast with the saturated induced contract.
"""
function direct_restricted_operation_schema(op::RelationalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion})
    sig = operation_signature(op)
    T_car = output_sort(sig)
    inc_T = inclusions[T_car.decl.semantic_key]
    H_T = inc_T.sub_carrier
    iota_T = inc_T.inclusion_op.op_sym
    H_ins = Tuple(inclusions[c.decl.semantic_key].sub_carrier for c in sig.input_sorts)
    sub_sig = OperationSignature(H_ins, H_T; totality=:total)
    iotas = [inclusions[c.decl.semantic_key].inclusion_op.op_sym for c in sig.input_sorts]
    schema = build_relation_schema(sub_sig, (args...) -> begin
        hs = args[1:end-1]; h_out = args[end]
        mapped_in = FormalTerm[apply_term(iotas[i], hs[i]) for i in 1:length(hs)]
        instantiate_relation_schema(op.rel_schema, mapped_in, apply_term(iota_T, h_out))
    end)
    return sub_sig, schema
end

# ---------------------------------------------------------------------------
# Automatic KernelChecked Proof Generators for Induced Operations
# ---------------------------------------------------------------------------

"""
    prove_induced_operation_totality(theory, op, inclusions, closure_ev; key, name)
        -> (TheorySnapshot, Theorem)

Prove `∀h_1∈H_1, ..., ∀h_n∈H_n, ∃h∈H_T, M_{ω_H}(h_1, ..., h_n, h)` from the
verified substructure closure obligation `closure_ev`.
"""
function prove_induced_operation_totality(theory::TheorySnapshot, op::UniversalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        closure_ev::AlgebraicEvidence;
        key::String = "gen2.ind_tot.$(operation_key(op))",
        name::String = "Induced totality for $(operation_key(op))")
    sub_sig, rel_schema = induced_operation_schema(op, inclusions)
    target = relational_totality_formula(sub_sig, rel_schema)
    sig = operation_signature(op)
    T_car = output_sort(sig)
    inc_T = inclusions[T_car.decl.semantic_key]
    H_T = inc_T.sub_carrier
    iota_T = inc_T.inclusion_op.op_sym

    if op isa UnaryOperation
        # Closure formula IS already `∀h1∈H_A, ∃h∈H_T, ι_T(h) =_T op(ι_A(h1))`!
        _verify_evidence(theory, closure_ev, target, "prove_induced_operation_totality unary closure")
        prems = (_premise_for(closure_ev),)
        b = _CertBuilder()
        cert = _finish(b, _hyp!(b, 1))
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, cert))
    elseif op isa NullaryOperation
        # closure_ev: ∀tw∈T_sing, ∃h∈H_T, ι_T(h) =_T op(tw)
        # singleton.nonempty: ∃tw∈T_sing, tw = tw
        # target: ∃h∈H_T, ∃tw∈T_sing, ι_T(h) =_T op(tw)
        prems = (_premise_for(op.singleton.nonempty), _premise_for(closure_ev))
        b = _CertBuilder()
        tw = ParameterTerm("it_tw", ObjectKind)
        h  = ParameterTerm("it_h", ObjectKind)
        # hyps: 1=ne, 2=closure, 3=tw∈T_sing, 4=(tw=tw), 5=h∈H_T, 6=(ι_T(h)=op(tw))
        ex_h = _forall_elim!(b, _hyp!(b, 2), tw)
        ctx = FormationContext(membership_formula(tw, op.singleton.carrier.symbol), membership_formula(h, H_T.symbol))
        inner_ex_f = exists_in(op.singleton.carrier.symbol, tw2 ->
            element_equality_formula(T_car.symbol, apply_term(iota_T, h; context=ctx), apply_term(op.op_sym, tw2; context=ctx); formation_context=ctx); context=ctx)
        n_inner = _exists_intro!(b, inner_ex_f, tw, _hyp!(b, 6))
        n_outer = _exists_intro!(b, target, h, n_inner)
        root = _exists_elim!(b, _hyp!(b, 1), tw, _exists_elim!(b, ex_h, h, n_outer))
        cert = _finish(b, root)
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, cert))
    elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
        # closure_ev: ∀h1∈H_A, ∀h2∈H_B, ∀p∈P, (p1(p)=ι_A(h1) ∧ p2(p)=ι_B(h2)) ⇒ ∃h∈H_T, ι_T(h)=op(p)
        # pair_exists: ∀a∈A, ∀b∈B, ∃p∈P, p1(p)=a ∧ p2(p)=b
        # target: ∀h1∈H_A, ∀h2∈H_B, ∃h∈H_T, ∃p∈P, (p1(p)=ι_A(h1) ∧ p2(p)=ι_B(h2)) ∧ ι_T(h)=op(p)
        A_car = sig.input_sorts[1]; B_car = sig.input_sorts[2]
        inc_A = inclusions[A_car.decl.semantic_key]; inc_B = inclusions[B_car.decl.semantic_key]
        H_A = inc_A.sub_carrier; H_B = inc_B.sub_carrier
        iota_A = inc_A.inclusion_op.op_sym; iota_B = inc_B.inclusion_op.op_sym
        P_sym = op.presentation.product_carrier.symbol

        prems = (TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)), _premise_for(closure_ev))
        b = _CertBuilder()
        h1 = ParameterTerm("it_h1", ObjectKind)
        h2 = ParameterTerm("it_h2", ObjectKind)
        pw = ParameterTerm("it_p", ObjectKind)
        ho = ParameterTerm("it_ho", ObjectKind)
        # hyps: 1=pair_ex, 2=closure, 3=h1∈H_A, 4=h2∈H_B, 5=pw∈P, 6=(p1(pw)=ιA(h1) ∧ p2(pw)=ιB(h2)), 7=ho∈H_T, 8=(ιT(ho)=op(pw))
        ctx12 = FormationContext(membership_formula(h1, H_A.symbol), membership_formula(h2, H_B.symbol))
        ia_h1 = apply_term(iota_A, h1; context=ctx12)
        ib_h2 = apply_term(iota_B, h2; context=ctx12)
        ex_p = _forall_elim!(b, _forall_elim!(b, _hyp!(b, 1), ia_h1), ib_h2)
        ex_ho = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 2), h1), h2), pw), _hyp!(b, 6))

        fa_h1 = target
        fa_h2 = substitute_bound(fa_h1.body, h1)
        ex_ho_f = substitute_bound(fa_h2.body, h2)
        ex_p_f  = substitute_bound(ex_ho_f.body, ho)

        conj = _and_intro!(b, _hyp!(b, 6), _hyp!(b, 8))
        n_p  = _exists_intro!(b, ex_p_f, pw, conj)
        n_ho = _exists_intro!(b, ex_ho_f, ho, n_p)
        body = _exists_elim!(b, ex_p, pw, _exists_elim!(b, ex_ho, ho, n_ho))
        root = _forall_intro!(b, fa_h1, h1, _forall_intro!(b, fa_h2, h2, body))
        cert = _finish(b, root)
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, cert))
    elseif op isa RelationalOperation
        # op.totality: ∀x1..xn, ∃v∈T, M_A(x1..xn, v)
        # closure_ev: ∀h1..hn, ∀v∈T, M_A(ι1(h1)..ιn(hn), v) ⇒ ∃h∈H_T, v =_T ι_T(h)
        # target: ∀h1..hn, ∃h∈H_T, ∃v∈T, M_A(ι1(h1)..ιn(hn), v) ∧ v =_T ι_T(h)
        n = arity(sig)
        iotas = [inclusions[c.decl.semantic_key].inclusion_op.op_sym for c in sig.input_sorts]
        prems = (_premise_for(op.totality), _premise_for(closure_ev))
        b = _CertBuilder()
        next_h = 3
        hs = ParameterTerm[]; fa_fs = FormalFormula[]; ctx_mems = FormalFormula[]
        cur_f = target
        for i in 1:n
            push!(fa_fs, cur_f)
            hi = ParameterTerm("irt_h$(i)", ObjectKind)
            push!(hs, hi)
            push!(ctx_mems, membership_formula(hi, sub_sig.input_sorts[i].symbol))
            next_h += 1
            cur_f = substitute_bound(cur_f.body, hi)
        end
        ex_ho_f = cur_f
        ctx = FormationContext(ctx_mems...)
        mapped_hs = FormalTerm[apply_term(iotas[i], hs[i]; context=ctx) for i in 1:n]

        v = ParameterTerm("irt_v", ObjectKind)
        mv_h = next_h + 1; next_h += 2
        ho = ParameterTerm("irt_ho", ObjectKind)
        eq_h = next_h + 1; next_h += 2

        ex_v = _hyp!(b, 1)
        for mh in mapped_hs; ex_v = _forall_elim!(b, ex_v, mh); end

        cl_n = _hyp!(b, 2)
        for hi in hs; cl_n = _forall_elim!(b, cl_n, hi); end
        ex_ho = _imp_elim!(b, _forall_elim!(b, cl_n, v), _hyp!(b, mv_h))

        ex_v_f = substitute_bound(ex_ho_f.body, ho)
        conj = _and_intro!(b, _hyp!(b, mv_h), _hyp!(b, eq_h))
        n_v = _exists_intro!(b, ex_v_f, v, conj)
        n_ho = _exists_intro!(b, ex_ho_f, ho, n_v)
        body = _exists_elim!(b, ex_v, v, _exists_elim!(b, ex_ho, ho, n_ho))
        for i in n:-1:1
            body = _forall_intro!(b, fa_fs[i], hs[i], body)
        end
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, body)))
    end
    error("Unsupported operation in prove_induced_operation_totality: $(typeof(op))")
end

"""
    prove_induced_operation_respectfulness(theory, op, inclusions; key, name)
        -> (TheorySnapshot, Theorem)

Prove input compatibility (respectfulness) modulo setoid equality for the induced
relational operation `M_{ω_H}` using parent operation respectfulness/uniqueness,
inclusion respectfulness, and target inclusion injectivity.
"""
function prove_induced_operation_respectfulness(theory::TheorySnapshot, op::UniversalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion};
        key::String = "gen2.ind_resp.$(operation_key(op))",
        name::String = "Induced respectfulness for $(operation_key(op))")
    sub_sig, rel_schema = induced_operation_schema(op, inclusions)
    target = relational_respectfulness_formula(sub_sig, rel_schema)
    sig = operation_signature(op)
    T_car = output_sort(sig)
    inc_T = inclusions[T_car.decl.semantic_key]
    H_T = inc_T.sub_carrier
    iota_T = inc_T.inclusion_op.op_sym

    if op isa NullaryOperation
        # target: ∀y1,y2∈H_T, (∃t1, ιT(y1)=op(t1) ∧ ∃t2, ιT(y2)=op(t2)) ⇒ y1 =_H y2
        prems = (
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            AdmissionAssumptionPremise(op.op_resp_ref),
            _premise_for(op.singleton.unique),
            _premise_for(inc_T.injective_ev)
        )
        b = _CertBuilder()
        y1 = ParameterTerm("ir_y1", ObjectKind); y2 = ParameterTerm("ir_y2", ObjectKind)
        t1 = ParameterTerm("ir_t1", ObjectKind); t2 = ParameterTerm("ir_t2", ObjectKind)
        # hyps: 1=T.sym, 2=T.trans, 3=op.resp, 4=sing.uniq, 5=ιT.inj,
        #       6=y1∈H_T, 7=y2∈H_T, 8=ant, 9=t1∈T_sing, 10=(ιT(y1)=op(t1)), 11=t2∈T_sing, 12=(ιT(y2)=op(t2))
        fa1 = target; fa2 = substitute_bound(fa1.body, y1); imp_f = substitute_bound(fa2.body, y2)
        ctx = FormationContext(membership_formula(y1, H_T.symbol), membership_formula(y2, H_T.symbol),
            membership_formula(t1, op.singleton.carrier.symbol), membership_formula(t2, op.singleton.carrier.symbol))
        t1_eq_t2 = _forall_elim!(b, _forall_elim!(b, _hyp!(b, 4), t1), t2)
        op_eq = _map_resp!(b, _hyp!(b, 3), t1, t2, t1_eq_t2)
        it_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (apply_term(iota_T, y1; context=ctx), apply_term(op.op_sym, t1; context=ctx), _hyp!(b, 10)),
            (apply_term(op.op_sym, t1; context=ctx), apply_term(op.op_sym, t2; context=ctx), op_eq),
            (apply_term(op.op_sym, t2; context=ctx), apply_term(iota_T, y2; context=ctx), :sym, _hyp!(b, 12))
        ])
        y1_eq_y2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 5), y1), y2), it_eq)
        body = _exists_elim!(b, _and_l!(b, _hyp!(b, 8)), t1,
            _exists_elim!(b, _and_r!(b, _hyp!(b, 8)), t2, y1_eq_y2))
        root = _forall_intro!(b, fa1, y1, _forall_intro!(b, fa2, y2, _imp_intro!(b, imp_f.antecedent, body)))
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    elseif op isa UnaryOperation
        A_car = op.source_carrier
        inc_A = inclusions[A_car.decl.semantic_key]
        H_A = inc_A.sub_carrier; iota_A = inc_A.inclusion_op.op_sym
        prems = (
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            AdmissionAssumptionPremise(inc_A.inclusion_op.op_resp_ref),
            AdmissionAssumptionPremise(op.op_resp_ref),
            _premise_for(inc_T.injective_ev)
        )
        b = _CertBuilder()
        x = ParameterTerm("ir_x", ObjectKind); xp = ParameterTerm("ir_xp", ObjectKind)
        y = ParameterTerm("ir_y", ObjectKind); yp = ParameterTerm("ir_yp", ObjectKind)
        # hyps: 1=T.sym, 2=T.trans, 3=ιA.resp, 4=op.resp, 5=ιT.inj, 6=x, 7=xp, 8=y, 9=yp, 10=ant
        fa1 = target; fa2 = substitute_bound(fa1.body, x); fa3 = substitute_bound(fa2.body, xp)
        fa4 = substitute_bound(fa3.body, y); imp_f = substitute_bound(fa4.body, yp)
        ctx = FormationContext(membership_formula(x, H_A.symbol), membership_formula(xp, H_A.symbol),
            membership_formula(y, H_T.symbol), membership_formula(yp, H_T.symbol))
        eq_x = _and_l!(b, _hyp!(b, 10))
        rels = _and_r!(b, _hyp!(b, 10))
        rel_y = _and_l!(b, rels); rel_yp = _and_r!(b, rels)
        ia_eq = _map_resp!(b, _hyp!(b, 3), x, xp, eq_x)
        ia_x = apply_term(iota_A, x; context=ctx); ia_xp = apply_term(iota_A, xp; context=ctx)
        op_eq = _map_resp!(b, _hyp!(b, 4), ia_x, ia_xp, ia_eq)
        it_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (apply_term(iota_T, y; context=ctx), apply_term(op.op_sym, ia_x; context=ctx), rel_y),
            (apply_term(op.op_sym, ia_x; context=ctx), apply_term(op.op_sym, ia_xp; context=ctx), op_eq),
            (apply_term(op.op_sym, ia_xp; context=ctx), apply_term(iota_T, yp; context=ctx), :sym, rel_yp)
        ])
        y_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 5), y), yp), it_eq)
        root = _forall_intro!(b, fa1, x, _forall_intro!(b, fa2, xp,
            _forall_intro!(b, fa3, y, _forall_intro!(b, fa4, yp, _imp_intro!(b, imp_f.antecedent, y_eq)))))
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
        A_car = sig.input_sorts[1]; B_car = sig.input_sorts[2]
        inc_A = inclusions[A_car.decl.semantic_key]; inc_B = inclusions[B_car.decl.semantic_key]
        H_A = inc_A.sub_carrier; H_B = inc_B.sub_carrier
        iota_A = inc_A.inclusion_op.op_sym; iota_B = inc_B.inclusion_op.op_sym
        P_sym = op.presentation.product_carrier.symbol
        p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym

        prems = (
            AdmissionAssumptionPremise(A_car.sym_ref),
            AdmissionAssumptionPremise(A_car.trans_ref),
            AdmissionAssumptionPremise(B_car.sym_ref),
            AdmissionAssumptionPremise(B_car.trans_ref),
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            AdmissionAssumptionPremise(inc_A.inclusion_op.op_resp_ref),
            AdmissionAssumptionPremise(inc_B.inclusion_op.op_resp_ref),
            TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)),
            AdmissionAssumptionPremise(op.op_resp_ref),
            _premise_for(inc_T.injective_ev)
        )
        b = _CertBuilder()
        x1 = ParameterTerm("ir_x1", ObjectKind); x2 = ParameterTerm("ir_x2", ObjectKind)
        x1p = ParameterTerm("ir_x1p", ObjectKind); x2p = ParameterTerm("ir_x2p", ObjectKind)
        y = ParameterTerm("ir_y", ObjectKind); yp = ParameterTerm("ir_yp", ObjectKind)
        pw = ParameterTerm("ir_p", ObjectKind); qw = ParameterTerm("ir_q", ObjectKind)
        # hyps: 1..11 = prems, 12=x1, 13=x2, 14=x1p, 15=x2p, 16=y, 17=yp, 18=ant,
        #       19=pw∈P, 20=((p1(pw)=ιA(x1) ∧ p2(pw)=ιB(x2)) ∧ ιT(y)=op(pw)),
        #       21=qw∈P, 22=((p1(qw)=ιA(x1p) ∧ p2(qw)=ιB(x2p)) ∧ ιT(yp)=op(qw))
        fa1 = target; fa2 = substitute_bound(fa1.body, x1); fa3 = substitute_bound(fa2.body, x2)
        fa4 = substitute_bound(fa3.body, x1p); fa5 = substitute_bound(fa4.body, x2p)
        fa6 = substitute_bound(fa5.body, y); imp_f = substitute_bound(fa6.body, yp)

        ctx = FormationContext(
            membership_formula(x1, H_A.symbol), membership_formula(x2, H_B.symbol),
            membership_formula(x1p, H_A.symbol), membership_formula(x2p, H_B.symbol),
            membership_formula(y, H_T.symbol), membership_formula(yp, H_T.symbol),
            membership_formula(pw, P_sym), membership_formula(qw, P_sym))
        eqs = _and_l!(b, _hyp!(b, 18))
        rels = _and_r!(b, _hyp!(b, 18))
        eq_x1 = _and_l!(b, eqs); eq_x2 = _and_r!(b, eqs)
        ia_eq = _map_resp!(b, _hyp!(b, 7), x1, x1p, eq_x1)
        ib_eq = _map_resp!(b, _hyp!(b, 8), x2, x2p, eq_x2)

        hp_projs = _and_l!(b, _hyp!(b, 20)); hp_val = _and_r!(b, _hyp!(b, 20))
        hq_projs = _and_l!(b, _hyp!(b, 22)); hq_val = _and_r!(b, _hyp!(b, 22))
        p1_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (apply_term(p1_s, pw; context=ctx), apply_term(iota_A, x1; context=ctx), _and_l!(b, hp_projs)),
            (apply_term(iota_A, x1; context=ctx), apply_term(iota_A, x1p; context=ctx), ia_eq),
            (apply_term(iota_A, x1p; context=ctx), apply_term(p1_s, qw; context=ctx), :sym, _and_l!(b, hq_projs))
        ])
        p2_eq = _eq_chain!(b, _hyp!(b, 4), _hyp!(b, 3), [
            (apply_term(p2_s, pw; context=ctx), apply_term(iota_B, x2; context=ctx), _and_r!(b, hp_projs)),
            (apply_term(iota_B, x2; context=ctx), apply_term(iota_B, x2p; context=ctx), ib_eq),
            (apply_term(iota_B, x2p; context=ctx), apply_term(p2_s, qw; context=ctx), :sym, _and_r!(b, hq_projs))
        ])
        op_eq = _op_congruence!(b, _hyp!(b, 9), _hyp!(b, 10), pw, qw, p1_eq, p2_eq)
        it_eq = _eq_chain!(b, _hyp!(b, 6), _hyp!(b, 5), [
            (apply_term(iota_T, y; context=ctx), apply_term(op.op_sym, pw; context=ctx), hp_val),
            (apply_term(op.op_sym, pw; context=ctx), apply_term(op.op_sym, qw; context=ctx), op_eq),
            (apply_term(op.op_sym, qw; context=ctx), apply_term(iota_T, yp; context=ctx), :sym, hq_val)
        ])
        y_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 11), y), yp), it_eq)
        body = _exists_elim!(b, _and_l!(b, rels), pw, _exists_elim!(b, _and_r!(b, rels), qw, y_eq))
        root = _forall_intro!(b, fa1, x1, _forall_intro!(b, fa2, x2,
            _forall_intro!(b, fa3, x1p, _forall_intro!(b, fa4, x2p,
                _forall_intro!(b, fa5, y, _forall_intro!(b, fa6, yp, _imp_intro!(b, imp_f.antecedent, body)))))))
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    elseif op isa RelationalOperation
        n = arity(sig)
        iotas = [inclusions[c.decl.semantic_key].inclusion_op.op_sym for c in sig.input_sorts]
        prems = Any[
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            _premise_for(n == 0 ? op.functionality : op.respectfulness),
            _premise_for(inc_T.injective_ev)
        ]
        iota_resp_idx = Int[]
        for c in sig.input_sorts
            push!(prems, AdmissionAssumptionPremise(inclusions[c.decl.semantic_key].inclusion_op.op_resp_ref))
            push!(iota_resp_idx, length(prems))
        end
        b = _CertBuilder()
        next_h = length(prems) + 1
        ctx_mems = FormalFormula[]
        xs = ParameterTerm[]; xps = ParameterTerm[]; fa_fs = FormalFormula[]
        cur_f = target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("irr_x$(i)", ObjectKind)
            push!(xs, xi); push!(ctx_mems, membership_formula(xi, sub_sig.input_sorts[i].symbol))
            next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        for i in 1:n
            push!(fa_fs, cur_f)
            xpi = ParameterTerm("irr_xp$(i)", ObjectKind)
            push!(xps, xpi); push!(ctx_mems, membership_formula(xpi, sub_sig.input_sorts[i].symbol))
            next_h += 1
            cur_f = substitute_bound(cur_f.body, xpi)
        end
        fa_y = cur_f; y = ParameterTerm("irr_y", ObjectKind)
        push!(ctx_mems, membership_formula(y, H_T.symbol)); next_h += 1
        fa_yp = substitute_bound(fa_y.body, y); yp = ParameterTerm("irr_yp", ObjectKind)
        push!(ctx_mems, membership_formula(yp, H_T.symbol)); next_h += 1
        imp_f = substitute_bound(fa_yp.body, yp)
        ant_h = next_h; next_h += 1

        v1 = ParameterTerm("irr_v1", ObjectKind); c1_h = next_h + 1; next_h += 2
        v2 = ParameterTerm("irr_v2", ObjectKind); c2_h = next_h + 1; next_h += 2
        ctx = FormationContext(ctx_mems...)

        rels_n = n == 0 ? _hyp!(b, ant_h) : _and_r!(b, _hyp!(b, ant_h))
        m1_n = _and_l!(b, _hyp!(b, c1_h)); v1_eq_iy = _and_r!(b, _hyp!(b, c1_h))
        m2_n = _and_l!(b, _hyp!(b, c2_h)); v2_eq_iyp = _and_r!(b, _hyp!(b, c2_h))

        v1_eq_v2 = if n == 0
            fn = _forall_elim!(b, _forall_elim!(b, _hyp!(b, 3), v1), v2)
            _imp_elim!(b, fn, _and_intro!(b, m1_n, m2_n))
        else
            eq_nodes = _unpack_left_and!(b, _and_l!(b, _hyp!(b, ant_h)), n)
            mapped_eqs = Int[_map_resp!(b, _hyp!(b, iota_resp_idx[i]), xs[i], xps[i], eq_nodes[i]) for i in 1:n]
            mapped_eq_conj = _pack_left_and!(b, mapped_eqs)
            rn = _hyp!(b, 3)
            for i in 1:n; rn = _forall_elim!(b, rn, apply_term(iotas[i], xs[i]; context=ctx)); end
            for i in 1:n; rn = _forall_elim!(b, rn, apply_term(iotas[i], xps[i]; context=ctx)); end
            rn = _forall_elim!(b, _forall_elim!(b, rn, v1), v2)
            _imp_elim!(b, rn, _and_intro!(b, mapped_eq_conj, _and_intro!(b, m1_n, m2_n)))
        end

        iy = apply_term(iota_T, y; context=ctx); iyp = apply_term(iota_T, yp; context=ctx)
        it_eq = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (iy, v1, :sym, v1_eq_iy),
            (v1, v2, v1_eq_v2),
            (v2, iyp, v2_eq_iyp)
        ])
        y_eq_yp = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 4), y), yp), it_eq)
        body = _exists_elim!(b, _and_l!(b, rels_n), v1,
            _exists_elim!(b, _and_r!(b, rels_n), v2, y_eq_yp))
        body = _forall_intro!(b, fa_y, y, _forall_intro!(b, fa_yp, yp, _imp_intro!(b, imp_f.antecedent, body)))
        all_p = vcat(xs, xps)
        for i in length(all_p):-1:1
            body = _forall_intro!(b, fa_fs[i], all_p[i], body)
        end
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, Tuple(prems), _finish(b, body)))
    end
    error("Unsupported operation in prove_induced_operation_respectfulness: $(typeof(op))")
end

"""
    prove_induced_operation_functionality(theory, op, inclusions, resp_thm; key, name)
        -> (TheorySnapshot, Theorem)

Derive functionality modulo equality for `M_{ω_H}` directly from its `KernelChecked`
respectfulness theorem `resp_thm` and carrier reflexivity (using `TheoremPremise`).
"""
function prove_induced_operation_functionality(theory::TheorySnapshot, op::UniversalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        resp_thm::Theorem;
        key::String = "gen2.ind_func.$(operation_key(op))",
        name::String = "Induced functionality for $(operation_key(op))")
    sub_sig, rel_schema = induced_operation_schema(op, inclusions)
    target = relational_functionality_formula(sub_sig, rel_schema)
    n = arity(sub_sig)
    if n == 0
        # For nullary ops, respectfulness IS functionality!
        _verify_evidence(theory, resp_thm, target, "prove_induced_operation_functionality nullary")
        prems = (TheoremPremise(declaration_ref(resp_thm)),)
        b = _CertBuilder()
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, _hyp!(b, 1))))
    end
    prems = Any[TheoremPremise(declaration_ref(resp_thm))]
    refl_idx = Int[]
    for c in sub_sig.input_sorts
        push!(prems, AdmissionAssumptionPremise(c.refl_ref))
        push!(refl_idx, length(prems))
    end
    b = _CertBuilder()
    next_h = length(prems) + 1
    xs = ParameterTerm[]; fa_fs = FormalFormula[]
    cur_f = target
    for i in 1:n
        push!(fa_fs, cur_f)
        xi = ParameterTerm("if_x$(i)", ObjectKind)
        push!(xs, xi)
        next_h += 1
        cur_f = substitute_bound(cur_f.body, xi)
    end
    fa_y1 = cur_f; y1 = ParameterTerm("if_y1", ObjectKind); next_h += 1
    fa_y2 = substitute_bound(fa_y1.body, y1); y2 = ParameterTerm("if_y2", ObjectKind); next_h += 1
    imp_f = substitute_bound(fa_y2.body, y2)
    ant_h = next_h

    eqs = Int[_eq_refl!(b, _hyp!(b, refl_idx[i]), xs[i]) for i in 1:n]
    eq_conj = eqs[1]
    for j in 2:n; eq_conj = _and_intro!(b, eq_conj, eqs[j]); end
    rn = _hyp!(b, 1)
    for xi in xs; rn = _forall_elim!(b, rn, xi); end
    for xi in xs; rn = _forall_elim!(b, rn, xi); end
    rn = _forall_elim!(b, _forall_elim!(b, rn, y1), y2)
    y1_eq_y2 = _imp_elim!(b, rn, _and_intro!(b, eq_conj, _hyp!(b, ant_h)))

    body = _forall_intro!(b, fa_y1, y1, _forall_intro!(b, fa_y2, y2, _imp_intro!(b, imp_f.antecedent, y1_eq_y2)))
    for i in n:-1:1
        body = _forall_intro!(b, fa_fs[i], xs[i], body)
    end
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, Tuple(prems), _finish(b, body)))
end

"""
    construct_induced_relational_operation(theory, op, inclusions, closure_ev; key_prefix)
        -> (TheorySnapshot, RelationalOperation)

End-to-end generic construction of a qualified `RelationalOperation` `ω_H` on
sub-carriers `(H_s, ι_s)` from a parent `UniversalOperation` and its closure evidence.
"""
function construct_induced_relational_operation(theory::TheorySnapshot, op::UniversalOperation,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        closure_ev::AlgebraicEvidence;
        key_prefix::String = "gen2.sub.$(operation_key(op))",
        name::String = "Induced $(operation_key(op))")
    sub_sig, rel_schema = induced_operation_schema(op, inclusions)
    t1, tot_thm = prove_induced_operation_totality(theory, op, inclusions, closure_ev;
        key="$(key_prefix).totality", name="$(name) totality")
    t2, resp_thm = prove_induced_operation_respectfulness(t1, op, inclusions;
        key="$(key_prefix).respectfulness", name="$(name) respectfulness")
    t3, func_thm = prove_induced_operation_functionality(t2, op, inclusions, resp_thm;
        key="$(key_prefix).functionality", name="$(name) functionality")
    rel_op = qualify_relational_operation(t3, "$(key_prefix).op", name, sub_sig, rel_schema,
        tot_thm, func_thm, resp_thm)
    return t3, rel_op
end

# ---------------------------------------------------------------------------
# Qualified Relational Subalgebra
# ---------------------------------------------------------------------------

struct QualifiedRelationalSubalgebra
    parent_spec::GenerativeTheorySpec
    sub_spec::GenerativeTheorySpec
    inclusions::Dict{String, SubcarrierInclusion}
    op_map::Dict{String, RelationalOperation}
    closure_evidences::Dict{String, AlgebraicEvidence}
    status::Symbol
end

"""
    construct_relational_subalgebra(theory::TheorySnapshot, parent_spec::GenerativeTheorySpec,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        closure_evidences::AbstractDict{String, <:AlgebraicEvidence};
        key_prefix::String = "gen2.subalg") -> (TheorySnapshot, QualifiedRelationalSubalgebra)

Generically construct a `QualifiedRelationalSubalgebra` for ANY multi-sorted
`GenerativeTheorySpec` without any structure-specific code.
"""
function construct_relational_subalgebra(theory::TheorySnapshot, parent_spec::GenerativeTheorySpec,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        closure_evidences::AbstractDict{String, <:AlgebraicEvidence};
        key_prefix::String = "gen2.subalg",
        inherit_laws::Bool = false)
    t_cur = theory
    inc_dict = Dict{String, SubcarrierInclusion}(k => v for (k, v) in inclusions)
    cl_dict = Dict{String, AlgebraicEvidence}(k => v for (k, v) in closure_evidences)
    op_dict = Dict{String, RelationalOperation}()
    sub_ops = UniversalOperation[]

    for op in parent_spec.operations
        ok = operation_key(op)
        haskey(cl_dict, ok) ||
            throw(ArgumentError("Missing closure evidence for operation '$(ok)'"))
        t_cur, rel_op = construct_induced_relational_operation(t_cur, op, inc_dict, cl_dict[ok];
            key_prefix="$(key_prefix).$(ok)", name="Induced $(ok)")
        op_dict[ok] = rel_op
        push!(sub_ops, rel_op)
    end

    sub_cars = AlgebraicCarrier[inc_dict[c.decl.semantic_key].sub_carrier for c in parent_spec.carriers]
    base_spec = generative_theory_spec(t_cur, sub_cars, sub_ops, EquationalLaw[])
    if !inherit_laws || isempty(parent_spec.laws)
        status = isempty(parent_spec.laws) && inherit_laws ? :full_equational_theory_inherited : :qualified_relational
        subalg = QualifiedRelationalSubalgebra(parent_spec, base_spec, inc_dict, op_dict, cl_dict, status)
        return t_cur, subalg
    end

    tmp_subalg = QualifiedRelationalSubalgebra(parent_spec, base_spec, inc_dict, op_dict, cl_dict, :qualified_signature_only)
    inherited_laws = EquationalLaw[]
    skipped = 0
    for (idx, law) in enumerate(parent_spec.laws)
        t_cur, thm = inherit_equational_identity(t_cur, tmp_subalg, law;
            key="$(key_prefix).law.$(idx).$(law.name)",
            name="Inherited $(law.name)")
        lifted_lhs = lift_term_to_subalgebra(tmp_subalg, law.lhs)
        lifted_rhs = lift_term_to_subalgebra(tmp_subalg, law.rhs)
        lifted_conds = Pair{AlgTerm, AlgTerm}[
            lift_term_to_subalgebra(tmp_subalg, cl) => lift_term_to_subalgebra(tmp_subalg, cr)
            for (cl, cr) in law.conditions
        ]
        reg_law = register_equational_law(t_cur, law.name, thm, lifted_lhs, lifted_rhs;
            conditions=lifted_conds, bidirectional=law.bidirectional)
        push!(inherited_laws, reg_law)
    end
    full_spec = generative_theory_spec(t_cur, sub_cars, sub_ops, inherited_laws)
    status = skipped == 0 ? :full_equational_theory_inherited : :partial_theory_inherited
    subalg = QualifiedRelationalSubalgebra(parent_spec, full_spec, inc_dict, op_dict, cl_dict, status)
    return t_cur, subalg
end

"""
    prove_composed_injection_injectivity(theory::TheorySnapshot,
        inc_inner::SubcarrierInclusion, inc_outer::SubcarrierInclusion;
        key, name) -> (TheorySnapshot, Theorem)

Given `j : C → B` (`inc_inner`) and `ι : B → A` (`inc_outer`), prove that the
composed mathematical expression `x ↦ ι(j(x))` is injective modulo setoid equality:
`∀c_1, c_2 ∈ C, ι(j(c_1)) =_A ι(j(c_2)) ⇒ c_1 =_C c_2`.
Does NOT fabricate a new `MapDeclaration`.
"""
function prove_composed_injection_injectivity(theory::TheorySnapshot,
        inc_inner::SubcarrierInclusion, inc_outer::SubcarrierInclusion;
        key::String = "gen2b.comp_inj",
        name::String = "Composed injection injectivity")
    inc_inner.parent_carrier.decl == inc_outer.sub_carrier.decl ||
        throw(ArgumentError("Composed injection carrier mismatch: inner parent != outer sub"))
    C_car = inc_inner.sub_carrier
    A_car = inc_outer.parent_carrier
    j_sym = inc_inner.inclusion_op.op_sym
    i_sym = inc_outer.inclusion_op.op_sym
    target = forall_in(C_car.symbol, c1 ->
        forall_in(C_car.symbol, c2 ->
            implies_formula(
                element_equality_formula(A_car.symbol,
                    apply_term(i_sym, apply_term(j_sym, c1)),
                    apply_term(i_sym, apply_term(j_sym, c2))),
                element_equality_formula(C_car.symbol, c1, c2)
            )
        )
    )
    prems = (_premise_for(inc_outer.injective_ev), _premise_for(inc_inner.injective_ev))
    b = _CertBuilder()
    c1 = ParameterTerm("ci_c1", ObjectKind); c2 = ParameterTerm("ci_c2", ObjectKind)
    fa1 = target; fa2 = substitute_bound(fa1.body, c1); imp_f = substitute_bound(fa2.body, c2)
    ctx = FormationContext(membership_formula(c1, C_car.symbol), membership_formula(c2, C_car.symbol))
    jc1 = apply_term(j_sym, c1; context=ctx); jc2 = apply_term(j_sym, c2; context=ctx)
    b_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 1), jc1), jc2), _hyp!(b, 5))
    c_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 2), c1), c2), b_eq)
    root = _forall_intro!(b, fa1, c1, _forall_intro!(b, fa2, c2, _imp_intro!(b, imp_f.antecedent, c_eq)))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
end
