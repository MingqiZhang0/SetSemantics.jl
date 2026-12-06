# JMC-GEN2B-F & GEN2B-G:
# 1. Unified Equalizer Construction (subsuming Fixed-Point as g = id and Kernel as g = 0).
# 2. Generic Quotient Algebra Construction over admitted quotient carriers & projections.
#
# Both mechanisms are completely structure-name-agnostic and operate over any
# user-defined multi-sorted `GenerativeTheorySpec`.

# ===========================================================================
# Part 1: Unified Equalizer Construction (GEN2B-F)
# ===========================================================================

"""
    equalizer_predicate(B_car::AlgebraicCarrier, f_op::UnaryOperation, g_op::UnaryOperation,
        x::FormalTerm; context=nothing) -> FormalFormula

Formula: `f(x) =_B g(x)`.
"""
function equalizer_predicate(B_car::AlgebraicCarrier, f_op::UnaryOperation, g_op::UnaryOperation,
        x::FormalTerm; context::Union{Nothing, FormationContext} = nothing)
    fx = context === nothing ? apply_term(f_op.op_sym, x) : apply_term(f_op.op_sym, x; context=context)
    gx = context === nothing ? apply_term(g_op.op_sym, x) : apply_term(g_op.op_sym, x; context=context)
    return context === nothing ?
        element_equality_formula(B_car.symbol, fx, gx) :
        element_equality_formula(B_car.symbol, fx, gx; formation_context=context)
end

"""
    equalizer_image_soundness_formula(inc::SubcarrierInclusion,
        f_op::UnaryOperation, g_op::UnaryOperation) -> FormalFormula

Direction 1: `∀h∈H_s, f_s(ι_s(h)) =_{B_s} g_s(ι_s(h))`.
"""
function equalizer_image_soundness_formula(inc::SubcarrierInclusion,
        f_op::UnaryOperation, g_op::UnaryOperation)
    H = inc.sub_carrier; B = f_op.target_carrier; iota = inc.inclusion_op.op_sym
    g_op.target_carrier.decl == B.decl || throw(ArgumentError("Equalizer f and g target carrier mismatch"))
    return forall_in(H.symbol, h ->
        element_equality_formula(B.symbol,
            apply_term(f_op.op_sym, apply_term(iota, h)),
            apply_term(g_op.op_sym, apply_term(iota, h)))
    )
end

"""
    equalizer_image_completeness_formula(inc::SubcarrierInclusion,
        f_op::UnaryOperation, g_op::UnaryOperation) -> FormalFormula

Direction 2 (exact image): `∀x∈A_s, f_s(x) =_{B_s} g_s(x) ⇒ ∃h∈H_s, ι_s(h) =_{A_s} x`.
"""
function equalizer_image_completeness_formula(inc::SubcarrierInclusion,
        f_op::UnaryOperation, g_op::UnaryOperation)
    H = inc.sub_carrier; A = inc.parent_carrier; B = f_op.target_carrier; iota = inc.inclusion_op.op_sym
    g_op.target_carrier.decl == B.decl || throw(ArgumentError("Equalizer f and g target carrier mismatch"))
    return forall_in(A.symbol, x ->
        implies_formula(
            element_equality_formula(B.symbol, apply_term(f_op.op_sym, x), apply_term(g_op.op_sym, x)),
            exists_in(H.symbol, h ->
                element_equality_formula(A.symbol, apply_term(iota, h), x)
            )
        )
    )
end

"""
    prove_equalizer_closure(theory::TheorySnapshot, opA::UniversalOperation, opB::UniversalOperation,
        f_maps::AbstractDict{String, UnaryOperation}, g_maps::AbstractDict{String, UnaryOperation},
        f_pres_ev::AlgebraicEvidence, g_pres_ev::AlgebraicEvidence,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        image_sound_evs::AbstractDict{String, <:AlgebraicEvidence},
        image_complete_evs::AbstractDict{String, <:AlgebraicEvidence};
        key, name) -> (TheorySnapshot, Theorem)

Automatically prove the `substructure_closure_obligations` formula for `opA` on
the equalizer sub-carriers `(H_s, ι_s)` of two homomorphisms `f, g : A → B`.
"""
function prove_equalizer_closure(theory::TheorySnapshot, opA::UniversalOperation, opB::UniversalOperation,
        f_maps::AbstractDict{String, UnaryOperation}, g_maps::AbstractDict{String, UnaryOperation},
        f_pres_ev::AlgebraicEvidence, g_pres_ev::AlgebraicEvidence,
        inclusions::AbstractDict{String, SubcarrierInclusion},
        image_sound_evs::AbstractDict{String, <:AlgebraicEvidence},
        image_complete_evs::AbstractDict{String, <:AlgebraicEvidence};
        key::String = "gen2b.eq_closure.$(operation_key(opA))",
        name::String = "Equalizer closure for $(operation_key(opA))")
    sigA = operation_signature(opA); sigB = operation_signature(opB)
    arity(sigA) == arity(sigB) || throw(ArgumentError("Arity mismatch in prove_equalizer_closure"))
    TA = output_sort(sigA); TB = output_sort(sigB)
    TA_key = TA.decl.semantic_key
    inc_T = inclusions[TA_key]
    H_T = inc_T.sub_carrier; iota_T = inc_T.inclusion_op.op_sym
    f_T = f_maps[TA_key]; g_T = g_maps[TA_key]

    _verify_evidence(theory, image_complete_evs[TA_key],
        equalizer_image_completeness_formula(inc_T, f_T, g_T),
        "prove_equalizer_closure target image completeness")

    if opA isa UnaryOperation && opB isa UnaryOperation
        A_car = opA.source_carrier; A_key = A_car.decl.semantic_key
        inc_A = inclusions[A_key]; H_A = inc_A.sub_carrier; iota_A = inc_A.inclusion_op.op_sym
        f_A = f_maps[A_key]; g_A = g_maps[A_key]
        _verify_evidence(theory, image_sound_evs[A_key],
            equalizer_image_soundness_formula(inc_A, f_A, g_A),
            "prove_equalizer_closure source image soundness")
        target = forall_in(H_A.symbol, h1 ->
            exists_in(H_T.symbol, h_out ->
                element_equality_formula(TA.symbol,
                    apply_term(iota_T, h_out),
                    apply_term(opA.op_sym, apply_term(iota_A, h1)))
            )
        )
        prems = (
            AdmissionAssumptionPremise(TB.sym_ref),
            AdmissionAssumptionPremise(TB.trans_ref),
            AdmissionAssumptionPremise(opB.op_resp_ref),
            _premise_for(f_pres_ev),
            _premise_for(g_pres_ev),
            _premise_for(image_sound_evs[A_key]),
            _premise_for(image_complete_evs[TA_key])
        )
        b = _CertBuilder()
        h1 = ParameterTerm("ec_h1", ObjectKind)
        ctx = FormationContext(membership_formula(h1, H_A.symbol))
        ia = apply_term(iota_A, h1; context=ctx)
        op_ia = apply_term(opA.op_sym, ia; context=ctx)
        fa = apply_term(f_A.op_sym, ia; context=ctx)
        ga = apply_term(g_A.op_sym, ia; context=ctx)
        fp = _forall_elim!(b, _hyp!(b, 4), ia) # f_T(opA(ia)) = opB(f_A(ia))
        gp = _forall_elim!(b, _hyp!(b, 5), ia) # g_T(opA(ia)) = opB(g_A(ia))
        eq_fg = _forall_elim!(b, _hyp!(b, 6), h1) # f_A(ia) = g_A(ia)
        opb_eq = _map_resp!(b, _hyp!(b, 3), fa, ga, eq_fg)
        eq_out = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (apply_term(f_T.op_sym, op_ia; context=ctx), apply_term(opB.op_sym, fa; context=ctx), fp),
            (apply_term(opB.op_sym, fa; context=ctx), apply_term(opB.op_sym, ga; context=ctx), opb_eq),
            (apply_term(opB.op_sym, ga; context=ctx), apply_term(g_T.op_sym, op_ia; context=ctx), :sym, gp)
        ])
        ex_h = _imp_elim!(b, _forall_elim!(b, _hyp!(b, 7), op_ia), eq_out)
        root = _forall_intro!(b, target, h1, ex_h)
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    elseif (opA isa BinaryOperation || opA isa HeterogeneousBinaryOperation) &&
           (opB isa BinaryOperation || opB isa HeterogeneousBinaryOperation)
        A1 = sigA.input_sorts[1]; A2 = sigA.input_sorts[2]
        B1 = sigB.input_sorts[1]; B2 = sigB.input_sorts[2]
        A1_k = A1.decl.semantic_key; A2_k = A2.decl.semantic_key
        inc_1 = inclusions[A1_k]; inc_2 = inclusions[A2_k]
        H1 = inc_1.sub_carrier; H2 = inc_2.sub_carrier
        iota_1 = inc_1.inclusion_op.op_sym; iota_2 = inc_2.inclusion_op.op_sym
        f1 = f_maps[A1_k]; f2 = f_maps[A2_k]
        g1 = g_maps[A1_k]; g2 = g_maps[A2_k]
        PA = opA.presentation.product_carrier.symbol
        p1A = opA.presentation.proj1_sym; p2A = opA.presentation.proj2_sym
        PB = opB.presentation.product_carrier.symbol
        p1B = opB.presentation.proj1_sym; p2B = opB.presentation.proj2_sym

        _verify_evidence(theory, image_sound_evs[A1_k],
            equalizer_image_soundness_formula(inc_1, f1, g1),
            "prove_equalizer_closure left image soundness")
        _verify_evidence(theory, image_sound_evs[A2_k],
            equalizer_image_soundness_formula(inc_2, f2, g2),
            "prove_equalizer_closure right image soundness")

        target = forall_in(H1.symbol, h1 ->
            forall_in(H2.symbol, h2 ->
                forall_in(PA, p ->
                    implies_formula(
                        and_formula(
                            element_equality_formula(A1.symbol, apply_term(p1A, p), apply_term(iota_1, h1)),
                            element_equality_formula(A2.symbol, apply_term(p2A, p), apply_term(iota_2, h2))
                        ),
                        exists_in(H_T.symbol, h_out ->
                            element_equality_formula(TA.symbol, apply_term(iota_T, h_out), apply_term(opA.op_sym, p))
                        )
                    )
                )
            )
        )
        # Obtain q ∈ PB with p1B(q) = f1(p1A(p)) ∧ p2B(q) = f2(p2A(p)).
        # Show p1B(q) = g1(p1A(p)) and p2B(q) = g2(p2A(p)) via f_i(p_i(p)) = f_i(ι_i(h_i)) = g_i(ι_i(h_i)) = g_i(p_i(p)).
        # Then f_T(opA(p)) = opB(q) = g_T(opA(p))!
        prems = (
            AdmissionAssumptionPremise(B1.sym_ref),
            AdmissionAssumptionPremise(B1.trans_ref),
            AdmissionAssumptionPremise(B2.sym_ref),
            AdmissionAssumptionPremise(B2.trans_ref),
            AdmissionAssumptionPremise(TB.sym_ref),
            AdmissionAssumptionPremise(TB.trans_ref),
            AdmissionAssumptionPremise(f1.op_resp_ref),
            AdmissionAssumptionPremise(f2.op_resp_ref),
            AdmissionAssumptionPremise(g1.op_resp_ref),
            AdmissionAssumptionPremise(g2.op_resp_ref),
            TopLevelAxiomPremise(declaration_ref(opB.presentation.pair_exists)),
            _premise_for(f_pres_ev),
            _premise_for(g_pres_ev),
            _premise_for(image_sound_evs[A1_k]),
            _premise_for(image_sound_evs[A2_k]),
            _premise_for(image_complete_evs[TA_key])
        )
        b = _CertBuilder()
        h1 = ParameterTerm("ec_h1", ObjectKind); h2 = ParameterTerm("ec_h2", ObjectKind)
        pw = ParameterTerm("ec_p", ObjectKind); qw = ParameterTerm("ec_q", ObjectKind)
        # hyps: 1..16 = prems, 17=h1, 18=h2, 19=pw, 20=(p1A(pw)=ι1(h1) ∧ p2A(pw)=ι2(h2)),
        #       21=qw∈PB, 22=(p1B(qw)=f1(p1A(pw)) ∧ p2B(qw)=f2(p2A(pw)))
        fa1 = target; fa2 = substitute_bound(fa1.body, h1); fa3 = substitute_bound(fa2.body, h2)
        imp_f = substitute_bound(fa3.body, pw)
        ctx = FormationContext(membership_formula(h1, H1.symbol), membership_formula(h2, H2.symbol),
            membership_formula(pw, PA), membership_formula(qw, PB))
        p1p = apply_term(p1A, pw; context=ctx); p2p = apply_term(p2A, pw; context=ctx)
        ia1 = apply_term(iota_1, h1; context=ctx); ia2 = apply_term(iota_2, h2; context=ctx)
        f1_p1p = apply_term(f1.op_sym, p1p; context=ctx); f2_p2p = apply_term(f2.op_sym, p2p; context=ctx)
        f1_ia1 = apply_term(f1.op_sym, ia1; context=ctx); f2_ia2 = apply_term(f2.op_sym, ia2; context=ctx)
        g1_ia1 = apply_term(g1.op_sym, ia1; context=ctx); g2_ia2 = apply_term(g2.op_sym, ia2; context=ctx)
        g1_p1p = apply_term(g1.op_sym, p1p; context=ctx); g2_p2p = apply_term(g2.op_sym, p2p; context=ctx)
        p1q = apply_term(p1B, qw; context=ctx); p2q = apply_term(p2B, qw; context=ctx)

        ex_q = _forall_elim!(b, _forall_elim!(b, _hyp!(b, 11), f1_p1p), f2_p2p)
        h_p1 = _and_l!(b, _hyp!(b, 20)); h_p2 = _and_r!(b, _hyp!(b, 20))
        q_p1 = _and_l!(b, _hyp!(b, 22)); q_p2 = _and_r!(b, _hyp!(b, 22))

        f_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 12), pw), qw), _hyp!(b, 22))
        q_g1 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (p1q, f1_p1p, q_p1),
            (f1_p1p, f1_ia1, _map_resp!(b, _hyp!(b, 7), p1p, ia1, h_p1)),
            (f1_ia1, g1_ia1, _forall_elim!(b, _hyp!(b, 14), h1)),
            (g1_ia1, g1_p1p, :sym, _map_resp!(b, _hyp!(b, 9), p1p, ia1, h_p1))
        ])
        q_g2 = _eq_chain!(b, _hyp!(b, 4), _hyp!(b, 3), [
            (p2q, f2_p2p, q_p2),
            (f2_p2p, f2_ia2, _map_resp!(b, _hyp!(b, 8), p2p, ia2, h_p2)),
            (f2_ia2, g2_ia2, _forall_elim!(b, _hyp!(b, 15), h2)),
            (g2_ia2, g2_p2p, :sym, _map_resp!(b, _hyp!(b, 10), p2p, ia2, h_p2))
        ])
        g_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 13), pw), qw), _and_intro!(b, q_g1, q_g2))
        op_p = apply_term(opA.op_sym, pw; context=ctx)
        op_q = apply_term(opB.op_sym, qw; context=ctx)
        fg_eq = _eq_chain!(b, _hyp!(b, 6), _hyp!(b, 5), [
            (apply_term(f_T.op_sym, op_p; context=ctx), op_q, f_eq),
            (op_q, apply_term(g_T.op_sym, op_p; context=ctx), :sym, g_eq)
        ])
        ex_h = _imp_elim!(b, _forall_elim!(b, _hyp!(b, 16), op_p), fg_eq)
        body = _exists_elim!(b, ex_q, qw, ex_h)
        root = _forall_intro!(b, fa1, h1, _forall_intro!(b, fa2, h2,
            _forall_intro!(b, fa3, pw, _imp_intro!(b, imp_f.antecedent, body))))
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, root)))
    end
    error("Unsupported operation pair in prove_equalizer_closure: $(typeof(opA)), $(typeof(opB))")
end

# ===========================================================================
# Part 2: Generic Quotient Algebra Prototype (GEN2B-G)
# ===========================================================================

"""
    QuotientProjection

Qualified quotient projection `π : A → Q` over an admitted quotient carrier `Q`,
verified with:
- projection totality & respectfulness (`proj_op::UnaryOperation`),
- surjectivity: `∀q∈Q, ∃x∈A, π(x) =_Q q`,
- kernel equality reflection:
  `kernel_fwd`: `∀x,y∈A, π(x) =_Q π(y) ⇒ R(x, y)`
  `kernel_bwd`: `∀x,y∈A, R(x, y) ⇒ π(x) =_Q π(y)`.
"""
struct QuotientProjection
    parent_carrier::AlgebraicCarrier
    quotient_carrier::AlgebraicCarrier
    proj_op::UnaryOperation
    rel_schema::FormalFormula
    surjective_ev::AlgebraicEvidence
    kernel_fwd_ev::AlgebraicEvidence
    kernel_bwd_ev::AlgebraicEvidence

    function QuotientProjection(::_AlgebraToken, parent_carrier::AlgebraicCarrier,
            quotient_carrier::AlgebraicCarrier, proj_op::UnaryOperation,
            rel_schema::FormalFormula, surjective_ev::AlgebraicEvidence,
            kernel_fwd_ev::AlgebraicEvidence, kernel_bwd_ev::AlgebraicEvidence)
        return new(parent_carrier, quotient_carrier, proj_op, rel_schema,
            surjective_ev, kernel_fwd_ev, kernel_bwd_ev)
    end
end

function quotient_surjectivity_formula(A::AlgebraicCarrier, Q::AlgebraicCarrier, pi_sym::FormalTerm)
    return forall_in(Q.symbol, q ->
        exists_in(A.symbol, x ->
            element_equality_formula(Q.symbol, apply_term(pi_sym, x), q)
        )
    )
end

function quotient_kernel_fwd_formula(A::AlgebraicCarrier, Q::AlgebraicCarrier,
        pi_sym::FormalTerm, rel_schema::FormalFormula)
    return forall_in(A.symbol, x ->
        forall_in(A.symbol, y ->
            implies_formula(
                element_equality_formula(Q.symbol, apply_term(pi_sym, x), apply_term(pi_sym, y)),
                instantiate_relation_schema(rel_schema, FormalTerm[x], y)
            )
        )
    )
end

function quotient_kernel_bwd_formula(A::AlgebraicCarrier, Q::AlgebraicCarrier,
        pi_sym::FormalTerm, rel_schema::FormalFormula)
    return forall_in(A.symbol, x ->
        forall_in(A.symbol, y ->
            implies_formula(
                instantiate_relation_schema(rel_schema, FormalTerm[x], y),
                element_equality_formula(Q.symbol, apply_term(pi_sym, x), apply_term(pi_sym, y))
            )
        )
    )
end

function quotient_projection(theory::TheorySnapshot,
        parent_carrier::AlgebraicCarrier, quotient_carrier::AlgebraicCarrier,
        proj_op::UnaryOperation, rel_schema::FormalFormula,
        surjective_ev::AlgebraicEvidence,
        kernel_fwd_ev::AlgebraicEvidence, kernel_bwd_ev::AlgebraicEvidence)
    _verify_carrier_in_theory(theory, parent_carrier, "QuotientProjection parent")
    _verify_carrier_in_theory(theory, quotient_carrier, "QuotientProjection quotient")
    proj_op.source_carrier.decl == parent_carrier.decl || throw(ArgumentError("Projection source mismatch"))
    proj_op.target_carrier.decl == quotient_carrier.decl || throw(ArgumentError("Projection target mismatch"))
    _verify_total_map_in_theory(theory, proj_op.op_map, proj_op.op_resp_ref,
        parent_carrier.decl, quotient_carrier.decl, "QuotientProjection map")
    _verify_evidence(theory, surjective_ev,
        quotient_surjectivity_formula(parent_carrier, quotient_carrier, proj_op.op_sym),
        "QuotientProjection surjectivity")
    _verify_evidence(theory, kernel_fwd_ev,
        quotient_kernel_fwd_formula(parent_carrier, quotient_carrier, proj_op.op_sym, rel_schema),
        "QuotientProjection kernel_fwd")
    _verify_evidence(theory, kernel_bwd_ev,
        quotient_kernel_bwd_formula(parent_carrier, quotient_carrier, proj_op.op_sym, rel_schema),
        "QuotientProjection kernel_bwd")
    return QuotientProjection(_AlgebraToken(), parent_carrier, quotient_carrier, proj_op,
        rel_schema, surjective_ev, kernel_fwd_ev, kernel_bwd_ev)
end

"""
    quotient_operation_schema(op::UniversalOperation,
        projections::AbstractDict{String, QuotientProjection}) -> (OperationSignature, FormalFormula)

Build the quotient operation relation schema (GEN2B-G Section 10.3):
`M_Q(q_1,...,q_n, q) ⇔ ∃x_1∈S_1,...,∃x_n∈S_n, ∃y∈T, (⋀_i π_i(x_i) =_{Q_i} q_i) ∧ M_A(x_1,...,x_n, y) ∧ π_T(y) =_{Q_T} q`.
Uses local existential witnesses without global representative choice.
"""
function quotient_operation_schema(op::UniversalOperation,
        projections::AbstractDict{String, QuotientProjection})
    sig = operation_signature(op)
    T_car = output_sort(sig)
    proj_T = projections[T_car.decl.semantic_key]
    Q_T = proj_T.quotient_carrier
    pi_T = proj_T.proj_op.op_sym
    Q_ins = Tuple(projections[c.decl.semantic_key].quotient_carrier for c in sig.input_sorts)
    q_sig = OperationSignature(Q_ins, Q_T; totality=:total)
    M_A = operation_graph_schema(op)
    n = arity(sig)
    schema = build_relation_schema(q_sig, (args...) -> begin
        qs = FormalTerm[args[1:end-1]...]
        q_out = args[end]
        function bind_x(idx::Int, xs::Vector{FormalTerm})
            if idx > n
                return exists_in(T_car.symbol, y -> begin
                    m_core = and_formula(
                        instantiate_relation_schema(M_A, xs, y),
                        element_equality_formula(Q_T.symbol, apply_term(pi_T, y), q_out)
                    )
                    if n == 0
                        return m_core
                    end
                    peqs = [element_equality_formula(Q_ins[i].symbol,
                        apply_term(projections[sig.input_sorts[i].decl.semantic_key].proj_op.op_sym, xs[i]),
                        qs[i]) for i in 1:n]
                    peq_conj = foldl((a, b) -> and_formula(a, b), peqs)
                    return and_formula(peq_conj, m_core)
                end)
            end
            return exists_in(sig.input_sorts[idx].symbol, x -> bind_x(idx + 1, vcat(xs, FormalTerm[x])))
        end
        bind_x(1, FormalTerm[])
    end)
    return q_sig, schema
end

"""
    prove_quotient_operation_totality(theory, op::RelationalOperation, projections; key, name)
        -> (TheorySnapshot, Theorem)

Prove totality of `M_Q` from surjectivity of input projections `π_i`, totality of `op`,
and reflexivity of `Q_T`. No Choice required!
"""
function prove_quotient_operation_totality(theory::TheorySnapshot, op::RelationalOperation,
        projections::AbstractDict{String, QuotientProjection};
        key::String = "gen2b.quot_tot.$(operation_key(op))",
        name::String = "Quotient totality for $(operation_key(op))")
    q_sig, rel_schema = quotient_operation_schema(op, projections)
    target = relational_totality_formula(q_sig, rel_schema)
    sig = op.signature
    n = arity(sig)
    T_car = sig.output_sort
    proj_T = projections[T_car.decl.semantic_key]
    Q_T = proj_T.quotient_carrier
    pi_T = proj_T.proj_op.op_sym

    prems = Any[_premise_for(op.totality), AdmissionAssumptionPremise(Q_T.refl_ref)]
    surj_idx = Int[]
    for c in sig.input_sorts
        push!(prems, _premise_for(projections[c.decl.semantic_key].surjective_ev))
        push!(surj_idx, length(prems))
    end
    b = _CertBuilder()
    next_h = length(prems) + 1
    qs = ParameterTerm[]; fa_fs = FormalFormula[]; ctx_mems = FormalFormula[]
    cur_f = target
    for i in 1:n
        push!(fa_fs, cur_f)
        qi = ParameterTerm("qt_q$(i)", ObjectKind)
        push!(qs, qi); push!(ctx_mems, membership_formula(qi, q_sig.input_sorts[i].symbol))
        next_h += 1
        cur_f = substitute_bound(cur_f.body, qi)
    end
    ex_qout_f = cur_f
    xs = ParameterTerm[]; peq_hs = Int[]
    for i in 1:n
        xi = ParameterTerm("qt_x$(i)", ObjectKind)
        push!(xs, xi); push!(ctx_mems, membership_formula(xi, sig.input_sorts[i].symbol))
        push!(peq_hs, next_h + 1); next_h += 2
    end
    y = ParameterTerm("qt_y", ObjectKind)
    push!(ctx_mems, membership_formula(y, T_car.symbol))
    my_h = next_h + 1; next_h += 2

    ctx = FormationContext(ctx_mems...)
    pi_y = apply_term(pi_T, y; context=ctx)
    pi_y_refl = _eq_refl!(b, _hyp!(b, 2), pi_y)
    m_core = _and_intro!(b, _hyp!(b, my_h), pi_y_refl)
    inner = if n == 0
        m_core
    else
        _and_intro!(b, _pack_left_and!(b, Int[_hyp!(b, h) for h in peq_hs]), m_core)
    end

    # Build existential intro chain: ∃x1..∃xn, ∃y, ... then ∃q_out (with q_out := pi_T(y))
    ex_fs = FormalFormula[]
    cf = substitute_bound(ex_qout_f.body, pi_y)
    for i in 1:n
        push!(ex_fs, cf)
        cf = substitute_bound(cf.body, xs[i])
    end
    ex_y_f = cf
    node = _exists_intro!(b, ex_y_f, y, inner)
    for i in n:-1:1
        node = _exists_intro!(b, ex_fs[i], xs[i], node)
    end
    node = _exists_intro!(b, ex_qout_f, pi_y, node)

    tot_n = _hyp!(b, 1)
    for xi in xs; tot_n = _forall_elim!(b, tot_n, xi); end
    node = _exists_elim!(b, tot_n, y, node)
    for i in n:-1:1
        surj_n = _forall_elim!(b, _hyp!(b, surj_idx[i]), qs[i])
        node = _exists_elim!(b, surj_n, xs[i], node)
    end
    for i in n:-1:1
        node = _forall_intro!(b, fa_fs[i], qs[i], node)
    end
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, Tuple(prems), _finish(b, node)))
end

"""
    prove_quotient_operation_respectfulness(theory, op::RelationalOperation,
        projections, cong_ev; key, name) -> (TheorySnapshot, Theorem)

Prove respectfulness of `M_Q` from congruence compatibility `cong_ev` and
kernel reflection of the projections `π_i, π_T`.
"""
function prove_quotient_operation_respectfulness(theory::TheorySnapshot, op::RelationalOperation,
        projections::AbstractDict{String, QuotientProjection},
        cong_ev::AlgebraicEvidence;
        key::String = "gen2b.quot_resp.$(operation_key(op))",
        name::String = "Quotient respectfulness for $(operation_key(op))")
    q_sig, rel_schema = quotient_operation_schema(op, projections)
    target = relational_respectfulness_formula(q_sig, rel_schema)
    sig = op.signature
    n = arity(sig)
    T_car = sig.output_sort
    proj_T = projections[T_car.decl.semantic_key]
    Q_T = proj_T.quotient_carrier
    pi_T = proj_T.proj_op.op_sym

    prems = Any[
        AdmissionAssumptionPremise(Q_T.sym_ref),
        AdmissionAssumptionPremise(Q_T.trans_ref),
        _premise_for(cong_ev),
        _premise_for(proj_T.kernel_bwd_ev)
    ]
    q_sym_idx = Int[]; q_trans_idx = Int[]; kfwd_idx = Int[]
    for c in sig.input_sorts
        pr = projections[c.decl.semantic_key]
        push!(prems, AdmissionAssumptionPremise(pr.quotient_carrier.sym_ref)); push!(q_sym_idx, length(prems))
        push!(prems, AdmissionAssumptionPremise(pr.quotient_carrier.trans_ref)); push!(q_trans_idx, length(prems))
        push!(prems, _premise_for(pr.kernel_fwd_ev)); push!(kfwd_idx, length(prems))
    end

    b = _CertBuilder()
    next_h = length(prems) + 1
    ctx_mems = FormalFormula[]
    qs = ParameterTerm[]; qps = ParameterTerm[]; fa_fs = FormalFormula[]
    cur_f = target
    for i in 1:n
        push!(fa_fs, cur_f)
        qi = ParameterTerm("qr_q$(i)", ObjectKind)
        push!(qs, qi); push!(ctx_mems, membership_formula(qi, q_sig.input_sorts[i].symbol))
        next_h += 1; cur_f = substitute_bound(cur_f.body, qi)
    end
    for i in 1:n
        push!(fa_fs, cur_f)
        qpi = ParameterTerm("qr_qp$(i)", ObjectKind)
        push!(qps, qpi); push!(ctx_mems, membership_formula(qpi, q_sig.input_sorts[i].symbol))
        next_h += 1; cur_f = substitute_bound(cur_f.body, qpi)
    end
    fa_y = cur_f; qy = ParameterTerm("qr_y", ObjectKind)
    push!(ctx_mems, membership_formula(qy, Q_T.symbol)); next_h += 1
    fa_yp = substitute_bound(fa_y.body, qy); qyp = ParameterTerm("qr_yp", ObjectKind)
    push!(ctx_mems, membership_formula(qyp, Q_T.symbol)); next_h += 1
    imp_f = substitute_bound(fa_yp.body, qyp)
    ant_h = next_h; next_h += 1

    # Witness eliminations for M_Q(qs, qy) -> xs, y1
    xs = ParameterTerm[]; x_wit_hs = Int[]
    for i in 1:n
        xi = ParameterTerm("qr_x$(i)", ObjectKind)
        push!(xs, xi); push!(ctx_mems, membership_formula(xi, sig.input_sorts[i].symbol))
        push!(x_wit_hs, next_h + 1); next_h += 2
    end
    y1 = ParameterTerm("qr_y1", ObjectKind); push!(ctx_mems, membership_formula(y1, T_car.symbol))
    c1_h = next_h + 1; next_h += 2

    # Witness eliminations for M_Q(qps, qyp) -> xps, y2
    xps = ParameterTerm[]; xp_wit_hs = Int[]
    for i in 1:n
        xpi = ParameterTerm("qr_xp$(i)", ObjectKind)
        push!(xps, xpi); push!(ctx_mems, membership_formula(xpi, sig.input_sorts[i].symbol))
        push!(xp_wit_hs, next_h + 1); next_h += 2
    end
    y2 = ParameterTerm("qr_y2", ObjectKind); push!(ctx_mems, membership_formula(y2, T_car.symbol))
    c2_h = next_h + 1; next_h += 2

    ctx = FormationContext(ctx_mems...)
    rels_n = n == 0 ? _hyp!(b, ant_h) : _and_r!(b, _hyp!(b, ant_h))

    if n == 0
        m1_n = _and_l!(b, _hyp!(b, c1_h)); piy1_eq_qy = _and_r!(b, _hyp!(b, c1_h))
        m2_n = _and_l!(b, _hyp!(b, c2_h)); piy2_eq_qyp = _and_r!(b, _hyp!(b, c2_h))
        cn = _forall_elim!(b, _forall_elim!(b, _hyp!(b, 3), y1), y2)
        y1_rel_y2 = _imp_elim!(b, cn, _and_intro!(b, m1_n, m2_n))
    else
        q_eqs = _unpack_left_and!(b, _and_l!(b, _hyp!(b, ant_h)), n)
        p1_eqs = _unpack_left_and!(b, _and_l!(b, _hyp!(b, c1_h)), n)
        p2_eqs = _unpack_left_and!(b, _and_l!(b, _hyp!(b, c2_h)), n)
        m1_core = _and_r!(b, _hyp!(b, c1_h)); m1_n = _and_l!(b, m1_core); piy1_eq_qy = _and_r!(b, m1_core)
        m2_core = _and_r!(b, _hyp!(b, c2_h)); m2_n = _and_l!(b, m2_core); piy2_eq_qyp = _and_r!(b, m2_core)

        rel_in = Int[]
        for i in 1:n
            pi_i = projections[sig.input_sorts[i].decl.semantic_key].proj_op.op_sym
            pix = apply_term(pi_i, xs[i]; context=ctx)
            pixp = apply_term(pi_i, xps[i]; context=ctx)
            pi_eq = _eq_chain!(b, _hyp!(b, q_trans_idx[i]), _hyp!(b, q_sym_idx[i]), [
                (pix, qs[i], p1_eqs[i]),
                (qs[i], qps[i], q_eqs[i]),
                (qps[i], pixp, :sym, p2_eqs[i])
            ])
            push!(rel_in, _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, kfwd_idx[i]), xs[i]), xps[i]), pi_eq))
        end
        cn = _hyp!(b, 3)
        for xi in xs; cn = _forall_elim!(b, cn, xi); end
        for xpi in xps; cn = _forall_elim!(b, cn, xpi); end
        cn = _forall_elim!(b, _forall_elim!(b, cn, y1), y2)
        y1_rel_y2 = _imp_elim!(b, cn, _and_intro!(b, _pack_left_and!(b, rel_in), _and_intro!(b, m1_n, m2_n)))
    end

    piy1 = apply_term(pi_T, y1; context=ctx); piy2 = apply_term(pi_T, y2; context=ctx)
    piy_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 4), y1), y2), y1_rel_y2)
    qy_eq_qyp = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
        (qy, piy1, :sym, piy1_eq_qy),
        (piy1, piy2, piy_eq),
        (piy2, qyp, piy2_eq_qyp)
    ])

    # Close ExistsElims in reverse order: y2, xps[n..1], y1, xs[n..1]
    body = _exists_elim!(b, n == 0 ? _and_r!(b, rels_n) : _hyp!(b, xp_wit_hs[n]), y2, qy_eq_qyp)
    for i in n:-1:1
        src = i == 1 ? _and_r!(b, rels_n) : _hyp!(b, xp_wit_hs[i - 1])
        body = _exists_elim!(b, src, xps[i], body)
    end
    body = _exists_elim!(b, n == 0 ? _and_l!(b, rels_n) : _hyp!(b, x_wit_hs[n]), y1, body)
    for i in n:-1:1
        src = i == 1 ? _and_l!(b, rels_n) : _hyp!(b, x_wit_hs[i - 1])
        body = _exists_elim!(b, src, xs[i], body)
    end
    body = _forall_intro!(b, fa_y, qy, _forall_intro!(b, fa_yp, qyp, _imp_intro!(b, imp_f.antecedent, body)))
    all_p = vcat(qs, qps)
    for i in length(all_p):-1:1
        body = _forall_intro!(b, fa_fs[i], all_p[i], body)
    end
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, Tuple(prems), _finish(b, body)))
end

function prove_quotient_operation_functionality(theory::TheorySnapshot, op::RelationalOperation,
        projections::AbstractDict{String, QuotientProjection},
        resp_thm::Theorem;
        key::String = "gen2b.quot_func.$(operation_key(op))",
        name::String = "Quotient functionality for $(operation_key(op))")
    q_sig, rel_schema = quotient_operation_schema(op, projections)
    target = relational_functionality_formula(q_sig, rel_schema)
    n = arity(q_sig)
    if n == 0
        prems = (TheoremPremise(declaration_ref(resp_thm)),)
        b = _CertBuilder()
        return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, _hyp!(b, 1))))
    end
    prems = Any[TheoremPremise(declaration_ref(resp_thm))]
    refl_idx = Int[]
    for c in q_sig.input_sorts
        push!(prems, AdmissionAssumptionPremise(c.refl_ref))
        push!(refl_idx, length(prems))
    end
    b = _CertBuilder()
    next_h = length(prems) + 1
    xs = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = target
    for i in 1:n
        push!(fa_fs, cur_f)
        xi = ParameterTerm("qf_x$(i)", ObjectKind)
        push!(xs, xi); next_h += 1
        cur_f = substitute_bound(cur_f.body, xi)
    end
    fa_y1 = cur_f; y1 = ParameterTerm("qf_y1", ObjectKind); next_h += 1
    fa_y2 = substitute_bound(fa_y1.body, y1); y2 = ParameterTerm("qf_y2", ObjectKind); next_h += 1
    imp_f = substitute_bound(fa_y2.body, y2)
    ant_h = next_h
    eqs = Int[_eq_refl!(b, _hyp!(b, refl_idx[i]), xs[i]) for i in 1:n]
    rn = _hyp!(b, 1)
    for xi in xs; rn = _forall_elim!(b, rn, xi); end
    for xi in xs; rn = _forall_elim!(b, rn, xi); end
    rn = _forall_elim!(b, _forall_elim!(b, rn, y1), y2)
    y1_eq_y2 = _imp_elim!(b, rn, _and_intro!(b, _pack_left_and!(b, eqs), _hyp!(b, ant_h)))
    body = _forall_intro!(b, fa_y1, y1, _forall_intro!(b, fa_y2, y2, _imp_intro!(b, imp_f.antecedent, y1_eq_y2)))
    for i in n:-1:1
        body = _forall_intro!(b, fa_fs[i], xs[i], body)
    end
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, Tuple(prems), _finish(b, body)))
end

function construct_quotient_relational_operation(theory::TheorySnapshot, op::RelationalOperation,
        projections::AbstractDict{String, QuotientProjection},
        cong_ev::AlgebraicEvidence;
        key_prefix::String = "gen2b.quot.$(operation_key(op))",
        name::String = "Quotient $(operation_key(op))")
    q_sig, rel_schema = quotient_operation_schema(op, projections)
    t1, tot_thm = prove_quotient_operation_totality(theory, op, projections;
        key="$(key_prefix).totality", name="$(name) totality")
    t2, resp_thm = prove_quotient_operation_respectfulness(t1, op, projections, cong_ev;
        key="$(key_prefix).respectfulness", name="$(name) respectfulness")
    t3, func_thm = prove_quotient_operation_functionality(t2, op, projections, resp_thm;
        key="$(key_prefix).functionality", name="$(name) functionality")
    rel_op = qualify_relational_operation(t3, "$(key_prefix).op", name, q_sig, rel_schema,
        tot_thm, func_thm, resp_thm)
    return t3, rel_op
end
