# JMC-ST1 Research Candidate: Constructed Cartesian Products & Direct Product Integration.
#
# Bridges SetSemantics's `settheory.cartesian_product.v1` foundation capability and
# public `AbstractCarrierDeclaration` interface with Algebra's `AlgebraicCarrier`,
# `ProductPresentation`, and generic direct-product algebra constructions.

"""
    construct_cartesian_product_carrier(theory::TheorySnapshot,
        left_carrier::AlgebraicCarrier, right_carrier::AlgebraicCarrier,
        key::String, name::String; provider, capability_id,
        proj1_key, proj1_name, proj2_key, proj2_name) -> NamedTuple

Construct `P = A × B` via SetSemantics's reviewed `settheory.cartesian_product.v1`
foundation capability, obtain canonical total respectful projections `π₁ : P → A`,
`π₂ : P → B`, and return `P` wrapped as a qualified `AlgebraicCarrier` via the
public `AbstractCarrierDeclaration` interface.
"""
function construct_cartesian_product_carrier(
        theory::TheorySnapshot,
        left_carrier::AlgebraicCarrier,
        right_carrier::AlgebraicCarrier,
        key::String,
        name::String;
        provider = SetSemantics._st1_set_theory_provider(),
        capability_id::String = "settheory.cartesian_product.v1",
        proj1_key::String = "$(key)_proj1",
        proj1_name::String = "$(name)_Proj1",
        proj2_key::String = "$(key)_proj2",
        proj2_name::String = "$(name)_Proj2")
    _verify_carrier_in_theory(theory, left_carrier, "construct_cartesian_product_carrier left")
    _verify_carrier_in_theory(theory, right_carrier, "construct_cartesian_product_carrier right")

    spec = SetSemantics._build_cartesian_product_spec(
        theory, left_carrier.decl, right_carrier.decl)
    res = SetSemantics._admit_cartesian_product(
        theory, spec, provider.capabilities, provider.issuers, capability_id, key;
        display_name=name, proj1_key=proj1_key, proj1_name=proj1_name,
        proj2_key=proj2_key, proj2_name=proj2_name)

    t_out = res.theory
    prod_carrier = qualified_carrier_from_declaration(t_out, res.carrier)

    return (
        theory = t_out,
        product_carrier = prod_carrier,
        left_carrier = left_carrier,
        right_carrier = right_carrier,
        proj1 = res.proj1,
        proj2 = res.proj2,
        proj1_resp_ref = res.proj1_resp_ref,
        proj2_resp_ref = res.proj2_resp_ref,
        pair_exists_axiom = res.pair_exists_axiom,
        pair_unique_axiom = res.pair_unique_axiom,
        certificate = res.certificate,
        spec = res.spec,
        raw_result = res,
    )
end

"""
    constructed_product_presentation(theory::TheorySnapshot,
        carrier::AlgebraicCarrier, key::String, name::String;
        provider, capability_id) -> (TheorySnapshot, ProductPresentation, NamedTuple)

Automatically construct `P = A × A` via ST1 (`settheory.cartesian_product.v1`) and
convert the result into a standard `ProductPresentation` consumable by all existing
binary operations and algebraic structures (without manually declaring `P`, `p1`, `p2`,
`pair_exists`, or `pair_unique`).
"""
function constructed_product_presentation(
        theory::TheorySnapshot,
        carrier::AlgebraicCarrier,
        key::String,
        name::String;
        provider = SetSemantics._st1_set_theory_provider(),
        capability_id::String = "settheory.cartesian_product.v1")
    prod_res = construct_cartesian_product_carrier(
        theory, carrier, carrier, key, name;
        provider=provider, capability_id=capability_id)
    pres = ProductPresentation(
        _AlgebraToken(),
        carrier,
        prod_res.product_carrier,
        prod_res.proj1,
        prod_res.proj2,
        formal_symbol(prod_res.proj1),
        formal_symbol(prod_res.proj2),
        prod_res.proj1_resp_ref,
        prod_res.proj2_resp_ref,
        prod_res.pair_exists_axiom,
        prod_res.pair_unique_axiom,
    )
    return (prod_res.theory, pres, prod_res)
end

"""
    construct_direct_product_unary_algebra(theory::TheorySnapshot,
        A::AlgebraicCarrier, f_A::UnaryOperation,
        B::AlgebraicCarrier, f_B::UnaryOperation,
        key::String, name::String;
        f_A_idempotent::Union{Nothing,AlgebraicEvidence}=nothing,
        f_B_idempotent::Union{Nothing,AlgebraicEvidence}=nothing,
        provider) -> NamedTuple

Generic direct product of two unary algebras `(A, f_A)` and `(B, f_B)`:
1. Constructs `P = A × B` via ST1 (`settheory.cartesian_product.v1`).
2. Defines the componentwise functional relation
   `R_f(p, q) := π₁(q) =_A f_A(π₁(p)) ∧ π₂(q) =_B f_B(π₂(p))`
   and proves totality & functionality as `KernelChecked` theorems.
3. If `f_A_idempotent` (`∀a∈A, f_A(f_A(a)) =_A f_A(a)`) and `f_B_idempotent`
   (`∀b∈B, f_B(f_B(b)) =_B f_B(b)`) are provided, automatically proves relational
   idempotence on `P = A × B` as a `KernelChecked` theorem:
   `∀p∈P, ∀q∈P, R_f(p, q) ⇒ R_f(q, q)`.
"""
function construct_direct_product_unary_algebra(
        theory::TheorySnapshot,
        A::AlgebraicCarrier,
        f_A::UnaryOperation,
        B::AlgebraicCarrier,
        f_B::UnaryOperation,
        key::String,
        name::String;
        f_A_idempotent::Union{Nothing,AlgebraicEvidence} = nothing,
        f_B_idempotent::Union{Nothing,AlgebraicEvidence} = nothing,
        provider = SetSemantics._st1_set_theory_provider())
    _verify_carrier_in_theory(theory, A, "direct product A")
    _verify_carrier_in_theory(theory, B, "direct product B")
    _verify_total_map_in_theory(theory, f_A.op_map, f_A.op_resp_ref, A.decl, A.decl, "f_A")
    _verify_total_map_in_theory(theory, f_B.op_map, f_B.op_resp_ref, B.decl, B.decl, "f_B")

    prod_res = construct_cartesian_product_carrier(
        theory, A, B, key, name; provider=provider)
    t1 = prod_res.theory
    P = prod_res.product_carrier
    pi1_sym = formal_symbol(prod_res.proj1)
    pi2_sym = formal_symbol(prod_res.proj2)

    # Componentwise pairing maps: f_A ∘ π₁ : P → A and f_B ∘ π₂ : P → B
    # We prove totality & functionality of R_f(p, q) := π₁(q) =_A f_A(π₁(p)) ∧ π₂(q) =_B f_B(π₂(p))
    # directly as KernelChecked theorems!
    tot_target = forall_in(P.symbol; name=:p, kind=ObjectKind) do p, ctx_p
        exists_in(P.symbol; name=:q, kind=ObjectKind, context=ctx_p) do q, ctx_pq
            and_formula(
                element_equality_formula(A.symbol,
                    apply_term(pi1_sym, q; context=ctx_pq),
                    apply_term(f_A.op_sym, apply_term(pi1_sym, p; context=ctx_pq); context=ctx_pq);
                    formation_context=ctx_pq),
                element_equality_formula(B.symbol,
                    apply_term(pi2_sym, q; context=ctx_pq),
                    apply_term(f_B.op_sym, apply_term(pi2_sym, p; context=ctx_pq); context=ctx_pq);
                    formation_context=ctx_pq))
        end
    end

    pe_prem = TopLevelAxiomPremise(declaration_ref(prod_res.pair_exists_axiom))
    b_tot = _CertBuilder()
    p_v = ParameterTerm("dp_tot_p", ObjectKind)
    ctx_p = FormationContext(membership_formula(p_v, P.symbol))
    fa_p1 = apply_term(f_A.op_sym, apply_term(pi1_sym, p_v; context=ctx_p); context=ctx_p)
    fb_p2 = apply_term(f_B.op_sym, apply_term(pi2_sym, p_v; context=ctx_p); context=ctx_p)
    h_pe = _forall_elim!(b_tot, _forall_elim!(b_tot, _hyp!(b_tot, 1), fa_p1), fb_p2)
    t2, tot_thm = declare_theorem(t1, "$(key)_op_totality", "$(name)_OpTotality", tot_target,
        checked_proof(t1, tot_target, (pe_prem,), _finish(b_tot, _forall_intro!(b_tot, tot_target, p_v, h_pe))))

    # Functionality: ∀p,q,r ∈ P, (R_f(p,q) ∧ R_f(p,r)) ⇒ q =_P r
    func_target = forall_in(P.symbol; name=:p, kind=ObjectKind) do p, ctx_p
        forall_in(P.symbol; name=:q, kind=ObjectKind, context=ctx_p) do q, ctx_pq
            forall_in(P.symbol; name=:r, kind=ObjectKind, context=ctx_pq) do r, ctx_pqr
                rq = and_formula(
                    element_equality_formula(A.symbol,
                        apply_term(pi1_sym, q; context=ctx_pqr),
                        apply_term(f_A.op_sym, apply_term(pi1_sym, p; context=ctx_pqr); context=ctx_pqr);
                        formation_context=ctx_pqr),
                    element_equality_formula(B.symbol,
                        apply_term(pi2_sym, q; context=ctx_pqr),
                        apply_term(f_B.op_sym, apply_term(pi2_sym, p; context=ctx_pqr); context=ctx_pqr);
                        formation_context=ctx_pqr))
                rr = and_formula(
                    element_equality_formula(A.symbol,
                        apply_term(pi1_sym, r; context=ctx_pqr),
                        apply_term(f_A.op_sym, apply_term(pi1_sym, p; context=ctx_pqr); context=ctx_pqr);
                        formation_context=ctx_pqr),
                    element_equality_formula(B.symbol,
                        apply_term(pi2_sym, r; context=ctx_pqr),
                        apply_term(f_B.op_sym, apply_term(pi2_sym, p; context=ctx_pqr); context=ctx_pqr);
                        formation_context=ctx_pqr))
                implies_formula(and_formula(rq, rr),
                    element_equality_formula(P.symbol, q, r; formation_context=ctx_pqr))
            end
        end
    end

    pu_prem = TopLevelAxiomPremise(declaration_ref(prod_res.pair_unique_axiom))
    func_prems = (
        pu_prem,
        AdmissionAssumptionPremise(A.sym_ref),
        AdmissionAssumptionPremise(A.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
    )

    b_fn = _CertBuilder()
    pv = ParameterTerm("dp_fn_p", ObjectKind)
    qv = ParameterTerm("dp_fn_q", ObjectKind)
    rv = ParameterTerm("dp_fn_r", ObjectKind)
    ctx_pqr = FormationContext(membership_formula(pv, P.symbol),
        membership_formula(qv, P.symbol), membership_formula(rv, P.symbol))
    fa_p1_f = apply_term(f_A.op_sym, apply_term(pi1_sym, pv; context=ctx_pqr); context=ctx_pqr)
    fb_p2_f = apply_term(f_B.op_sym, apply_term(pi2_sym, pv; context=ctx_pqr); context=ctx_pqr)
    q1 = apply_term(pi1_sym, qv; context=ctx_pqr); q2 = apply_term(pi2_sym, qv; context=ctx_pqr)
    r1 = apply_term(pi1_sym, rv; context=ctx_pqr); r2 = apply_term(pi2_sym, rv; context=ctx_pqr)
    ant_fn = and_formula(
        and_formula(element_equality_formula(A.symbol, q1, fa_p1_f; formation_context=ctx_pqr),
                    element_equality_formula(B.symbol, q2, fb_p2_f; formation_context=ctx_pqr)),
        and_formula(element_equality_formula(A.symbol, r1, fa_p1_f; formation_context=ctx_pqr),
                    element_equality_formula(B.symbol, r2, fb_p2_f; formation_context=ctx_pqr)))
    h_ant = _hyp!(b_fn, 9)
    h_rq = _and_l!(b_fn, h_ant); h_rr = _and_r!(b_fn, h_ant)
    h_q1 = _and_l!(b_fn, h_rq);  h_q2 = _and_r!(b_fn, h_rq)
    h_r1 = _and_l!(b_fn, h_rr);  h_r2 = _and_r!(b_fn, h_rr)
    h_q1_r1 = _eq_trans!(b_fn, _hyp!(b_fn, 3), q1, fa_p1_f, r1, h_q1, _eq_sym!(b_fn, _hyp!(b_fn, 2), r1, fa_p1_f, h_r1))
    h_q2_r2 = _eq_trans!(b_fn, _hyp!(b_fn, 5), q2, fb_p2_f, r2, h_q2, _eq_sym!(b_fn, _hyp!(b_fn, 4), r2, fb_p2_f, h_r2))
    h_qr = _imp_elim!(b_fn, _forall_elim!(b_fn, _forall_elim!(b_fn, _hyp!(b_fn, 1), qv), rv), _and_intro!(b_fn, h_q1_r1, h_q2_r2))
    imp_fn = _imp_intro!(b_fn, ant_fn, h_qr)
    ctx_pq = FormationContext(membership_formula(pv, P.symbol), membership_formula(qv, P.symbol))
    f_r = forall_in(P.symbol; name=:r, kind=ObjectKind, context=ctx_pq) do r_, ctx_
        rq_ = and_formula(
            element_equality_formula(A.symbol, apply_term(pi1_sym, qv; context=ctx_), apply_term(f_A.op_sym, apply_term(pi1_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_),
            element_equality_formula(B.symbol, apply_term(pi2_sym, qv; context=ctx_), apply_term(f_B.op_sym, apply_term(pi2_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_))
        rr_ = and_formula(
            element_equality_formula(A.symbol, apply_term(pi1_sym, r_; context=ctx_), apply_term(f_A.op_sym, apply_term(pi1_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_),
            element_equality_formula(B.symbol, apply_term(pi2_sym, r_; context=ctx_), apply_term(f_B.op_sym, apply_term(pi2_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_))
        implies_formula(and_formula(rq_, rr_), element_equality_formula(P.symbol, qv, r_; formation_context=ctx_))
    end
    ctx_p2 = FormationContext(membership_formula(pv, P.symbol))
    f_q = forall_in(P.symbol; name=:q, kind=ObjectKind, context=ctx_p2) do q_, ctx_q_
        forall_in(P.symbol; name=:r, kind=ObjectKind, context=ctx_q_) do r_, ctx_
            rq_ = and_formula(
                element_equality_formula(A.symbol, apply_term(pi1_sym, q_; context=ctx_), apply_term(f_A.op_sym, apply_term(pi1_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_),
                element_equality_formula(B.symbol, apply_term(pi2_sym, q_; context=ctx_), apply_term(f_B.op_sym, apply_term(pi2_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_))
            rr_ = and_formula(
                element_equality_formula(A.symbol, apply_term(pi1_sym, r_; context=ctx_), apply_term(f_A.op_sym, apply_term(pi1_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_),
                element_equality_formula(B.symbol, apply_term(pi2_sym, r_; context=ctx_), apply_term(f_B.op_sym, apply_term(pi2_sym, pv; context=ctx_); context=ctx_); formation_context=ctx_))
            implies_formula(and_formula(rq_, rr_), element_equality_formula(P.symbol, q_, r_; formation_context=ctx_))
        end
    end
    root_fn = _forall_intro!(b_fn, func_target, pv, _forall_intro!(b_fn, f_q, qv, _forall_intro!(b_fn, f_r, rv, imp_fn)))
    t3, func_thm = declare_theorem(t2, "$(key)_op_functionality", "$(name)_OpFunctionality", func_target,
        checked_proof(t2, func_target, func_prems, _finish(b_fn, root_fn)))

    # Optional: Pure equational identity preservation (idempotence)
    idemp_thm = nothing
    t_final = t3
    if f_A_idempotent !== nothing && f_B_idempotent !== nothing
        exp_A = forall_in(A.symbol; name=:a, kind=ObjectKind) do a, ctx
            fa = apply_term(f_A.op_sym, a; context=ctx)
            element_equality_formula(A.symbol, apply_term(f_A.op_sym, fa; context=ctx), fa;
                formation_context=ctx)
        end
        exp_B = forall_in(B.symbol; name=:b, kind=ObjectKind) do b, ctx
            fb = apply_term(f_B.op_sym, b; context=ctx)
            element_equality_formula(B.symbol, apply_term(f_B.op_sym, fb; context=ctx), fb;
                formation_context=ctx)
        end
        _verify_evidence(t3, f_A_idempotent, exp_A, "f_A idempotent")
        _verify_evidence(t3, f_B_idempotent, exp_B, "f_B idempotent")

        idemp_target = forall_in(P.symbol; name=:p, kind=ObjectKind) do p, ctx_p
            forall_in(P.symbol; name=:q, kind=ObjectKind, context=ctx_p) do q, ctx_pq
                r_pq = and_formula(
                    element_equality_formula(A.symbol,
                        apply_term(pi1_sym, q; context=ctx_pq),
                        apply_term(f_A.op_sym, apply_term(pi1_sym, p; context=ctx_pq); context=ctx_pq);
                        formation_context=ctx_pq),
                    element_equality_formula(B.symbol,
                        apply_term(pi2_sym, q; context=ctx_pq),
                        apply_term(f_B.op_sym, apply_term(pi2_sym, p; context=ctx_pq); context=ctx_pq);
                        formation_context=ctx_pq))
                r_qq = and_formula(
                    element_equality_formula(A.symbol,
                        apply_term(pi1_sym, q; context=ctx_pq),
                        apply_term(f_A.op_sym, apply_term(pi1_sym, q; context=ctx_pq); context=ctx_pq);
                        formation_context=ctx_pq),
                    element_equality_formula(B.symbol,
                        apply_term(pi2_sym, q; context=ctx_pq),
                        apply_term(f_B.op_sym, apply_term(pi2_sym, q; context=ctx_pq); context=ctx_pq);
                        formation_context=ctx_pq))
                implies_formula(r_pq, r_qq)
            end
        end

        prem_A = f_A_idempotent isa Axiom ? TopLevelAxiomPremise(declaration_ref(f_A_idempotent)) :
                 TheoremPremise(declaration_ref(f_A_idempotent))
        prem_B = f_B_idempotent isa Axiom ? TopLevelAxiomPremise(declaration_ref(f_B_idempotent)) :
                 TheoremPremise(declaration_ref(f_B_idempotent))
        idemp_prems = (
            prem_A, prem_B,
            AdmissionAssumptionPremise(f_A.op_resp_ref),
            AdmissionAssumptionPremise(f_B.op_resp_ref),
            AdmissionAssumptionPremise(A.sym_ref),
            AdmissionAssumptionPremise(A.trans_ref),
            AdmissionAssumptionPremise(B.sym_ref),
            AdmissionAssumptionPremise(B.trans_ref),
        )
        b_id = _CertBuilder()
        pi_v = ParameterTerm("dp_id_p", ObjectKind)
        qi_v = ParameterTerm("dp_id_q", ObjectKind)
        ctx_id = FormationContext(membership_formula(pi_v, P.symbol), membership_formula(qi_v, P.symbol))
        p1i = apply_term(pi1_sym, pi_v; context=ctx_id); q1i = apply_term(pi1_sym, qi_v; context=ctx_id)
        fa_p1i = apply_term(f_A.op_sym, p1i; context=ctx_id); fa_q1i = apply_term(f_A.op_sym, q1i; context=ctx_id)
        fa_fa_p1i = apply_term(f_A.op_sym, fa_p1i; context=ctx_id)
        p2i = apply_term(pi2_sym, pi_v; context=ctx_id); q2i = apply_term(pi2_sym, qi_v; context=ctx_id)
        fb_p2i = apply_term(f_B.op_sym, p2i; context=ctx_id); fb_q2i = apply_term(f_B.op_sym, q2i; context=ctx_id)
        fb_fb_p2i = apply_term(f_B.op_sym, fb_p2i; context=ctx_id)
        ant_id = and_formula(
            element_equality_formula(A.symbol, q1i, fa_p1i; formation_context=ctx_id),
            element_equality_formula(B.symbol, q2i, fb_p2i; formation_context=ctx_id))
        # prems 1..8, p∈P=9, q∈P=10, ant_id=11
        h_q1i = _and_l!(b_id, _hyp!(b_id, 11))
        h_q2i = _and_r!(b_id, _hyp!(b_id, 11))
        h_faq1_fafap1 = _map_resp!(b_id, _hyp!(b_id, 3), q1i, fa_p1i, h_q1i)
        h_fafap1_fap1 = _forall_elim!(b_id, _hyp!(b_id, 1), p1i)
        h_faq1_fap1 = _eq_trans!(b_id, _hyp!(b_id, 6), fa_q1i, fa_fa_p1i, fa_p1i, h_faq1_fafap1, h_fafap1_fap1)
        h_fap1_faq1 = _eq_sym!(b_id, _hyp!(b_id, 5), fa_q1i, fa_p1i, h_faq1_fap1)
        h_left = _eq_trans!(b_id, _hyp!(b_id, 6), q1i, fa_p1i, fa_q1i, h_q1i, h_fap1_faq1)

        h_fbq2_fbfbp2 = _map_resp!(b_id, _hyp!(b_id, 4), q2i, fb_p2i, h_q2i)
        h_fbfbp2_fbp2 = _forall_elim!(b_id, _hyp!(b_id, 2), p2i)
        h_fbq2_fbp2 = _eq_trans!(b_id, _hyp!(b_id, 8), fb_q2i, fb_fb_p2i, fb_p2i, h_fbq2_fbfbp2, h_fbfbp2_fbp2)
        h_fbp2_fbq2 = _eq_sym!(b_id, _hyp!(b_id, 7), fb_q2i, fb_p2i, h_fbq2_fbp2)
        h_right = _eq_trans!(b_id, _hyp!(b_id, 8), q2i, fb_p2i, fb_q2i, h_q2i, h_fbp2_fbq2)

        imp_id = _imp_intro!(b_id, ant_id, _and_intro!(b_id, h_left, h_right))
        ctx_idp = FormationContext(membership_formula(pi_v, P.symbol))
        f_idq = forall_in(P.symbol; name=:q, kind=ObjectKind, context=ctx_idp) do q_, ctx_
            r_pq_ = and_formula(
                element_equality_formula(A.symbol, apply_term(pi1_sym, q_; context=ctx_), apply_term(f_A.op_sym, apply_term(pi1_sym, pi_v; context=ctx_); context=ctx_); formation_context=ctx_),
                element_equality_formula(B.symbol, apply_term(pi2_sym, q_; context=ctx_), apply_term(f_B.op_sym, apply_term(pi2_sym, pi_v; context=ctx_); context=ctx_); formation_context=ctx_))
            r_qq_ = and_formula(
                element_equality_formula(A.symbol, apply_term(pi1_sym, q_; context=ctx_), apply_term(f_A.op_sym, apply_term(pi1_sym, q_; context=ctx_); context=ctx_); formation_context=ctx_),
                element_equality_formula(B.symbol, apply_term(pi2_sym, q_; context=ctx_), apply_term(f_B.op_sym, apply_term(pi2_sym, q_; context=ctx_); context=ctx_); formation_context=ctx_))
            implies_formula(r_pq_, r_qq_)
        end
        root_id = _forall_intro!(b_id, idemp_target, pi_v, _forall_intro!(b_id, f_idq, qi_v, imp_id))
        t_final, idemp_thm = declare_theorem(t3, "$(key)_op_idempotent", "$(name)_OpIdempotent", idemp_target,
            checked_proof(t3, idemp_target, idemp_prems, _finish(b_id, root_id)))
    end

    return (
        theory = t_final,
        product_carrier = P,
        product_result = prod_res,
        totality_theorem = tot_thm,
        functionality_theorem = func_thm,
        idempotent_theorem = idemp_thm,
    )
end
