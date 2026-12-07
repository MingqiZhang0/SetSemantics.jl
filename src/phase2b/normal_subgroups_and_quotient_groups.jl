# Algebra Phase 2B — Part IV: Normal Subgroups, Group Congruences & Quotient Groups.
#
# Reuses `group_to_generative_spec`, `_prove_constant_op_congruence`,
# ST3 `construct_quotient_algebra`, and `prove_quotient_projection_preservation`.

"""
    normal_subgroup_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm) -> FormalFormula

Formula: `∀g∈G, ∀n∈N, ∀p1,p2∈P_G, ((p1_1(p1)=g ∧ p1_2(p1)=ι(n)) ∧ (p2_1(p2)=μ(p1) ∧ p2_2(p2)=g⁻¹)) ⇒ ∃n'∈N, ι(n')=μ(p2)`.
Expresses conjugation invariance `g · ι(n) · g⁻¹ ∈ N` for general (non-abelian) groups.
"""
function normal_subgroup_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    invG = G.inverse_sym
    return forall_in(SG, g ->
        forall_in(H.symbol, n ->
            forall_in(PG, pa ->
                forall_in(PG, pb ->
                    implies_formula(
                        and_formula(
                            and_formula(
                                element_equality_formula(SG, apply_term(p1, pa), g),
                                element_equality_formula(SG, apply_term(p2, pa), apply_term(incl_sym, n))),
                            and_formula(
                                element_equality_formula(SG, apply_term(p1, pb), apply_term(mu, pa)),
                                element_equality_formula(SG, apply_term(p2, pb), apply_term(invG, g)))),
                        exists_in(H.symbol, np ->
                            element_equality_formula(SG, apply_term(incl_sym, np), apply_term(mu, pb))))))))
end

struct NormalSubgroup
    subgroup::SubgroupStructure
    normality::AlgebraicEvidence

    function NormalSubgroup(::_AlgebraToken, subgroup::SubgroupStructure, normality::AlgebraicEvidence)
        return new(subgroup, normality)
    end
end

function normal_subgroup(theory::TheorySnapshot, sg::SubgroupStructure, normality_ev::AlgebraicEvidence)
    _verify_subgroup_in_theory(theory, sg, "NormalSubgroup subgroup")
    _verify_evidence(theory, normality_ev,
        normal_subgroup_formula(sg.parent_group, sg.carrier, sg.inclusion_sym),
        "NormalSubgroup normality")
    return NormalSubgroup(_AlgebraToken(), sg, normality_ev)
end

"""
    normal_subgroup_congruence_schema(G::Group, N::NormalSubgroup) -> FormalFormula

Relation schema: `a ~_N b := a⁻¹ · b ∈ N`, i.e.:
    `∀a,b∈G, ∃n∈N, ∃p∈P_G, (p1(p) =_G a⁻¹ ∧ p2(p) =_G b) ∧ μ(p) =_G ι(n)`.
"""
function normal_subgroup_congruence_schema(G::Group, N::NormalSubgroup)
    SG = algebra_carrier(G)
    op = operation(G)
    PG = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    invG = G.inverse_sym
    N_car = N.subgroup.carrier; iota = N.subgroup.inclusion_sym
    sig = OperationSignature((SG,), SG)
    return build_relation_schema(sig, (a, b) ->
        exists_in(N_car.symbol, n ->
            exists_in(PG.symbol, p ->
                and_formula(
                    and_formula(
                        element_equality_formula(SG.symbol, apply_term(p1, p), apply_term(invG, a)),
                        element_equality_formula(SG.symbol, apply_term(p2, p), b)),
                    element_equality_formula(SG.symbol, apply_term(mu, p), apply_term(iota, n))))))
end

function _prove_normal_subgroup_congruence_refl(theory::TheorySnapshot, G::Group, N::NormalSubgroup,
        rel_schema::FormalFormula; key::String, name::String)
    SG = algebra_carrier(G)
    op = operation(G)
    PG = op.presentation.product_carrier
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    invG = G.inverse_sym; eG = G.monoid.identity_sym
    N_car = N.subgroup.carrier; iota = N.subgroup.inclusion_sym

    target = SetSemantics._quotient_reflexivity_formula(SG.symbol, ObjectKind, rel_schema)
    prems = (
        AdmissionAssumptionPremise(SG.sym_ref),
        AdmissionAssumptionPremise(SG.trans_ref),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        AdmissionAssumptionPremise(G.inverse_resp_ref),
        _premise_for(G.left_inverse),
        _premise_for(N.subgroup.contains_identity),
    )
    b = _CertBuilder()
    av = ParameterTerm("ngcr_a", ObjectKind)
    nv = ParameterTerm("ngcr_n", ObjectKind)
    pv = ParameterTerm("ngcr_p", ObjectKind)
    ctx = FormationContext(membership_formula(av, SG.symbol), membership_formula(nv, N_car.symbol),
        membership_formula(pv, PG.symbol))
    inva = apply_term(invG, av; context=ctx)
    p1p = apply_term(p1, pv; context=ctx); p2p = apply_term(p2, pv; context=ctx); mup = apply_term(mu, pv; context=ctx)
    invp2 = apply_term(invG, p2p; context=ctx); ep2 = apply_term(eG, p2p; context=ctx)
    in_n = apply_term(iota, nv; context=ctx)

    # prems: 1=sym, 2=trans, 3=pair_exists, 4=inv_resp, 5=left_inv, 6=N_has_e
    # hyps: 7=a; ExistsElim(N_has_e, nv): 8=nv, 9=(∀x, ι(nv)=e(x))
    # ExistsElim(pair_exists(a⁻¹, a), pv): 10=pv, 11=(p1(pv)=a⁻¹ ∧ p2(pv)=a)
    h_p1 = _and_l!(b, _hyp!(b, 11)); h_p2 = _and_r!(b, _hyp!(b, 11))
    h_invp2_inva = _map_resp!(b, _hyp!(b, 4), p2p, av, h_p2)
    h_p1_invp2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(p1p, inva, h_p1), (inva, invp2, :sym, h_invp2_inva)])
    h_mu_ep2 = _imp_e!(b, _fa_e!(b, _hyp!(b, 5), pv), h_p1_invp2)
    h_in_ep2 = _fa_e!(b, _hyp!(b, 9), p2p)
    h_mu_in = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [(mup, ep2, h_mu_ep2), (ep2, in_n, :sym, h_in_ep2)])

    ex_n_f = substitute_bound(target.body, av)
    ex_p_f = substitute_bound(ex_n_f.body, nv)
    h_ex_p = _fa_e!(b, _fa_e!(b, _hyp!(b, 3), inva), av)
    node = _fa_i!(b, target, av,
        _ex_e!(b, _hyp!(b, 6), nv,
            _ex_e!(b, h_ex_p, pv,
                _ex_i!(b, ex_n_f, nv,
                    _ex_i!(b, ex_p_f, pv, _and_i!(b, _hyp!(b, 11), h_mu_in))))))
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

function _prove_normal_subgroup_congruence_eq_compat(theory::TheorySnapshot, G::Group, N::NormalSubgroup,
        rel_schema::FormalFormula, refl_thm::Theorem; key::String, name::String)
    SG = algebra_carrier(G)
    op = operation(G)
    PG = op.presentation.product_carrier
    p2 = op.presentation.proj2_sym
    N_car = N.subgroup.carrier

    target = SetSemantics._quotient_eq_compat_formula(SG.symbol, ObjectKind, rel_schema)
    prems = (
        AdmissionAssumptionPremise(SG.trans_ref),
        TheoremPremise(declaration_ref(refl_thm)),
    )
    b = _CertBuilder()
    av = ParameterTerm("ngce_a", ObjectKind); bv = ParameterTerm("ngce_b", ObjectKind)
    nv = ParameterTerm("ngce_n", ObjectKind); pv = ParameterTerm("ngce_p", ObjectKind)
    ctx = FormationContext(membership_formula(av, SG.symbol), membership_formula(bv, SG.symbol),
        membership_formula(nv, N_car.symbol), membership_formula(pv, PG.symbol))
    p2p = apply_term(p2, pv; context=ctx)
    # prems: 1=trans, 2=refl; hyps: 3=a, 4=b, 5=(a=b); nv: 6,7; pv: 8,9
    h_p2_b = _eq_trans!(b, _hyp!(b, 1), p2p, av, bv, _and_r!(b, _and_l!(b, _hyp!(b, 9))), _hyp!(b, 5))
    h_body = _and_i!(b, _and_i!(b, _and_l!(b, _and_l!(b, _hyp!(b, 9))), h_p2_b), _and_r!(b, _hyp!(b, 9)))

    f1 = target; f2 = substitute_bound(f1.body, av); imp_f = substitute_bound(f2.body, bv)
    ex_n_f = imp_f.consequent; ex_p_f = substitute_bound(ex_n_f.body, nv)
    node = _fa_i!(b, f1, av, _fa_i!(b, f2, bv, _imp_i!(b, imp_f.antecedent,
        _ex_e!(b, _fa_e!(b, _hyp!(b, 2), av), nv,
            _ex_e!(b, _hyp!(b, 7), pv,
                _ex_i!(b, ex_n_f, nv, _ex_i!(b, ex_p_f, pv, h_body)))))))
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, node)))
end

struct QualifiedQuotientGroup
    parent_group::Group
    normal_subgroup::NormalSubgroup
    parent_spec::GenerativeTheorySpec
    parent_ops::NamedTuple
    congruence_schema::FormalFormula
    quotient_algebra::QualifiedQuotientAlgebra
    projection::QuotientProjection
    proj_hom_theorems::Dict{String, Theorem}
end

"""
    quotient_group(theory::TheorySnapshot, G::Group, N::NormalSubgroup,
        sym_ev, trans_ev, mul_cong_ev, inv_cong_ev; key_prefix, name)
        -> (TheorySnapshot, QualifiedQuotientGroup)

Construct the universal quotient group `G / N` via ST3 `construct_quotient_algebra`.
Automatically proves `refl`, `eq_compat`, `e_cong`, and canonical projection
homomorphism preservation for `mul`, `e`, and `inv` as `KernelChecked` theorems.
"""
function quotient_group(
        theory::TheorySnapshot,
        G::Group,
        N::NormalSubgroup,
        sym_ev::AlgebraicEvidence,
        trans_ev::AlgebraicEvidence,
        mul_cong_ev::AlgebraicEvidence,
        inv_cong_ev::AlgebraicEvidence;
        key_prefix::String = "p2b.qgrp.$(algebra_carrier(G).decl.semantic_key)",
        name::String = "QuotientGroup($(algebra_carrier(G).decl.display_name))")
    SG = algebra_carrier(G)
    sk = SG.decl.semantic_key
    t, pspec, pops = group_to_generative_spec(theory, G; key_prefix="$(key_prefix).src")
    rel_schema = normal_subgroup_congruence_schema(G, N)
    t, refl_thm = _prove_normal_subgroup_congruence_refl(t, G, N, rel_schema;
        key="$(key_prefix).cong.refl", name="$(name) Congruence Refl")
    t, eqc_thm = _prove_normal_subgroup_congruence_eq_compat(t, G, N, rel_schema, refl_thm;
        key="$(key_prefix).cong.eq_compat", name="$(name) Congruence EqCompat")
    t, e_cong_thm = _prove_constant_op_congruence(t, SG, rel_schema, pops.e,
        G.monoid.identity_sym, G.monoid.identity_constant, eqc_thm;
        key="$(key_prefix).cong.e", name="$(name) Identity Congruence")

    equiv_data = Dict{String, NamedTuple}(
        sk => (rel_schema=rel_schema, refl_ev=refl_thm, sym_ev=sym_ev, trans_ev=trans_ev, eq_compat_ev=eqc_thm)
    )
    cong_evs = Dict{String, AlgebraicEvidence}(
        operation_key(pops.mul) => mul_cong_ev,
        operation_key(pops.e) => e_cong_thm,
        operation_key(pops.inv) => inv_cong_ev,
    )
    t, qalg = construct_quotient_algebra(t, pspec, equiv_data, cong_evs;
        key_prefix="$(key_prefix).st3", name=name)

    proj_hom = Dict{String, Theorem}()
    for op in pspec.operations
        ok = operation_key(op)
        t, pthm = prove_quotient_projection_preservation(t, qalg, op;
            key="$(key_prefix).qhom.$(ok)", name="$(name) Projection preserves $(ok)")
        proj_hom[ok] = pthm
    end
    qgrp = QualifiedQuotientGroup(G, N, pspec, pops, rel_schema, qalg, qalg.projections[sk], proj_hom)
    return t, qgrp
end
