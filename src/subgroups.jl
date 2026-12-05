# Stage ALG-G4: Subgroups via Admitted Subset Carrier & Injective Inclusion (ι : H → G).
#
# Because SetSemantics v0.3 RC does not yet provide automatic subset-comprehension
# `SetDeclaration` formation (`{x ∈ G | P(x)}`) or automatic map restriction, `Algebra.jl`
# distinguishes:
#   - `SubgroupCarrierInclusion`: an admitted carrier `H` with an injective inclusion `ι : H → G`
#   - Explicit closure formulas (`subgroup_contains_identity_formula`,
#     `subgroup_closed_mul_formula`, `subgroup_closed_inv_formula`,
#     `one_step_subgroup_criterion_formula`)
#   - `SubgroupStructure`: a qualified subgroup with verified nonemptiness + identity/mul/inv closure
#   - `prove_subgroup_contains_identity`: KernelChecked proof that `H` nonempty + one-step
#     criterion (`a, b ∈ H ⇒ a · b⁻¹ ∈ H`) implies `H` contains the identity `e_G`.

function injective_map_formula(H_sym::FormalTerm, G_sym::FormalTerm, incl_sym::FormalTerm)
    return forall_in(H_sym, h1 ->
        forall_in(H_sym, h2 ->
            implies_formula(
                element_equality_formula(G_sym, apply_term(incl_sym, h1), apply_term(incl_sym, h2)),
                element_equality_formula(H_sym, h1, h2)
            )
        )
    )
end

function subgroup_contains_identity_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)
    SG = algebra_carrier(G).symbol
    eG = G.monoid.identity_sym
    return exists_in(H.symbol, h ->
        forall_in(SG, x ->
            element_equality_formula(SG, apply_term(incl_sym, h), apply_term(eG, x))
        )
    )
end

function subgroup_closed_mul_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    return forall_in(H.symbol, h1 ->
        forall_in(H.symbol, h2 ->
            forall_in(PG, p ->
                implies_formula(
                    and_formula(
                        element_equality_formula(SG, apply_term(p1, p), apply_term(incl_sym, h1)),
                        element_equality_formula(SG, apply_term(p2, p), apply_term(incl_sym, h2))
                    ),
                    exists_in(H.symbol, h3 ->
                        element_equality_formula(SG, apply_term(incl_sym, h3), apply_term(mu, p))
                    )
                )
            )
        )
    )
end

function subgroup_closed_inv_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)
    SG = algebra_carrier(G).symbol
    invG = G.inverse_sym
    return forall_in(H.symbol, h ->
        exists_in(H.symbol, h_inv ->
            element_equality_formula(SG, apply_term(incl_sym, h_inv), apply_term(invG, apply_term(incl_sym, h)))
        )
    )
end

"""
    one_step_subgroup_criterion_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)

Formula: `∀h1,h2∈H, ∀p∈P_G, (p1(p) =_G ι(h1) ∧ p2(p) =_G inv_G(ι(h2))) ⇒ ∃h3∈H, ι(h3) =_G μ_G(p)`.
Expresses the classical one-step subgroup test: `a, b ∈ H ⇒ a · b⁻¹ ∈ H`.
"""
function one_step_subgroup_criterion_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    invG = G.inverse_sym
    return forall_in(H.symbol, h1 ->
        forall_in(H.symbol, h2 ->
            forall_in(PG, p ->
                implies_formula(
                    and_formula(
                        element_equality_formula(SG, apply_term(p1, p), apply_term(incl_sym, h1)),
                        element_equality_formula(SG, apply_term(p2, p), apply_term(invG, apply_term(incl_sym, h2)))
                    ),
                    exists_in(H.symbol, h3 ->
                        element_equality_formula(SG, apply_term(incl_sym, h3), apply_term(mu, p))
                    )
                )
            )
        )
    )
end

struct SubgroupStructure
    parent_group::Group
    carrier::AlgebraicCarrier
    inclusion_map::MapDeclaration
    inclusion_sym::FormalTerm
    inclusion_resp_ref::Any
    inclusion_injective::AlgebraicEvidence
    nonempty::AlgebraicEvidence
    contains_identity::AlgebraicEvidence
    closed_mul::AlgebraicEvidence
    closed_inv::AlgebraicEvidence

    function SubgroupStructure(::_AlgebraToken, parent_group::Group, carrier::AlgebraicCarrier,
            inclusion_map::MapDeclaration, inclusion_sym::FormalTerm, inclusion_resp_ref,
            inclusion_injective::AlgebraicEvidence, nonempty::AlgebraicEvidence,
            contains_identity::AlgebraicEvidence, closed_mul::AlgebraicEvidence,
            closed_inv::AlgebraicEvidence)
        return new(parent_group, carrier, inclusion_map, inclusion_sym, inclusion_resp_ref,
            inclusion_injective, nonempty, contains_identity, closed_mul, closed_inv)
    end
end

function subgroup_structure(theory::TheorySnapshot, G::Group, H::AlgebraicCarrier,
        incl_map::MapDeclaration, incl_resp_ref, incl_inj::AlgebraicEvidence,
        nonempty_ev::AlgebraicEvidence, id_ev::AlgebraicEvidence,
        mul_ev::AlgebraicEvidence, inv_ev::AlgebraicEvidence)
    _verify_group_in_theory(theory, G, "Subgroup parent group")
    _verify_carrier_in_theory(theory, H, "Subgroup carrier")
    _verify_total_map_in_theory(theory, incl_map, incl_resp_ref, H.decl, algebra_carrier(G).decl, "Subgroup inclusion")
    incl_sym = formal_symbol(incl_map)
    _verify_evidence(theory, incl_inj, injective_map_formula(H.symbol, algebra_carrier(G).symbol, incl_sym), "Subgroup inclusion injectivity")
    _verify_evidence(theory, nonempty_ev, carrier_nonempty_formula(H.symbol), "Subgroup nonemptiness")
    _verify_evidence(theory, id_ev, subgroup_contains_identity_formula(G, H, incl_sym), "Subgroup identity closure")
    _verify_evidence(theory, mul_ev, subgroup_closed_mul_formula(G, H, incl_sym), "Subgroup multiplication closure")
    _verify_evidence(theory, inv_ev, subgroup_closed_inv_formula(G, H, incl_sym), "Subgroup inverse closure")
    return SubgroupStructure(_AlgebraToken(), G, H, incl_map, incl_sym, incl_resp_ref,
        incl_inj, nonempty_ev, id_ev, mul_ev, inv_ev)
end

"""
    prove_subgroup_contains_identity(theory, G::Group, H::AlgebraicCarrier,
        incl_sym::FormalTerm, nonempty_H::AlgebraicEvidence, one_step_ev::AlgebraicEvidence;
        key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of part 1 of the One-Step Subgroup Criterion:
If `H` is nonempty and closed under `a · b⁻¹`, then `H` contains the group identity `e_G`.
"""
function prove_subgroup_contains_identity(theory::TheorySnapshot, G::Group, H::AlgebraicCarrier,
        incl_sym::FormalTerm, nonempty_H::AlgebraicEvidence, one_step_ev::AlgebraicEvidence;
        key::String = "$(H.decl.semantic_key).subgroup_contains_identity",
        name::String = "One-step subgroup criterion implies identity membership")
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    eG = G.monoid.identity_sym; invG = G.inverse_sym

    _verify_evidence(theory, nonempty_H, carrier_nonempty_formula(H.symbol), "Subgroup nonemptiness")
    _verify_evidence(theory, one_step_ev, one_step_subgroup_criterion_formula(G, H, incl_sym), "One-step subgroup criterion")

    target = subgroup_contains_identity_formula(G, H, incl_sym)

    h_w  = ParameterTerm("sgid_h", ObjectKind)
    p_w  = ParameterTerm("sgid_p", ObjectKind)
    h0_w = ParameterTerm("sgid_h0", ObjectKind)
    x_p  = ParameterTerm("sgid_x", ObjectKind)

    ctx_all = FormationContext(
        membership_formula(h_w, H.symbol),
        membership_formula(p_w, PG),
        membership_formula(h0_w, H.symbol),
        membership_formula(x_p, SG)
    )

    ih = apply_term(incl_sym, h_w; context=ctx_all)
    inv_ih = apply_term(invG, ih; context=ctx_all)
    p1p = apply_term(p1, p_w; context=ctx_all); p2p = apply_term(p2, p_w; context=ctx_all); mup = apply_term(mu, p_w; context=ctx_all)
    ih0 = apply_term(incl_sym, h0_w; context=ctx_all)

    inner_x = substitute_bound(target.body, h0_w)

    # Premises:
    # 1: nonempty_H, 2: one_step_ev, 3: G.pair_exists, 4: G.right_inv, 5: G.e_const,
    # 6: G.inv.resp, 7: SG.sym, 8: SG.trans
    # Witnesses: 9: h∈H, 10: h=_H h, 11: p∈PG, 12: pair_p, 13: h0∈H, 14: ι(h0)=μ(p), 15: x∈SG
    b = _CertBuilder()
    h_ne    = _hyp!(b, 1)
    h_step  = _hyp!(b, 2)
    h_exG   = _hyp!(b, 3)
    h_rinv  = _hyp!(b, 4)
    h_eG    = _hyp!(b, 5)
    h_inv_r = _hyp!(b, 6)
    h_symG  = _hyp!(b, 7)
    h_transG = _hyp!(b, 8)

    ex_p = _forall_elim!(b, _forall_elim!(b, h_exG, ih), inv_ih)
    hp = _hyp!(b, 12); p1p_ih = _and_l!(b, hp); p2p_invih = _and_r!(b, hp)

    ex_h0 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_step, h_w), h_w), p_w), _and_intro!(b, p1p_ih, p2p_invih))
    ih0_mup = _hyp!(b, 14)

    # mu(p) = e_G(p1(p)) = e_G(x)
    ih_p1p = _eq_sym!(b, h_symG, p1p, ih, p1p_ih)
    invih_invp1p = _map_resp!(b, h_inv_r, ih, p1p, ih_p1p)
    p2p_invp1p = _eq_trans!(b, h_transG, p2p, inv_ih, apply_term(invG, p1p; context=ctx_all), p2p_invih, invih_invp1p)
    mup_ep1p = _imp_elim!(b, _forall_elim!(b, h_rinv, p_w), p2p_invp1p)
    ep1p_ex = _forall_elim!(b, _forall_elim!(b, h_eG, p1p), x_p)
    ih0_ex = _eq_chain!(b, h_transG, h_symG, [
        (ih0, mup, ih0_mup),
        (mup, apply_term(eG, p1p; context=ctx_all), mup_ep1p),
        (apply_term(eG, p1p; context=ctx_all), apply_term(eG, x_p; context=ctx_all), ep1p_ex),
    ])

    fx = _forall_intro!(b, inner_x, x_p, ih0_ex)
    ex_res = _exists_intro!(b, target, h0_w, fx)
    el_h0 = _exists_elim!(b, ex_h0, h0_w, ex_res)
    el_p  = _exists_elim!(b, ex_p, p_w, el_h0)
    el_h  = _exists_elim!(b, h_ne, h_w, el_p)

    cert = _finish(b, el_h)
    prems = (
        _premise_for(nonempty_H),
        _premise_for(one_step_ev),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        _premise_for(G.right_inverse),
        _premise_for(G.monoid.identity_constant),
        AdmissionAssumptionPremise(G.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    prove_subgroup_closed_inv(theory, G::Group, H::AlgebraicCarrier,
        incl_sym::FormalTerm, id_ev::AlgebraicEvidence, one_step_ev::AlgebraicEvidence;
        key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of part 2 of the One-Step Subgroup Criterion:
If `H` contains `e_G` and is closed under `a · b⁻¹`, then `H` is closed under inverses.
"""
function prove_subgroup_closed_inv(theory::TheorySnapshot, G::Group, H::AlgebraicCarrier,
        incl_sym::FormalTerm, id_ev::AlgebraicEvidence, one_step_ev::AlgebraicEvidence;
        key::String = "$(H.decl.semantic_key).subgroup_closed_inv",
        name::String = "One-step subgroup criterion implies inverse closure")
    _verify_group_in_theory(theory, G, "prove_subgroup_closed_inv")
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    eG = G.monoid.identity_sym; invG = G.inverse_sym

    _verify_evidence(theory, id_ev, subgroup_contains_identity_formula(G, H, incl_sym), "Subgroup identity membership")
    _verify_evidence(theory, one_step_ev, one_step_subgroup_criterion_formula(G, H, incl_sym), "One-step subgroup criterion")

    target = subgroup_closed_inv_formula(G, H, incl_sym)

    h_p   = ParameterTerm("sginv_h", ObjectKind)
    h0_w  = ParameterTerm("sginv_h0", ObjectKind)
    p_w   = ParameterTerm("sginv_p", ObjectKind)
    hi_w  = ParameterTerm("sginv_hi", ObjectKind)

    ctx = FormationContext(
        membership_formula(h_p, H.symbol),
        membership_formula(h0_w, H.symbol),
        membership_formula(p_w, PG),
        membership_formula(hi_w, H.symbol)
    )

    ih = apply_term(incl_sym, h_p; context=ctx)
    inv_ih = apply_term(invG, ih; context=ctx)
    ih0 = apply_term(incl_sym, h0_w; context=ctx)
    ihi = apply_term(incl_sym, hi_w; context=ctx)
    p1p = apply_term(p1, p_w; context=ctx); p2p = apply_term(p2, p_w; context=ctx); mup = apply_term(mu, p_w; context=ctx)

    f_ex = substitute_bound(target.body, h_p)

    # Premises:
    # 1: id_ev, 2: one_step_ev, 3: pair_exists, 4: left_id, 5: transG
    # Bound/witnesses:
    # 6: h∈H, 7: h0∈H, 8: ∀x∈G, ι(h0)=e(x), 9: p∈PG, 10: p1(p)=ι(h0) ∧ p2(p)=inv(ι(h)),
    # 11: hi∈H, 12: ι(hi)=mu(p)
    b = _CertBuilder()
    h_id = _hyp!(b, 1); h_step = _hyp!(b, 2); h_exG = _hyp!(b, 3)
    h_lid = _hyp!(b, 4); h_transG = _hyp!(b, 5)

    h0_eq_e = _hyp!(b, 8)
    ex_p = _forall_elim!(b, _forall_elim!(b, h_exG, ih0), inv_ih)
    hp = _hyp!(b, 10); p1p_ih0 = _and_l!(b, hp); p2p_invih = _and_r!(b, hp)

    ex_hi = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_step, h0_w), h_p), p_w), _and_intro!(b, p1p_ih0, p2p_invih))
    ihi_mup = _hyp!(b, 12)

    # p1(p) = ι(h0) = e(p2(p)) => mu(p) = p2(p) = inv(ι(h))
    ih0_ep2p = _forall_elim!(b, h0_eq_e, p2p)
    p1p_ep2p = _eq_trans!(b, h_transG, p1p, ih0, apply_term(eG, p2p; context=ctx), p1p_ih0, ih0_ep2p)
    mup_p2p  = _imp_elim!(b, _forall_elim!(b, h_lid, p_w), p1p_ep2p)
    ihi_p2p  = _eq_trans!(b, h_transG, ihi, mup, p2p, ihi_mup, mup_p2p)
    ihi_invih = _eq_trans!(b, h_transG, ihi, p2p, inv_ih, ihi_p2p, p2p_invih)

    ex_res = _exists_intro!(b, f_ex, hi_w, ihi_invih)
    el_hi  = _exists_elim!(b, ex_hi, hi_w, ex_res)
    el_p   = _exists_elim!(b, ex_p, p_w, el_hi)
    el_h0  = _exists_elim!(b, h_id, h0_w, el_p)
    fh     = _forall_intro!(b, target, h_p, el_h0)

    cert = _finish(b, fh)
    prems = (
        _premise_for(id_ev),
        _premise_for(one_step_ev),
        TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)),
        _premise_for(G.monoid.left_identity),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    prove_subgroup_closed_mul(theory, G::Group, H::AlgebraicCarrier,
        incl_sym::FormalTerm, inv_ev::AlgebraicEvidence, one_step_ev::AlgebraicEvidence,
        double_inv_thm::Theorem; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof of part 3 of the One-Step Subgroup Criterion:
If `H` is closed under inverses and `a · b⁻¹`, then `H` is closed under multiplication `a · b`.
"""
function prove_subgroup_closed_mul(theory::TheorySnapshot, G::Group, H::AlgebraicCarrier,
        incl_sym::FormalTerm, inv_ev::AlgebraicEvidence, one_step_ev::AlgebraicEvidence,
        double_inv_thm::Theorem;
        key::String = "$(H.decl.semantic_key).subgroup_closed_mul",
        name::String = "One-step subgroup criterion implies multiplication closure")
    _verify_group_in_theory(theory, G, "prove_subgroup_closed_mul")
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    invG = G.inverse_sym

    _verify_evidence(theory, inv_ev, subgroup_closed_inv_formula(G, H, incl_sym), "Subgroup inverse closure")
    _verify_evidence(theory, one_step_ev, one_step_subgroup_criterion_formula(G, H, incl_sym), "One-step subgroup criterion")
    _verify_evidence(theory, double_inv_thm, double_inverse_formula(G), "Double inverse theorem")

    target = subgroup_closed_mul_formula(G, H, incl_sym)

    h1_p = ParameterTerm("sgmul_h1", ObjectKind)
    h2_p = ParameterTerm("sgmul_h2", ObjectKind)
    p_p  = ParameterTerm("sgmul_p", ObjectKind)
    h2i_w = ParameterTerm("sgmul_h2i", ObjectKind)

    ctx = FormationContext(
        membership_formula(h1_p, H.symbol),
        membership_formula(h2_p, H.symbol),
        membership_formula(p_p, PG),
        membership_formula(h2i_w, H.symbol)
    )

    ih1 = apply_term(incl_sym, h1_p; context=ctx)
    ih2 = apply_term(incl_sym, h2_p; context=ctx)
    ih2i = apply_term(incl_sym, h2i_w; context=ctx)
    inv_ih2 = apply_term(invG, ih2; context=ctx)
    inv_ih2i = apply_term(invG, ih2i; context=ctx)
    inv_inv_ih2 = apply_term(invG, inv_ih2; context=ctx)
    p1p = apply_term(p1, p_p; context=ctx); p2p = apply_term(p2, p_p; context=ctx)

    f_h2 = substitute_bound(target.body, h1_p)
    f_p  = substitute_bound(f_h2.body, h2_p)
    f_imp = substitute_bound(f_p.body, p_p)

    # Premises: 1: inv_ev, 2: one_step_ev, 3: double_inv_thm, 4: inv_resp, 5: symG, 6: transG
    # Bound/witnesses: 7:h1, 8:h2, 9:p, 10:p1(p)=ι(h1)∧p2(p)=ι(h2), 11:h2i∈H, 12:ι(h2i)=inv(ι(h2))
    b = _CertBuilder()
    h_inv = _hyp!(b, 1); h_step = _hyp!(b, 2); h_dinv = _hyp!(b, 3)
    h_invr = _hyp!(b, 4); h_symG = _hyp!(b, 5); h_transG = _hyp!(b, 6)

    hp = _hyp!(b, 10); p1p_ih1 = _and_l!(b, hp); p2p_ih2 = _and_r!(b, hp)
    ex_h2i = _forall_elim!(b, h_inv, h2_p)
    ih2i_invih2 = _hyp!(b, 12)

    # p2(p) = ι(h2) = inv(inv(ι(h2))) = inv(ι(h2i))
    dinv_ih2 = _forall_elim!(b, h_dinv, ih2) # inv(inv(ι(h2))) = ι(h2)
    inv_ih2i_dinv = _map_resp!(b, h_invr, ih2i, inv_ih2, ih2i_invih2) # inv(ι(h2i)) = inv(inv(ι(h2)))
    p2p_inv_ih2i = _eq_chain!(b, h_transG, h_symG, [
        (p2p, ih2, p2p_ih2),
        (ih2, inv_inv_ih2, :sym, dinv_ih2),
        (inv_inv_ih2, inv_ih2i, :sym, inv_ih2i_dinv)
    ])

    ex_h3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_step, h1_p), h2i_w), p_p),
        _and_intro!(b, p1p_ih1, p2p_inv_ih2i))

    el_h2i = _exists_elim!(b, ex_h2i, h2i_w, ex_h3)
    imp_n  = _imp_intro!(b, f_imp.antecedent, el_h2i)
    fp_n   = _forall_intro!(b, f_p, p_p, imp_n)
    fh2_n  = _forall_intro!(b, f_h2, h2_p, fp_n)
    fh1_n  = _forall_intro!(b, target, h1_p, fh2_n)

    cert = _finish(b, fh1_n)
    prems = (
        _premise_for(inv_ev),
        _premise_for(one_step_ev),
        TheoremPremise(declaration_ref(double_inv_thm)),
        AdmissionAssumptionPremise(G.inverse_resp_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# Stage P2A-G (6.3): Induced Subgroup Multiplication Functionality Contract
# ---------------------------------------------------------------------------

"""
    subgroup_induced_mul_functional_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)

Formula: `∀h1,h2∈H, ∀p∈P_G, (p1(p)=_G ι(h1) ∧ p2(p)=_G ι(h2)) ⇒
    ∃h3∈H, ι(h3)=_G μ(p) ∧ ∀h4∈H, ι(h4)=_G μ(p) ⇒ h4 =_H h3`.

Establishes existence and uniqueness (functionality) of the induced subgroup multiplication
without falsely claiming that a `MapDeclaration` on `H × H → H` has been constructed.
"""
function subgroup_induced_mul_functional_formula(G::Group, H::AlgebraicCarrier, incl_sym::FormalTerm)
    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym; mu = op.op_sym
    return forall_in(H.symbol, h1 ->
        forall_in(H.symbol, h2 ->
            forall_in(PG, p ->
                implies_formula(
                    and_formula(
                        element_equality_formula(SG, apply_term(p1, p), apply_term(incl_sym, h1)),
                        element_equality_formula(SG, apply_term(p2, p), apply_term(incl_sym, h2))
                    ),
                    exists_in(H.symbol, h3 ->
                        and_formula(
                            element_equality_formula(SG, apply_term(incl_sym, h3), apply_term(mu, p)),
                            forall_in(H.symbol, h4 ->
                                implies_formula(
                                    element_equality_formula(SG, apply_term(incl_sym, h4), apply_term(mu, p)),
                                    element_equality_formula(H.symbol, h4, h3)
                                )
                            )
                        )
                    )
                )
            )
        )
    )
end

"""
    prove_subgroup_induced_mul_functional(theory, sg::SubgroupStructure; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that a `SubgroupStructure`'s multiplication closure and injective inclusion
yield a unique `h3 ∈ H` with `ι(h3) =_G ι(h1) · ι(h2)`.
"""
function prove_subgroup_induced_mul_functional(theory::TheorySnapshot, sg::SubgroupStructure;
        key::String = "$(sg.carrier.decl.semantic_key).induced_mul_functional",
        name::String = "Subgroup induced multiplication existence and uniqueness")
    G = sg.parent_group; H = sg.carrier; incl_sym = sg.inclusion_sym
    _verify_group_in_theory(theory, G, "prove_subgroup_induced_mul_functional")
    _verify_evidence(theory, sg.closed_mul, subgroup_closed_mul_formula(G, H, incl_sym), "Subgroup closed_mul")
    _verify_evidence(theory, sg.inclusion_injective, injective_map_formula(H.symbol, algebra_carrier(G).symbol, incl_sym), "Subgroup injectivity")

    op = operation(G)
    SG = algebra_carrier(G).symbol
    PG = op.presentation.product_carrier.symbol
    mu = op.op_sym
    target = subgroup_induced_mul_functional_formula(G, H, incl_sym)

    h1_p = ParameterTerm("sgfn_h1", ObjectKind)
    h2_p = ParameterTerm("sgfn_h2", ObjectKind)
    p_p  = ParameterTerm("sgfn_p", ObjectKind)
    h3_w = ParameterTerm("sgfn_h3", ObjectKind)
    h4_p = ParameterTerm("sgfn_h4", ObjectKind)

    ctx = FormationContext(
        membership_formula(h1_p, H.symbol), membership_formula(h2_p, H.symbol),
        membership_formula(p_p, PG), membership_formula(h3_w, H.symbol),
        membership_formula(h4_p, H.symbol)
    )
    ih3 = apply_term(incl_sym, h3_w; context=ctx)
    ih4 = apply_term(incl_sym, h4_p; context=ctx)
    mup = apply_term(mu, p_p; context=ctx)

    f_h2  = substitute_bound(target.body, h1_p)
    f_p   = substitute_bound(f_h2.body, h2_p)
    f_imp = substitute_bound(f_p.body, p_p)
    f_ex  = f_imp.consequent
    f_and = substitute_bound(f_ex.body, h3_w)
    f_h4  = f_and.right
    f_uimp = substitute_bound(f_h4.body, h4_p)

    # Premises: 1: closed_mul, 2: incl_inj, 3: symG, 4: transG
    # Bound: 5:h1, 6:h2, 7:p, 8:pair_ant, 9:h3, 10:ι(h3)=mu(p), 11:h4, 12:ι(h4)=mu(p)
    b = _CertBuilder()
    h_cm = _hyp!(b, 1); h_inj = _hyp!(b, 2); h_symG = _hyp!(b, 3); h_transG = _hyp!(b, 4)
    h_ant = _hyp!(b, 8)
    ex_h3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_cm, h1_p), h2_p), p_p), h_ant)
    ih3_mup = _hyp!(b, 10)
    ih4_mup = _hyp!(b, 12)

    ih4_ih3 = _eq_chain!(b, h_transG, h_symG, [(ih4, mup, ih4_mup), (mup, ih3, :sym, ih3_mup)])
    h4_h3 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_inj, h4_p), h3_w), ih4_ih3)

    uimp_n = _imp_intro!(b, f_uimp.antecedent, h4_h3)
    fh4_n  = _forall_intro!(b, f_h4, h4_p, uimp_n)
    conj_n = _and_intro!(b, ih3_mup, fh4_n)
    ex_res = _exists_intro!(b, f_ex, h3_w, conj_n)
    el_h3  = _exists_elim!(b, ex_h3, h3_w, ex_res)
    imp_n  = _imp_intro!(b, f_imp.antecedent, el_h3)
    fp_n   = _forall_intro!(b, f_p, p_p, imp_n)
    fh2_n  = _forall_intro!(b, f_h2, h2_p, fp_n)
    fh1_n  = _forall_intro!(b, target, h1_p, fh2_n)

    cert = _finish(b, fh1_n)
    prems = (
        _premise_for(sg.closed_mul),
        _premise_for(sg.inclusion_injective),
        AdmissionAssumptionPremise(algebra_carrier(G).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(G).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
