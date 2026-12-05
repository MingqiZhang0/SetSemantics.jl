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
    _verify_carrier_in_theory(theory, algebra_carrier(G), "Subgroup parent carrier")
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
