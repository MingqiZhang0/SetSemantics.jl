# Stage ALG2: First True Abstract Algebra Theorem — Identity Uniqueness on a Magma.
#
# Theorem: In any Magma (S, μ) (NO associativity required!):
#   ∀e1∈S, ∀e2∈S,
#     (∀p∈P, p1(p) =_S e1 ⇒ μ(p) =_S p2(p)) ⇒
#     (∀p∈P, p2(p) =_S e2 ⇒ μ(p) =_S p1(p)) ⇒
#     e1 =_S e2
#
# Proof uses ONLY:
#   - product presentation existence (`pair_exists`)
#   - left identity hypothesis for e1
#   - right identity hypothesis for e2
#   - carrier setoid symmetry and transitivity
# Zero associativity! Zero hidden assumptions! 100% KernelChecked!

function identity_uniqueness_formula(m::Magma)
    S = m.carrier.symbol
    op = m.op
    return forall_in(S, e1 ->
        forall_in(S, e2 ->
            implies_formula(
                left_identity_formula(op, e1),
                implies_formula(
                    right_identity_formula(op, e2),
                    element_equality_formula(S, e1, e2)
                )
            )
        )
    )
end

"""
    prove_identity_uniqueness(theory::TheorySnapshot, m::Magma; key, name)
        -> (TheorySnapshot, Theorem)

Construct and kernel-check the true identity uniqueness theorem on `Magma` `m`.
"""
function prove_identity_uniqueness(theory::TheorySnapshot, m::Magma;
        key::String = "$(m.carrier.decl.semantic_key).identity_uniqueness",
        name::String = "Uniqueness of left and right identity in Magma")
    S = m.carrier.symbol
    P = m.op.presentation.product_carrier.symbol
    p1 = m.op.presentation.proj1_sym
    p2 = m.op.presentation.proj2_sym
    mu = m.op.op_sym

    target = identity_uniqueness_formula(m)

    e1_p = ParameterTerm("$(key).e1", ObjectKind)
    e2_p = ParameterTerm("$(key).e2", ObjectKind)
    p_w  = ParameterTerm("$(key).p",  ObjectKind)

    ctx_e = FormationContext(membership_formula(e1_p, S), membership_formula(e2_p, S))
    ctx_p = FormationContext(membership_formula(e1_p, S), membership_formula(e2_p, S), membership_formula(p_w, P))

    hyp_left  = left_identity_formula(m.op, e1_p; formation_context=ctx_e)
    hyp_right = right_identity_formula(m.op, e2_p; formation_context=ctx_e)

    inner_e2 = substitute_bound(target.body, e1_p)

    p1_p = apply_term(p1, p_w; context=ctx_p)
    p2_p = apply_term(p2, p_w; context=ctx_p)
    mu_p = apply_term(mu, p_w; context=ctx_p)

    # Premises:
    # 1: pair_exists
    # 2: S.sym
    # 3: S.trans
    # Inside forall e1, forall e2, imp hyp_left, imp hyp_right:
    #   4: e1 in S
    #   5: e2 in S
    #   6: hyp_left  (forall p in P, p1(p) =_S e1 -> mu(p) =_S p2(p))
    #   7: hyp_right (forall p in P, p2(p) =_S e2 -> mu(p) =_S p1(p))
    # Inside exists_elim for p_w in P:
    #   8: p_w in P
    #   9: p1(p_w) =_S e1 ∧ p2(p_w) =_S e2
    b = _CertBuilder()
    h_ex    = _hyp!(b, 1)
    h_sym   = _hyp!(b, 2)
    h_trans = _hyp!(b, 3)
    h_left  = _hyp!(b, 6)
    h_right = _hyp!(b, 7)

    # Specialize pair_exists to e1_p, e2_p
    ex1 = _forall_elim!(b, h_ex, e1_p)
    ex2 = _forall_elim!(b, ex1, e2_p) # ∃p∈P, p1(p)=_S e1 ∧ p2(p)=_S e2

    # Body of exists_elim (hypothesis 9 is p1(p_w)=_S e1 ∧ p2(p_w)=_S e2)
    h_pair = _hyp!(b, 9)
    eq_p1_e1 = _and_l!(b, h_pair) # p1(p_w) =_S e1
    eq_p2_e2 = _and_r!(b, h_pair) # p2(p_w) =_S e2

    # From h_left(p_w) and p1(p_w) =_S e1: mu(p_w) =_S p2(p_w)
    l_p = _forall_elim!(b, h_left, p_w)
    eq_mu_p2 = _imp_elim!(b, l_p, eq_p1_e1)
    # Transitivity: mu(p_w) =_S e2
    eq_mu_e2 = _eq_trans!(b, h_trans, mu_p, p2_p, e2_p, eq_mu_p2, eq_p2_e2)

    # From h_right(p_w) and p2(p_w) =_S e2: mu(p_w) =_S p1(p_w)
    r_p = _forall_elim!(b, h_right, p_w)
    eq_mu_p1 = _imp_elim!(b, r_p, eq_p2_e2)
    # Transitivity: mu(p_w) =_S e1
    eq_mu_e1 = _eq_trans!(b, h_trans, mu_p, p1_p, e1_p, eq_mu_p1, eq_p1_e1)

    # Symmetry: e1 =_S mu(p_w)
    eq_e1_mu = _eq_sym!(b, h_sym, mu_p, e1_p, eq_mu_e1)

    # Transitivity: e1 =_S e2
    eq_e1_e2 = _eq_trans!(b, h_trans, e1_p, mu_p, e2_p, eq_e1_mu, eq_mu_e2)

    # Discharge exists p_w, hyp_right, hyp_left, e2, e1
    elim_p = _exists_elim!(b, ex2, p_w, eq_e1_e2)
    imp_r  = _imp_intro!(b, hyp_right, elim_p)
    imp_l  = _imp_intro!(b, hyp_left, imp_r)
    fa_e2  = _forall_intro!(b, inner_e2, e2_p, imp_l)
    fa_e1  = _forall_intro!(b, target, e1_p, fa_e2)

    cert = _finish(b, fa_e1)
    prems = (
        TopLevelAxiomPremise(declaration_ref(m.op.presentation.pair_exists)),
        AdmissionAssumptionPremise(m.carrier.sym_ref),
        AdmissionAssumptionPremise(m.carrier.trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
