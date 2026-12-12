# Algebra Phase 3B — Formal KernelChecked Localization & Prime-Complement Theorems
# and ST0+ST1 Formal Carrier Construction Bridge.
#
# All `prove_*` functions emit proof certificates verified by `SetSemantics.checked_proof`
# (`VerificationClass = KernelChecked`), without altering `_KERNEL_MAX_WORK` or any
# SetSemantics trust-boundary rule.

# ---------------------------------------------------------------------------
# 1. General Localization Equivalence Relation Formula (Purely Multiplicative)
# ---------------------------------------------------------------------------

"""
    localization_equiv_formula(cr::CommutativeRing, s_inc::SubcarrierInclusion,
        a::FormalTerm, s::FormalTerm, b::FormalTerm, t::FormalTerm; context)

Formal general localization relation `(a, s) ~ (b, t)` over a `CommutativeRing` `cr`
and multiplicative subset carrier `s_inc : S ↪ R`:
    ∃u ∈ S, ∀p₁, p₂, q₁, q₂ ∈ P,
      (m₁(p₁)=a ∧ m₂(p₁)=ι_S(t) ∧ m₁(p₂)=b ∧ m₂(p₂)=ι_S(s) ∧
       m₁(q₁)=ι_S(u) ∧ m₂(q₁)=mul(p₁) ∧ m₁(q₂)=ι_S(u) ∧ m₂(q₂)=mul(p₂))
      ⇒ mul(q₁) =_R mul(q₂)
"""
function localization_equiv_formula(
        cr::CommutativeRing,
        s_inc::SubcarrierInclusion,
        a::FormalTerm, s::FormalTerm,
        b::FormalTerm, t::FormalTerm;
        context::FormationContext = FormationContext())
    R_sym = algebra_carrier(cr).symbol
    S_sym = s_inc.sub_carrier.symbol
    inc_sym = s_inc.inclusion_op.op_sym
    mul_op = multiplicative_operation(cr)
    P_sym = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym

    return exists_in(S_sym; context=context) do u, ctx_u
        forall_in(P_sym; context=ctx_u) do p1, ctx1
            forall_in(P_sym; context=ctx1) do p2, ctx2
                forall_in(P_sym; context=ctx2) do q1, ctx3
                    forall_in(P_sym; context=ctx3) do q2, ctx4
                        iu = apply_term(inc_sym, u; context=ctx4)
                        is_t = apply_term(inc_sym, t; context=ctx4)
                        is_s = apply_term(inc_sym, s; context=ctx4)
                        mp1 = apply_term(mul, p1; context=ctx4)
                        mp2 = apply_term(mul, p2; context=ctx4)
                        c_p1 = and_formula(
                            element_equality_formula(R_sym, apply_term(m1, p1; context=ctx4), a; formation_context=ctx4),
                            element_equality_formula(R_sym, apply_term(m2, p1; context=ctx4), is_t; formation_context=ctx4))
                        c_p2 = and_formula(
                            element_equality_formula(R_sym, apply_term(m1, p2; context=ctx4), b; formation_context=ctx4),
                            element_equality_formula(R_sym, apply_term(m2, p2; context=ctx4), is_s; formation_context=ctx4))
                        c_q1 = and_formula(
                            element_equality_formula(R_sym, apply_term(m1, q1; context=ctx4), iu; formation_context=ctx4),
                            element_equality_formula(R_sym, apply_term(m2, q1; context=ctx4), mp1; formation_context=ctx4))
                        c_q2 = and_formula(
                            element_equality_formula(R_sym, apply_term(m1, q2; context=ctx4), iu; formation_context=ctx4),
                            element_equality_formula(R_sym, apply_term(m2, q2; context=ctx4), mp2; formation_context=ctx4))
                        ant = and_formula(and_formula(c_p1, c_p2), and_formula(c_q1, c_q2))
                        con = element_equality_formula(R_sym,
                            apply_term(mul, q1; context=ctx4),
                            apply_term(mul, q2; context=ctx4); formation_context=ctx4)
                        implies_formula(ant, con)
                    end
                end
            end
        end
    end
end

"""
    localization_equiv_reflexive_formula(cr::CommutativeRing, s_inc::SubcarrierInclusion)

Formula (L2): `∀a ∈ R, ∀s ∈ S, LocEq(a, s, a, s)`.
"""
function localization_equiv_reflexive_formula(cr::CommutativeRing, s_inc::SubcarrierInclusion)
    R_sym = algebra_carrier(cr).symbol
    S_sym = s_inc.sub_carrier.symbol
    return forall_in(R_sym) do a, ctx_a
        forall_in(S_sym; context=ctx_a) do s, ctx_as
            localization_equiv_formula(cr, s_inc, a, s, a, s; context=ctx_as)
        end
    end
end

"""
    prove_localization_equiv_reflexive(theory::TheorySnapshot, cr::CommutativeRing,
        s_inc::SubcarrierInclusion; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof (L2) of reflexivity of the general localization relation:
`∀a ∈ R, ∀s ∈ S, (a, s) ~ (a, s)`, witnessed by `u = s ∈ S` using product uniqueness
and operation respectfulness (never assuming cancellation!).
"""
function prove_localization_equiv_reflexive(
        theory::TheorySnapshot,
        cr::CommutativeRing,
        s_inc::SubcarrierInclusion;
        key::String = "$(operation_key(multiplicative_operation(cr))).loc_equiv_refl",
        name::String = "General localization equivalence relation is reflexive (L2)")
    R_car = algebra_carrier(cr)
    R_sym = R_car.symbol
    S_sym = s_inc.sub_carrier.symbol
    inc_sym = s_inc.inclusion_op.op_sym
    mul_op = multiplicative_operation(cr)
    P_sym = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym

    target = localization_equiv_reflexive_formula(cr, s_inc)
    prems = (
        AdmissionAssumptionPremise(R_car.sym_ref),
        AdmissionAssumptionPremise(R_car.trans_ref),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_unique)),
        AdmissionAssumptionPremise(mul_op.op_resp_ref),
    )

    bt = _CertBuilder()
    av = ParameterTerm("lr_a", ObjectKind)
    sv = ParameterTerm("lr_s", ObjectKind)
    p1v = ParameterTerm("lr_p1", ObjectKind)
    p2v = ParameterTerm("lr_p2", ObjectKind)
    q1v = ParameterTerm("lr_q1", ObjectKind)
    q2v = ParameterTerm("lr_q2", ObjectKind)

    ctx_as = FormationContext(membership_formula(av, R_sym), membership_formula(sv, S_sym))
    ctx_all = FormationContext(
        membership_formula(av, R_sym), membership_formula(sv, S_sym),
        membership_formula(p1v, P_sym), membership_formula(p2v, P_sym),
        membership_formula(q1v, P_sym), membership_formula(q2v, P_sym))

    # prems: 1=sym, 2=trans, 3=pair_unique, 4=mul_resp
    # hyps: 5=a∈R, 6=s∈S, 7=p1∈P, 8=p2∈P, 9=q1∈P, 10=q2∈P, 11=ant
    is_s = apply_term(inc_sym, sv; context=ctx_all)
    m1_p1 = apply_term(m1, p1v; context=ctx_all); m2_p1 = apply_term(m2, p1v; context=ctx_all)
    m1_p2 = apply_term(m1, p2v; context=ctx_all); m2_p2 = apply_term(m2, p2v; context=ctx_all)
    m1_q1 = apply_term(m1, q1v; context=ctx_all); m2_q1 = apply_term(m2, q1v; context=ctx_all)
    m1_q2 = apply_term(m1, q2v; context=ctx_all); m2_q2 = apply_term(m2, q2v; context=ctx_all)
    mp1 = apply_term(mul, p1v; context=ctx_all); mp2 = apply_term(mul, p2v; context=ctx_all)

    h_ant = _hyp!(bt, 11)
    h_p12 = _and_l!(bt, h_ant); h_q12 = _and_r!(bt, h_ant)
    h_p1 = _and_l!(bt, h_p12); h_p2 = _and_r!(bt, h_p12)
    h_q1 = _and_l!(bt, h_q12); h_q2 = _and_r!(bt, h_q12)

    # m1(p1) = a = m1(p2) and m2(p1) = ι(s) = m2(p2) => mul(p1) = mul(p2)
    h_m1p = _eq_trans!(bt, _hyp!(bt, 2), m1_p1, av, m1_p2,
        _and_l!(bt, h_p1), _eq_sym!(bt, _hyp!(bt, 1), m1_p2, av, _and_l!(bt, h_p2)))
    h_m2p = _eq_trans!(bt, _hyp!(bt, 2), m2_p1, is_s, m2_p2,
        _and_r!(bt, h_p1), _eq_sym!(bt, _hyp!(bt, 1), m2_p2, is_s, _and_r!(bt, h_p2)))
    h_mp1_mp2 = _op_congruence!(bt, _hyp!(bt, 3), _hyp!(bt, 4), p1v, p2v, h_m1p, h_m2p)

    # m1(q1) = ι(s) = m1(q2) and m2(q1) = mul(p1) = mul(p2) = m2(q2) => mul(q1) = mul(q2)
    h_m1q = _eq_trans!(bt, _hyp!(bt, 2), m1_q1, is_s, m1_q2,
        _and_l!(bt, h_q1), _eq_sym!(bt, _hyp!(bt, 1), m1_q2, is_s, _and_l!(bt, h_q2)))
    h_m2q_mp2 = _eq_trans!(bt, _hyp!(bt, 2), m2_q1, mp1, mp2, _and_r!(bt, h_q1), h_mp1_mp2)
    h_m2q = _eq_trans!(bt, _hyp!(bt, 2), m2_q1, mp2, m2_q2,
        h_m2q_mp2, _eq_sym!(bt, _hyp!(bt, 1), m2_q2, mp2, _and_r!(bt, h_q2)))
    h_mq1_mq2 = _op_congruence!(bt, _hyp!(bt, 3), _hyp!(bt, 4), q1v, q2v, h_m1q, h_m2q)

    # Reconstruct antecedent formula for ImplicationIntroNode
    fa_a = target
    fa_s = substitute_bound(fa_a.body, av)
    ex_u = substitute_bound(fa_s.body, sv)
    fa_p1 = substitute_bound(ex_u.body, sv)
    fa_p2 = substitute_bound(fa_p1.body, p1v)
    fa_q1 = substitute_bound(fa_p2.body, p2v)
    fa_q2 = substitute_bound(fa_q1.body, q1v)
    imp_f = substitute_bound(fa_q2.body, q2v)

    body = _imp_intro!(bt, imp_f.antecedent, h_mq1_mq2)
    node = _forall_intro!(bt, fa_a, av,
        _forall_intro!(bt, fa_s, sv,
            _exists_intro!(bt, ex_u, sv,
                _forall_intro!(bt, fa_p1, p1v,
                    _forall_intro!(bt, fa_p2, p2v,
                        _forall_intro!(bt, fa_q1, q1v,
                            _forall_intro!(bt, fa_q2, q2v, body)))))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    localization_equiv_symmetric_formula(cr::CommutativeRing, s_inc::SubcarrierInclusion)

Formula (L3): `∀a, b ∈ R, ∀s, t ∈ S, LocEq(a, s, b, t) ⇒ LocEq(b, t, a, s)`.
"""
function localization_equiv_symmetric_formula(cr::CommutativeRing, s_inc::SubcarrierInclusion)
    R_sym = algebra_carrier(cr).symbol
    S_sym = s_inc.sub_carrier.symbol
    return forall_in(R_sym) do a, ctx_a
        forall_in(R_sym; context=ctx_a) do b, ctx_ab
            forall_in(S_sym; context=ctx_ab) do s, ctx_abs
                forall_in(S_sym; context=ctx_abs) do t, ctx_abst
                    implies_formula(
                        localization_equiv_formula(cr, s_inc, a, s, b, t; context=ctx_abst),
                        localization_equiv_formula(cr, s_inc, b, t, a, s; context=ctx_abst))
                end
            end
        end
    end
end

"""
    prove_localization_equiv_symmetric(theory::TheorySnapshot, cr::CommutativeRing,
        s_inc::SubcarrierInclusion; key, name) -> (TheorySnapshot, Theorem)

KernelChecked proof (L3) of symmetry of the general localization relation:
`∀a, b ∈ R, ∀s, t ∈ S, (a, s) ~ (b, t) ⇒ (b, t) ~ (a, s)`, reusing the exact witness
`u ∈ S` and swapping `(p₁, p₂)` and `(q₁, q₂)` with setoid equality symmetry.
"""
function prove_localization_equiv_symmetric(
        theory::TheorySnapshot,
        cr::CommutativeRing,
        s_inc::SubcarrierInclusion;
        key::String = "$(operation_key(multiplicative_operation(cr))).loc_equiv_sym",
        name::String = "General localization equivalence relation is symmetric (L3)")
    R_car = algebra_carrier(cr)
    R_sym = R_car.symbol
    S_sym = s_inc.sub_carrier.symbol
    mul_op = multiplicative_operation(cr)
    P_sym = mul_op.presentation.product_carrier.symbol
    mul = mul_op.op_sym

    target = localization_equiv_symmetric_formula(cr, s_inc)
    prems = (
        AdmissionAssumptionPremise(R_car.sym_ref),
    )

    bt = _CertBuilder()
    av = ParameterTerm("ls_a", ObjectKind)
    bv = ParameterTerm("ls_b", ObjectKind)
    sv = ParameterTerm("ls_s", ObjectKind)
    tv = ParameterTerm("ls_t", ObjectKind)
    uv = ParameterTerm("ls_u", ObjectKind)
    p1v = ParameterTerm("ls_p1", ObjectKind)
    p2v = ParameterTerm("ls_p2", ObjectKind)
    q1v = ParameterTerm("ls_q1", ObjectKind)
    q2v = ParameterTerm("ls_q2", ObjectKind)

    ctx_q = FormationContext(
        membership_formula(av, R_sym), membership_formula(bv, R_sym),
        membership_formula(sv, S_sym), membership_formula(tv, S_sym),
        membership_formula(uv, S_sym),
        membership_formula(p1v, P_sym), membership_formula(p2v, P_sym),
        membership_formula(q1v, P_sym), membership_formula(q2v, P_sym))

    # prems: 1=sym
    # hyps: 2=a∈R, 3=b∈R, 4=s∈S, 5=t∈S, 6=LocEq(a,s,b,t)
    # ExistsElim(u): 7=u∈S, 8=∀p1,p2,q1,q2... (for a,s,b,t with u)
    # ForAllIntro(p1,p2,q1,q2): 9=p1∈P, 10=p2∈P, 11=q1∈P, 12=q2∈P
    # ImpIntro(ant_rev): 13=ant_rev = (c_p1_rev ∧ c_p2_rev) ∧ (c_q1_rev ∧ c_q2_rev)
    h_ant_rev = _hyp!(bt, 13)
    h_p12 = _and_l!(bt, h_ant_rev); h_q12 = _and_r!(bt, h_ant_rev)
    # Swap p1 <-> p2 and q1 <-> q2 to feed into hyp 8!
    h_ant_swapped = _and_intro!(bt,
        _and_intro!(bt, _and_r!(bt, h_p12), _and_l!(bt, h_p12)),
        _and_intro!(bt, _and_r!(bt, h_q12), _and_l!(bt, h_q12)))

    # Instantiate hyp 8 at (p2v, p1v, q2v, q1v) => mul(q2) = mul(q1)
    h_inst = _forall_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 8), p2v), p1v), q2v), q1v)
    h_mq2_mq1 = _imp_elim!(bt, h_inst, h_ant_swapped)
    h_mq1_mq2 = _eq_sym!(bt, _hyp!(bt, 1),
        apply_term(mul, q2v; context=ctx_q),
        apply_term(mul, q1v; context=ctx_q),
        h_mq2_mq1)

    fa_a = target
    fa_b = substitute_bound(fa_a.body, av)
    fa_s = substitute_bound(fa_b.body, bv)
    fa_t = substitute_bound(fa_s.body, sv)
    imp_main = substitute_bound(fa_t.body, tv)
    ex_con = imp_main.consequent
    fa_p1 = substitute_bound(ex_con.body, uv)
    fa_p2 = substitute_bound(fa_p1.body, p1v)
    fa_q1 = substitute_bound(fa_p2.body, p2v)
    fa_q2 = substitute_bound(fa_q1.body, q1v)
    imp_inner = substitute_bound(fa_q2.body, q2v)

    inner = _imp_intro!(bt, imp_inner.antecedent, h_mq1_mq2)
    ex_body = _exists_intro!(bt, ex_con, uv,
        _forall_intro!(bt, fa_p1, p1v,
            _forall_intro!(bt, fa_p2, p2v,
                _forall_intro!(bt, fa_q1, q1v,
                    _forall_intro!(bt, fa_q2, q2v, inner)))))
    ex_elim = _exists_elim!(bt, _hyp!(bt, 6), uv, ex_body)

    node = _forall_intro!(bt, fa_a, av,
        _forall_intro!(bt, fa_b, bv,
            _forall_intro!(bt, fa_s, sv,
                _forall_intro!(bt, fa_t, tv,
                    _imp_intro!(bt, imp_main.antecedent, ex_elim)))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

# ---------------------------------------------------------------------------
# 2. Prime Ideal Complement Multiplicative Closure (L11, KernelChecked!)
# ---------------------------------------------------------------------------

function _in_subcarrier_formula(R_sym::FormalTerm, inc::SubcarrierInclusion, x::FormalTerm; context::FormationContext)
    I_sym = inc.sub_carrier.symbol
    inc_sym = inc.inclusion_op.op_sym
    return exists_in(I_sym; context=context) do i, ctx_i
        element_equality_formula(R_sym, apply_term(inc_sym, i; context=ctx_i), x; formation_context=ctx_i)
    end
end

"""
    disjunctive_prime_ideal_formula(cr::CommutativeRing, ideal_inc::SubcarrierInclusion)

Disjunctive primality axiom for a formal ideal subcarrier `I ↪ R`:
    ∀p ∈ P_mul, (mul(p) ∈ I) ⇒ (m₁(p) ∈ I ∨ m₂(p) ∈ I)
"""
function disjunctive_prime_ideal_formula(cr::CommutativeRing, ideal_inc::SubcarrierInclusion)
    R_sym = algebra_carrier(cr).symbol
    mul_op = multiplicative_operation(cr)
    P_sym = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    return forall_in(P_sym) do p, ctx_p
        implies_formula(
            _in_subcarrier_formula(R_sym, ideal_inc, apply_term(mul, p; context=ctx_p); context=ctx_p),
            or_formula(
                _in_subcarrier_formula(R_sym, ideal_inc, apply_term(m1, p; context=ctx_p); context=ctx_p),
                _in_subcarrier_formula(R_sym, ideal_inc, apply_term(m2, p; context=ctx_p); context=ctx_p)))
    end
end

"""
    prime_complement_mul_closed_formula(cr::CommutativeRing, ideal_inc::SubcarrierInclusion)

Formula (L11): Complement of a prime ideal is multiplicatively closed:
    ∀p ∈ P_mul, (¬(m₁(p) ∈ I) ∧ ¬(m₂(p) ∈ I)) ⇒ ¬(mul(p) ∈ I)
"""
function prime_complement_mul_closed_formula(cr::CommutativeRing, ideal_inc::SubcarrierInclusion)
    R_sym = algebra_carrier(cr).symbol
    mul_op = multiplicative_operation(cr)
    P_sym = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    neg(f) = implies_formula(f, BottomFormula())
    return forall_in(P_sym) do p, ctx_p
        implies_formula(
            and_formula(
                neg(_in_subcarrier_formula(R_sym, ideal_inc, apply_term(m1, p; context=ctx_p); context=ctx_p)),
                neg(_in_subcarrier_formula(R_sym, ideal_inc, apply_term(m2, p; context=ctx_p); context=ctx_p))),
            neg(_in_subcarrier_formula(R_sym, ideal_inc, apply_term(mul, p; context=ctx_p); context=ctx_p)))
    end
end

"""
    prove_prime_complement_mul_closed(theory::TheorySnapshot, cr::CommutativeRing,
        ideal_inc::SubcarrierInclusion, prime_ev::Union{Axiom, Theorem}; key, name)
        -> (TheorySnapshot, Theorem)

Constructive `KernelChecked` proof (L11) that the complement `R \\ P` of any prime ideal
(satisfying disjunctive primality) is closed under multiplication:
`∀p ∈ P_mul, (¬(m₁(p) ∈ P) ∧ ¬(m₂(p) ∈ P)) ⇒ ¬(mul(p) ∈ P)`.
Purely intuitionistic (uses only `OrElimNode`, `ImplicationElimNode`, `ImplicationIntroNode`).
"""
function prove_prime_complement_mul_closed(
        theory::TheorySnapshot,
        cr::CommutativeRing,
        ideal_inc::SubcarrierInclusion,
        prime_ev::Union{Axiom, Theorem};
        key::String = "$(operation_key(multiplicative_operation(cr))).prime_complement_mul_closed",
        name::String = "Prime ideal complement R\\P is closed under multiplication (L11)")
    target = prime_complement_mul_closed_formula(cr, ideal_inc)
    prems = (_premise_for(prime_ev),)

    bt = _CertBuilder()
    pv = ParameterTerm("pc_p", ObjectKind)
    fa_p = target
    imp_outer = substitute_bound(fa_p.body, pv)
    imp_inner = imp_outer.consequent

    # prems: 1=prime_ev
    # hyps: 2=p∈P_mul, 3=(¬(m1(p)∈I) ∧ ¬(m2(p)∈I)), 4=(mul(p)∈I)
    # From 1(p) and 4: (m1(p)∈I ∨ m2(p)∈I)
    h_disj = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 1), pv), _hyp!(bt, 4))
    # OrElimNode: left branch adds hyp 5 = m1(p)∈I, right branch adds hyp 5 = m2(p)∈I
    h_bot_l = _imp_elim!(bt, _and_l!(bt, _hyp!(bt, 3)), _hyp!(bt, 5))
    h_bot_r = _imp_elim!(bt, _and_r!(bt, _hyp!(bt, 3)), _hyp!(bt, 5))
    h_bot = _emit!(bt, OrElimNode(h_disj, h_bot_l, h_bot_r))

    node = _forall_intro!(bt, fa_p, pv,
        _imp_intro!(bt, imp_outer.antecedent,
            _imp_intro!(bt, imp_inner.antecedent, h_bot)))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

# ---------------------------------------------------------------------------
# 3. Formal ST0 + ST1 Localization Product Carrier Bridge (R × S)
# ---------------------------------------------------------------------------

"""
    construct_formal_localization_product_carrier(theory::TheorySnapshot,
        cr::CommutativeRing, s_inc::SubcarrierInclusion; key, name)

Construct the formal Cartesian product carrier `R × S` for localization `S⁻¹R` by
composing ST1 `construct_cartesian_product_carrier` with the ring carrier `R` and a
formal multiplicative subset carrier `S ↪ R` (e.g., an ST0 bounded-separation carrier
such as `R×` from `construct_formal_unit_carrier`).
Returns `(theory, prod_carrier, proj1, proj2, product_presentation)`.
"""
function construct_formal_localization_product_carrier(
        theory::TheorySnapshot,
        cr::CommutativeRing,
        s_inc::SubcarrierInclusion;
        key::String = "$(algebra_carrier(cr).decl.semantic_key).loc_prod",
        name::String = "Localization fraction carrier R × S")
    R_car = algebra_carrier(cr)
    S_car = s_inc.sub_carrier
    return construct_cartesian_product_carrier(theory, R_car, S_car, key, name)
end
