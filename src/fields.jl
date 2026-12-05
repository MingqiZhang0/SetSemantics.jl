# Stage P2A-F: Constructive IntegralDomain, DivisionRing & Field Contracts.
#
# Mathematical & Constructive Logic Conventions (explicitly recorded):
#   - SetSemantics uses intuitionistic first-order logic without default Excluded Middle.
#   - Inequality `a ≠ b` is defined strictly as `not_formula(element_equality_formula(S, a, b))`
#     (i.e. `a =_S b ⇒ ⊥`), NOT Julia `!=`.
#   - Non-triviality of a UnitalRing is `¬(∀x∈R, 0(x) =_R 1(x))`.
#   - No-zero-divisors forms are explicitly distinguished:
#       1. Disjunctive:   `ab = 0 ⇒ a = 0 ∨ b = 0` (`no_zero_divisors_disjunctive_formula`)
#       2. Negated:       `a ≠ 0 ∧ b ≠ 0 ⇒ ab ≠ 0` (`no_zero_divisors_negated_formula`)
#       3. Cancellation:  `a ≠ 0 ∧ ab = ac ⇒ b = c` (`nonzero_left_cancellation_formula`)
#     In constructive logic, (1) ⇒ (2) is provable, but (2) ⇒ (1) is NOT provable without EM.
#     `IntegralDomain` explicitly records which contract it uses (`no_zero_divisors_disjunctive_formula`).
#   - Multiplicative inverses in `DivisionRing` / `Field` are expressed as conditional existence
#     for nonzero elements (`∀a∈R, a ≠ 0 ⇒ ∃b∈R, ab = 1 ∧ ba = 1`), avoiding Axiom of Choice
#     and avoiding ad-hoc `inv(0) = 0` totalization.

"""
    nontrivial_ring_formula(UR::UnitalRing)

Formula: `¬(∀x∈R, 0(x) =_R 1(x))` (excludes the zero ring).
"""
function nontrivial_ring_formula(UR::UnitalRing)
    R = algebra_carrier(UR).symbol
    z = zero_sym(UR); o = one_sym(UR)
    return not_formula(forall_in(R, x -> element_equality_formula(R, apply_term(z, x), apply_term(o, x))))
end

"""
    no_zero_divisors_disjunctive_formula(R::Ring)

Constructive disjunctive form: `∀p∈P_·, mul(p) =_R 0(m1(p)) ⇒ (m1(p) =_R 0(m1(p)) ∨ m2(p) =_R 0(m2(p)))`.
"""
function no_zero_divisors_disjunctive_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(R)
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(S, apply_term(mul, p), apply_term(z, apply_term(m1, p))),
            or_formula(
                element_equality_formula(S, apply_term(m1, p), apply_term(z, apply_term(m1, p))),
                element_equality_formula(S, apply_term(m2, p), apply_term(z, apply_term(m2, p)))
            )
        )
    )
end

"""
    no_zero_divisors_negated_formula(R::Ring)

Negated form: `∀p∈P_·, (¬(m1(p) =_R 0(m1(p))) ∧ ¬(m2(p) =_R 0(m2(p)))) ⇒ ¬(mul(p) =_R 0(m1(p)))`.
Strictly weaker than `no_zero_divisors_disjunctive_formula` in intuitionistic logic.
"""
function no_zero_divisors_negated_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(R)
    return forall_in(P, p ->
        implies_formula(
            and_formula(
                not_formula(element_equality_formula(S, apply_term(m1, p), apply_term(z, apply_term(m1, p)))),
                not_formula(element_equality_formula(S, apply_term(m2, p), apply_term(z, apply_term(m2, p))))
            ),
            not_formula(element_equality_formula(S, apply_term(mul, p), apply_term(z, apply_term(m1, p))))
        )
    )
end

"""
    nonzero_left_cancellation_formula(R::Ring)

Formula: `∀p,q∈P_·, (¬(m1(p) =_R 0(m1(p))) ∧ (m1(p) =_R m1(q) ∧ mul(p) =_R mul(q))) ⇒ m2(p) =_R m2(q)`.
"""
function nonzero_left_cancellation_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(R)
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    not_formula(element_equality_formula(S, apply_term(m1, p), apply_term(z, apply_term(m1, p)))),
                    and_formula(
                        element_equality_formula(S, apply_term(m1, p), apply_term(m1, q)),
                        element_equality_formula(S, apply_term(mul, p), apply_term(mul, q))
                    )
                ),
                element_equality_formula(S, apply_term(m2, p), apply_term(m2, q))
            )
        )
    )
end

"""
    nonzero_multiplicative_inverse_formula(UR::UnitalRing)

Conditional existence of two-sided multiplicative inverses for nonzero elements:
`∀a∈R, ¬(a =_R 0(a)) ⇒ ∃b∈R, ∀p,q∈P_·, ((m1(p)=a ∧ m2(p)=b) ⇒ mul(p)=1(a)) ∧ ((m1(q)=b ∧ m2(q)=a) ⇒ mul(q)=1(a))`.
"""
function nonzero_multiplicative_inverse_formula(UR::UnitalRing)
    mul_op = multiplicative_operation(UR)
    S = algebra_carrier(UR).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(UR); o = one_sym(UR)
    return forall_in(S, a ->
        implies_formula(
            not_formula(element_equality_formula(S, a, apply_term(z, a))),
            exists_in(S, b ->
                forall_in(P, p ->
                    forall_in(P, q ->
                        and_formula(
                            implies_formula(
                                and_formula(
                                    element_equality_formula(S, apply_term(m1, p), a),
                                    element_equality_formula(S, apply_term(m2, p), b)
                                ),
                                element_equality_formula(S, apply_term(mul, p), apply_term(o, a))
                            ),
                            implies_formula(
                                and_formula(
                                    element_equality_formula(S, apply_term(m1, q), b),
                                    element_equality_formula(S, apply_term(m2, q), a)
                                ),
                                element_equality_formula(S, apply_term(mul, q), apply_term(o, a))
                            )
                        )
                    )
                )
            )
        )
    )
end

# ---------------------------------------------------------------------------
# Qualified Structures: IntegralDomain, DivisionRing, Field
# ---------------------------------------------------------------------------

struct IntegralDomain
    commutative_ring::CommutativeRing
    nontrivial::AlgebraicEvidence
    no_zero_divisors::AlgebraicEvidence

    function IntegralDomain(::_AlgebraToken, commutative_ring::CommutativeRing,
            nontrivial::AlgebraicEvidence, no_zero_divisors::AlgebraicEvidence)
        return new(commutative_ring, nontrivial, no_zero_divisors)
    end
end

function integral_domain(theory::TheorySnapshot, cr::CommutativeRing,
        nontriv::AlgebraicEvidence, nzd::AlgebraicEvidence)
    _verify_commutative_ring_in_theory(theory, cr, "IntegralDomain")
    _verify_evidence(theory, nontriv, nontrivial_ring_formula(cr.unital_ring), "IntegralDomain non-triviality")
    _verify_evidence(theory, nzd, no_zero_divisors_disjunctive_formula(cr.unital_ring.ring), "IntegralDomain no zero divisors")
    return IntegralDomain(_AlgebraToken(), cr, nontriv, nzd)
end

function declare_integral_domain(theory::TheorySnapshot, cr::CommutativeRing, prefix::String, name::String)
    _verify_commutative_ring_in_theory(theory, cr, "declare_integral_domain")
    t1, nt = declare_axiom(theory, "$(prefix).nontrivial", "$(name) non-triviality (0 ≠ 1)", nontrivial_ring_formula(cr.unital_ring))
    t2, nzd = declare_axiom(t1, "$(prefix).no_zero_divisors", "$(name) no zero divisors", no_zero_divisors_disjunctive_formula(cr.unital_ring.ring))
    return t2, integral_domain(t2, cr, nt, nzd)
end

struct DivisionRing
    unital_ring::UnitalRing
    nontrivial::AlgebraicEvidence
    nonzero_inverses::AlgebraicEvidence

    function DivisionRing(::_AlgebraToken, unital_ring::UnitalRing,
            nontrivial::AlgebraicEvidence, nonzero_inverses::AlgebraicEvidence)
        return new(unital_ring, nontrivial, nonzero_inverses)
    end
end

function division_ring(theory::TheorySnapshot, ur::UnitalRing,
        nontriv::AlgebraicEvidence, nz_inv::AlgebraicEvidence)
    _verify_unital_ring_in_theory(theory, ur, "DivisionRing")
    _verify_evidence(theory, nontriv, nontrivial_ring_formula(ur), "DivisionRing non-triviality")
    _verify_evidence(theory, nz_inv, nonzero_multiplicative_inverse_formula(ur), "DivisionRing nonzero inverses")
    return DivisionRing(_AlgebraToken(), ur, nontriv, nz_inv)
end

function declare_division_ring(theory::TheorySnapshot, ur::UnitalRing, prefix::String, name::String)
    _verify_unital_ring_in_theory(theory, ur, "declare_division_ring")
    t1, nt = declare_axiom(theory, "$(prefix).nontrivial", "$(name) non-triviality (0 ≠ 1)", nontrivial_ring_formula(ur))
    t2, nzi = declare_axiom(t1, "$(prefix).nonzero_inverses", "$(name) nonzero multiplicative inverses", nonzero_multiplicative_inverse_formula(ur))
    return t2, division_ring(t2, ur, nt, nzi)
end

struct Field
    division_ring::DivisionRing
    mul_commutativity::AlgebraicEvidence

    function Field(::_AlgebraToken, division_ring::DivisionRing, mul_commutativity::AlgebraicEvidence)
        return new(division_ring, mul_commutativity)
    end
end

function field(theory::TheorySnapshot, dr::DivisionRing, mul_comm::AlgebraicEvidence)
    _verify_division_ring_in_theory(theory, dr, "Field")
    _verify_evidence(theory, mul_comm, commutativity_formula(multiplicative_operation(dr.unital_ring)), "Field multiplicative commutativity")
    return Field(_AlgebraToken(), dr, mul_comm)
end

function declare_field(theory::TheorySnapshot, dr::DivisionRing, prefix::String, name::String)
    _verify_division_ring_in_theory(theory, dr, "declare_field")
    t1, mc = declare_axiom(theory, "$(prefix).mul_comm", "$(name) multiplicative commutativity",
        commutativity_formula(multiplicative_operation(dr.unital_ring)))
    return t1, field(t1, dr, mc)
end

# Validators & Accessors
function _verify_division_ring_in_theory(theory::TheorySnapshot, dr::DivisionRing, label::String="DivisionRing")
    _verify_unital_ring_in_theory(theory, dr.unital_ring, label)
    _verify_evidence(theory, dr.nontrivial, nontrivial_ring_formula(dr.unital_ring), "$(label) non-triviality")
    _verify_evidence(theory, dr.nonzero_inverses, nonzero_multiplicative_inverse_formula(dr.unital_ring), "$(label) nonzero inverses")
    return dr
end

function _verify_field_in_theory(theory::TheorySnapshot, f::Field, label::String="Field")
    _verify_division_ring_in_theory(theory, f.division_ring, label)
    _verify_evidence(theory, f.mul_commutativity, commutativity_formula(multiplicative_operation(f.division_ring.unital_ring)), "$(label) multiplicative commutativity")
    return f
end

algebra_carrier(id::IntegralDomain) = algebra_carrier(id.commutative_ring)
algebra_carrier(dr::DivisionRing) = algebra_carrier(dr.unital_ring)
algebra_carrier(f::Field) = algebra_carrier(f.division_ring)

forget_to_ring(id::IntegralDomain) = forget_to_ring(id.commutative_ring)
forget_to_ring(dr::DivisionRing) = forget_to_ring(dr.unital_ring)
forget_to_ring(f::Field) = forget_to_ring(f.division_ring.unital_ring)

forget_to_unital_ring(id::IntegralDomain) = forget_to_unital_ring(id.commutative_ring)
forget_to_unital_ring(dr::DivisionRing) = dr.unital_ring
forget_to_unital_ring(f::Field) = f.division_ring.unital_ring

forget_to_division_ring(f::Field) = f.division_ring

function structure_identity(id::IntegralDomain)
    return (kind = :IntegralDomain,
            commutative_ring = structure_identity(id.commutative_ring),
            nontrivial = declaration_ref(id.nontrivial),
            no_zero_divisors = declaration_ref(id.no_zero_divisors))
end

function structure_identity(dr::DivisionRing)
    return (kind = :DivisionRing,
            unital_ring = structure_identity(dr.unital_ring),
            nontrivial = declaration_ref(dr.nontrivial),
            nonzero_inverses = declaration_ref(dr.nonzero_inverses))
end

function structure_identity(f::Field)
    return (kind = :Field,
            division_ring = structure_identity(f.division_ring),
            mul_commutativity = declaration_ref(f.mul_commutativity))
end

# ---------------------------------------------------------------------------
# Representative KernelChecked Theorem: Nonzero Left Cancellation in a DivisionRing / Field
# ---------------------------------------------------------------------------

"""
    prove_division_ring_nonzero_left_cancellation(theory, dr::DivisionRing; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof of `a ≠ 0 ∧ a·x = a·y ⇒ x = y` in any `DivisionRing` (and hence any `Field`),
using conditional nonzero multiplicative inverses, associativity, and multiplicative left identity.
"""
function prove_division_ring_nonzero_left_cancellation(theory::TheorySnapshot, dr::DivisionRing;
        key::String = "$(operation_key(multiplicative_operation(dr.unital_ring))).nonzero_left_cancellation",
        name::String = "DivisionRing nonzero left cancellation (a ≠ 0 ∧ a·x = a·y ⇒ x = y)")
    _verify_division_ring_in_theory(theory, dr, "prove_division_ring_nonzero_left_cancellation")
    ur = dr.unital_ring
    mul_op = multiplicative_operation(ur)
    S = algebra_carrier(ur).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(ur)

    target = nonzero_left_cancellation_formula(ur.ring)

    p_p  = ParameterTerm("drlc_p", ObjectKind)
    q_p  = ParameterTerm("drlc_q", ObjectKind)
    b_w  = ParameterTerm("drlc_b", ObjectKind)   # inverse of m1(p)
    u_w  = ParameterTerm("drlc_u", ObjectKind)   # (b, m1(p))
    rp_w = ParameterTerm("drlc_rp", ObjectKind)  # (mul(u), m2(p))
    sp_w = ParameterTerm("drlc_sp", ObjectKind)  # (b, mul(p))
    rq_w = ParameterTerm("drlc_rq", ObjectKind)  # (mul(u), m2(q))
    sq_w = ParameterTerm("drlc_sq", ObjectKind)  # (b, mul(q))

    ctx = FormationContext(
        membership_formula(p_p, P), membership_formula(q_p, P),
        membership_formula(b_w, S), membership_formula(u_w, P),
        membership_formula(rp_w, P), membership_formula(sp_w, P),
        membership_formula(rq_w, P), membership_formula(sq_w, P)
    )
    m1p = apply_term(m1, p_p; context=ctx); m2p = apply_term(m2, p_p; context=ctx); mulp = apply_term(mul, p_p; context=ctx)
    m1q = apply_term(m1, q_p; context=ctx); m2q = apply_term(m2, q_p; context=ctx); mulq = apply_term(mul, q_p; context=ctx)
    m1u = apply_term(m1, u_w; context=ctx); m2u = apply_term(m2, u_w; context=ctx); mulu = apply_term(mul, u_w; context=ctx)
    m1rp = apply_term(m1, rp_w; context=ctx); m2rp = apply_term(m2, rp_w; context=ctx); mulrp = apply_term(mul, rp_w; context=ctx)
    m1sp = apply_term(m1, sp_w; context=ctx); m2sp = apply_term(m2, sp_w; context=ctx); mulsp = apply_term(mul, sp_w; context=ctx)
    m1rq = apply_term(m1, rq_w; context=ctx); m2rq = apply_term(m2, rq_w; context=ctx); mulrq = apply_term(mul, rq_w; context=ctx)
    m1sq = apply_term(m1, sq_w; context=ctx); m2sq = apply_term(m2, sq_w; context=ctx); mulsq = apply_term(mul, sq_w; context=ctx)

    f_q = substitute_bound(target.body, p_p)
    f_imp = substitute_bound(f_q.body, q_p)

    # Premises:
    # 1: dr.nonzero_inverses, 2: mul.pair_exists, 3: mul.pair_unique, 4: mul.op_resp,
    # 5: mul.assoc, 6: mul.left_id, 7: mul.one_const, 8: S.sym, 9: S.trans
    # Bound: 10:p, 11:q, 12:ant, 13:b, 14:b_inv_prop, 15:u, 16:pair_u,
    #        17:rp, 18:pair_rp, 19:sp, 20:pair_sp, 21:rq, 22:pair_rq, 23:sq, 24:pair_sq
    b = _CertBuilder()
    h_nzi = _hyp!(b, 1); h_ex = _hyp!(b, 2); h_un = _hyp!(b, 3); h_mur = _hyp!(b, 4)
    h_assoc = _hyp!(b, 5); h_lid = _hyp!(b, 6); h_oc = _hyp!(b, 7); h_sym = _hyp!(b, 8); h_trans = _hyp!(b, 9)

    h_ant = _hyp!(b, 12)
    m1p_nz = _and_l!(b, h_ant); eqs = _and_r!(b, h_ant)
    m1p_m1q = _and_l!(b, eqs); mulp_mulq = _and_r!(b, eqs)

    ex_b = _imp_elim!(b, _forall_elim!(b, h_nzi, m1p), m1p_nz)
    h_binv = _hyp!(b, 14)

    ex_u = _forall_elim!(b, _forall_elim!(b, h_ex, b_w), m1p)
    hu = _hyp!(b, 16); m1u_b = _and_l!(b, hu); m2u_m1p = _and_r!(b, hu)

    # mul(u) = 1(m1(p)) via right conjunct of h_binv(u, u)
    b_inv_uu = _forall_elim!(b, _forall_elim!(b, h_binv, u_w), u_w)
    mulu_om1p = _imp_elim!(b, _and_r!(b, b_inv_uu), _and_intro!(b, m1u_b, m2u_m1p))

    ex_rp = _forall_elim!(b, _forall_elim!(b, h_ex, mulu), m2p)
    hrp = _hyp!(b, 18); m1rp_mulu = _and_l!(b, hrp); m2rp_m2p = _and_r!(b, hrp)

    ex_sp = _forall_elim!(b, _forall_elim!(b, h_ex, b_w), mulp)
    hsp = _hyp!(b, 20); m1sp_b = _and_l!(b, hsp); m2sp_mulp = _and_r!(b, hsp)

    ex_rq = _forall_elim!(b, _forall_elim!(b, h_ex, mulu), m2q)
    hrq = _hyp!(b, 22); m1rq_mulu = _and_l!(b, hrq); m2rq_m2q = _and_r!(b, hrq)

    ex_sq = _forall_elim!(b, _forall_elim!(b, h_ex, b_w), mulq)
    hsq = _hyp!(b, 24); m1sq_b = _and_l!(b, hsq); m2sq_mulq = _and_r!(b, hsq)

    # mul(rp) = m2(rp) = m2(p) via left_id
    om1p_om2rp = _forall_elim!(b, _forall_elim!(b, h_oc, m1p), m2rp)
    m1rp_om2rp = _eq_chain!(b, h_trans, h_sym, [(m1rp, mulu, m1rp_mulu), (mulu, apply_term(o, m1p; context=ctx), mulu_om1p), (apply_term(o, m1p; context=ctx), apply_term(o, m2rp; context=ctx), om1p_om2rp)])
    mulrp_m2rp = _imp_elim!(b, _forall_elim!(b, h_lid, rp_w), m1rp_om2rp)

    # mul(rq) = m2(rq) = m2(q) via left_id
    om1p_om2rq = _forall_elim!(b, _forall_elim!(b, h_oc, m1p), m2rq)
    m1rq_om2rq = _eq_chain!(b, h_trans, h_sym, [(m1rq, mulu, m1rq_mulu), (mulu, apply_term(o, m1p; context=ctx), mulu_om1p), (apply_term(o, m1p; context=ctx), apply_term(o, m2rq; context=ctx), om1p_om2rq)])
    mulrq_m2rq = _imp_elim!(b, _forall_elim!(b, h_lid, rq_w), m1rq_om2rq)

    # Assoc(u, p, rp, sp) => mul(rp) = mul(sp)
    m1sp_m1u = _eq_chain!(b, h_trans, h_sym, [(m1sp, b_w, m1sp_b), (b_w, m1u, :sym, m1u_b)])
    mulrp_mulsp = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, u_w), p_p), rp_w), sp_w),
        _and_intro!(b, _and_intro!(b, m2u_m1p, m1rp_mulu), _and_intro!(b, m2rp_m2p, _and_intro!(b, m1sp_m1u, m2sp_mulp))))

    # Assoc(u, q, rq, sq) => mul(rq) = mul(sq)
    m2u_m1q = _eq_trans!(b, h_trans, m2u, m1p, m1q, m2u_m1p, m1p_m1q)
    m1sq_m1u = _eq_chain!(b, h_trans, h_sym, [(m1sq, b_w, m1sq_b), (b_w, m1u, :sym, m1u_b)])
    mulrq_mulsq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, h_assoc, u_w), q_p), rq_w), sq_w),
        _and_intro!(b, _and_intro!(b, m2u_m1q, m1rq_mulu), _and_intro!(b, m2rq_m2q, _and_intro!(b, m1sq_m1u, m2sq_mulq))))

    # mul(sp) = mul(sq) via _op_congruence!
    m1sp_m1sq = _eq_chain!(b, h_trans, h_sym, [(m1sp, b_w, m1sp_b), (b_w, m1sq, :sym, m1sq_b)])
    m2sp_m2sq = _eq_chain!(b, h_trans, h_sym, [(m2sp, mulp, m2sp_mulp), (mulp, mulq, mulp_mulq), (mulq, m2sq, :sym, m2sq_mulq)])
    mulsp_mulsq = _op_congruence!(b, h_un, h_mur, sp_w, sq_w, m1sp_m1sq, m2sp_m2sq)

    m2p_m2q = _eq_chain!(b, h_trans, h_sym, [
        (m2p, m2rp, :sym, m2rp_m2p),
        (m2rp, mulrp, :sym, mulrp_m2rp),
        (mulrp, mulsp, mulrp_mulsp),
        (mulsp, mulsq, mulsp_mulsq),
        (mulsq, mulrq, :sym, mulrq_mulsq),
        (mulrq, m2rq, mulrq_m2rq),
        (m2rq, m2q, m2rq_m2q)
    ])

    el_sq = _exists_elim!(b, ex_sq, sq_w, m2p_m2q)
    el_rq = _exists_elim!(b, ex_rq, rq_w, el_sq)
    el_sp = _exists_elim!(b, ex_sp, sp_w, el_rq)
    el_rp = _exists_elim!(b, ex_rp, rp_w, el_sp)
    el_u  = _exists_elim!(b, ex_u, u_w, el_rp)
    el_b  = _exists_elim!(b, ex_b, b_w, el_u)
    imp_n = _imp_intro!(b, f_imp.antecedent, el_b)
    fq_n  = _forall_intro!(b, f_q, q_p, imp_n)
    fp_n  = _forall_intro!(b, target, p_p, fq_n)

    cert = _finish(b, fp_n)
    prems = (
        _premise_for(dr.nonzero_inverses),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_unique)),
        AdmissionAssumptionPremise(mul_op.op_resp_ref),
        _premise_for(ur.multiplicative_monoid.semigroup.associativity),
        _premise_for(ur.multiplicative_monoid.left_identity),
        _premise_for(ur.multiplicative_monoid.identity_constant),
        AdmissionAssumptionPremise(algebra_carrier(ur).sym_ref),
        AdmissionAssumptionPremise(algebra_carrier(ur).trans_ref),
    )
    checked = checked_proof(theory, target, prems, cert)
    return declare_theorem(theory, key, name, target, checked)
end
