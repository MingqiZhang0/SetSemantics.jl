# Algebra Phase 3A — Ring Center Z(R) = {a ∈ R : ∀r ∈ R, a·r = r·a}.
#
# Provides:
# 1. Formal ST0 center carrier construction (`prove_center_predicate_compatibility`
#    and `construct_formal_center_carrier`).
# 2. Effective center computation (`check_central_element`, `compute_ring_center`)
#    purely from actual ring multiplication checks (never assuming scalar matrices!).

# ---------------------------------------------------------------------------
# 1. Formal ST0 Center Carrier Construction
# ---------------------------------------------------------------------------

"""
    prove_center_predicate_compatibility(theory::TheorySnapshot, r::Ring; key, name)
        -> (TheorySnapshot, Theorem)

KernelChecked proof that `Central(x) := ∀r∈R, x·r =_R r·x` respects setoid equality on `R`:
`∀x,y∈R, (Central(x) ∧ x =_R y) ⇒ Central(y)`.
"""
function prove_center_predicate_compatibility(theory::TheorySnapshot, r::Ring;
        key::String = "st0.center_compat.$(operation_key(multiplicative_operation(r)))",
        name::String = "Ring center predicate setoid compatibility")
    _verify_ring_in_theory(theory, r, "prove_center_predicate_compatibility")
    mul_op = multiplicative_operation(r)
    S_car = algebra_carrier(r)
    S = S_car.symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym

    target = forall_in(S) do x, ctx_x
        forall_in(S; context=ctx_x) do y, ctx_xy
            implies_formula(
                and_formula(
                    central_element_formula(r, x; context=ctx_xy),
                    element_equality_formula(S, x, y; formation_context=ctx_xy)),
                central_element_formula(r, y; context=ctx_xy))
        end
    end

    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
    )

    bt = _CertBuilder()
    xv = ParameterTerm("cpc_x", ObjectKind)
    yv = ParameterTerm("cpc_y", ObjectKind)
    pv = ParameterTerm("cpc_p", ObjectKind)
    qv = ParameterTerm("cpc_q", ObjectKind)
    ctx_all = FormationContext(
        membership_formula(xv, S), membership_formula(yv, S),
        membership_formula(pv, P), membership_formula(qv, P))

    # prems: 1=sym, 2=trans
    # hyps: 3=x∈S, 4=y∈S, 5=(Central(x) ∧ x=y), 6=p∈P, 7=q∈P, 8=((m1(p)=y ∧ m2(p)=m1(q)) ∧ m2(q)=y)
    h_cx  = _and_l!(bt, _hyp!(bt, 5))
    h_x_y = _and_r!(bt, _hyp!(bt, 5))
    h_y_x = _eq_sym!(bt, _hyp!(bt, 1), xv, yv, h_x_y)

    h_ant = _hyp!(bt, 8)
    h_p1_y = _and_l!(bt, _and_l!(bt, h_ant))
    h_p2_q1 = _and_r!(bt, _and_l!(bt, h_ant))
    h_q2_y = _and_r!(bt, h_ant)

    p1 = apply_term(m1, pv; context=ctx_all)
    q2 = apply_term(m2, qv; context=ctx_all)
    h_p1_x = _eq_trans!(bt, _hyp!(bt, 2), p1, yv, xv, h_p1_y, h_y_x)
    h_q2_x = _eq_trans!(bt, _hyp!(bt, 2), q2, yv, xv, h_q2_y, h_y_x)

    h_ant_x = _and_i!(bt, _and_i!(bt, h_p1_x, h_p2_q1), h_q2_x)
    h_mp_mq = _imp_e!(bt, _fa_e!(bt, _fa_e!(bt, h_cx, pv), qv), h_ant_x)

    fa_x = target
    fa_y = substitute_bound(fa_x.body, xv)
    imp_f = substitute_bound(fa_y.body, yv)
    fa_p_y = imp_f.consequent
    fa_q_y = substitute_bound(fa_p_y.body, pv)
    imp_pq_y = substitute_bound(fa_q_y.body, qv)

    node = _fa_i!(bt, fa_x, xv,
        _fa_i!(bt, fa_y, yv,
            _imp_i!(bt, imp_f.antecedent,
                _fa_i!(bt, fa_p_y, pv,
                    _fa_i!(bt, fa_q_y, qv,
                        _imp_i!(bt, imp_pq_y.antecedent, h_mp_mq))))))
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    construct_formal_center_carrier(theory::TheorySnapshot, r::Ring; key, name)
        -> (TheorySnapshot, AlgebraicCarrier, SubcarrierInclusion, Theorem)

Construct the formal center subring carrier `Z(R) = {a ∈ R : ∀r ∈ R, a·r = r·a}`
via ST0 bounded separation (`construct_bounded_separation_subcarrier`).
"""
function construct_formal_center_carrier(theory::TheorySnapshot, r::Ring;
        key::String = "st0.center.$(algebra_carrier(r).decl.semantic_key)",
        name::String = "CenterCarrier($(algebra_carrier(r).decl.display_name))")
    t1, compat_thm = prove_center_predicate_compatibility(theory, r)
    R_car = algebra_carrier(r)
    pred_fn = (x, ctx) -> central_element_formula(r, x; context=ctx)
    t2, z_car, z_inc = construct_bounded_separation_subcarrier(t1, R_car, pred_fn, compat_thm, key, name)
    return t2, z_car, z_inc, compat_thm
end

# ---------------------------------------------------------------------------
# 2. Effective Ring Center Computation
# ---------------------------------------------------------------------------

struct CenterCheckResult
    element::Any
    status::Symbol                  # :CENTRAL, :NON_CENTRAL, :UNKNOWN
    non_commuting_witness::Any
    evidence::RingPropertyEvidence
end

"""
    check_central_element(b::RingRoleBindings, a; budget=100_000) -> CenterCheckResult

Check whether `a · r = r · a` for all `r ∈ R`. On incomplete/infinite carriers,
returns `:UNKNOWN` (unless a non-commuting witness is found on a finite sample).
"""
function check_central_element(b::RingRoleBindings, a; budget::Int = 100_000)::CenterCheckResult
    b.carrier.is_valid_element(a) ||
        throw(ArgumentError("Element $(repr(a)) is not valid in carrier $(b.carrier.carrier.decl.semantic_key)"))
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:central_element, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", a,
            "Cannot verify ∀r∈R, a·r = r·a without complete finite enumeration and decidable equality.", b.fingerprint)
        return CenterCheckResult(a, :UNKNOWN, nothing, ev)
    end
    saw_unknown = false
    steps = 0
    for r in b.carrier.elements
        steps += 1
        if steps > budget
            ev = RingPropertyEvidence(:central_element, :BUDGET_EXHAUSTED, :finite_sample,
                "budget=$(budget) in $(b.ring_name)", a,
                "Search budget exhausted.", b.fingerprint)
            return CenterCheckResult(a, :UNKNOWN, nothing, ev)
        end
        eq = _r_eq(b, _r_mul(b, a, r), _r_mul(b, r, a))
        if eq == :NOT_EQUAL
            ev = RingPropertyEvidence(:central_element, :REFUTED, :finite_model_verified,
                "complete finite carrier of $(b.ring_name)", (a = a, witness = r),
                "a·r ≠ r·a for r = $(repr(r)).", b.fingerprint)
            return CenterCheckResult(a, :NON_CENTRAL, r, ev)
        elseif eq == :UNKNOWN
            saw_unknown = true
        end
    end
    if saw_unknown
        ev = RingPropertyEvidence(:central_element, :UNKNOWN, :finite_sample,
            "carrier with undecided equality", a,
            "Equality decider returned :UNKNOWN during centrality check.", b.fingerprint)
        return CenterCheckResult(a, :UNKNOWN, nothing, ev)
    end
    n = length(b.carrier.elements)
    ev = RingPropertyEvidence(:central_element, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(n)) of $(b.ring_name)", a,
        "Verified a·r = r·a for all $(n) elements of $(b.ring_name).", b.fingerprint)
    return CenterCheckResult(a, :CENTRAL, nothing, ev)
end

struct EffectiveRingCenter
    bindings::RingRoleBindings
    elements::Vector{Any}
    contains_zero::Bool
    contains_one::Union{Bool, Nothing}
    is_subring_verified::Bool
    is_commutative_verified::Bool
    status::Symbol
    evidence::RingPropertyEvidence
end

"""
    compute_ring_center(b::RingRoleBindings; budget=100_000) -> EffectiveRingCenter

Compute `Z(R) = {a ∈ R : ∀r ∈ R, a·r = r·a}` purely from multiplication checks,
and independently verify that `Z(R)` is a commutative subring (containing `1` if `R` is unital).
"""
function compute_ring_center(b::RingRoleBindings; budget::Int = 100_000)::EffectiveRingCenter
    if !_r_is_complete_decidable(b)
        ev = RingPropertyEvidence(:center, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Center enumeration requires complete finite enumeration and decidable equality.", b.fingerprint)
        return EffectiveRingCenter(b, Any[], false, nothing, false, false, :UNKNOWN, ev)
    end
    n = length(b.carrier.elements)
    per_elem = max(1, div(budget, max(1, n)))
    elems = Any[]
    for a in b.carrier.elements
        res = check_central_element(b, a; budget=per_elem)
        if res.status == :UNKNOWN
            ev = RingPropertyEvidence(:center, :UNKNOWN, :finite_sample,
                "partial search in $(b.ring_name)", a,
                "Centrality check inconclusive for $(repr(a)).", b.fingerprint)
            return EffectiveRingCenter(b, Any[], false, nothing, false, false, :UNKNOWN, ev)
        elseif res.status == :CENTRAL
            already = any(z -> _r_eq(b, z, a) == :EQUAL, elems)
            already || push!(elems, a)
        end
    end

    in_z(x) = any(z -> _r_eq(b, z, x) == :EQUAL, elems)
    has_zero = in_z(b.zero_val)
    has_one = b.has_one ? in_z(b.one_val) : nothing
    # Verify subring closure (+, -, ·) and commutativity on Z(R)
    subring_ok = has_zero
    comm_ok = true
    for x in elems
        if !in_z(_r_neg(b, x))
            subring_ok = false
        end
        for y in elems
            if !in_z(_r_add(b, x, y)) || !in_z(_r_mul(b, x, y))
                subring_ok = false
            end
            if _r_eq(b, _r_mul(b, x, y), _r_mul(b, y, x)) != :EQUAL
                comm_ok = false
            end
        end
    end

    ev = RingPropertyEvidence(:center, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(n)) of $(b.ring_name)",
        (size = length(elems), elements = copy(elems)),
        "Computed Z($(b.ring_name)) with $(length(elems)) elements; subring_verified=$(subring_ok), commutative=$(comm_ok).",
        b.fingerprint)
    return EffectiveRingCenter(b, elems, has_zero, has_one, subring_ok, comm_ok, :VERIFIED, ev)
end
