# Algebra Phase 3C — GEN4D Spectral Computation Bridge & Formal KernelChecked Divisibility Theorems
#
# 1. GEN4D Spectral Bridge:
#    - Consumes GEN4D `characteristic_polynomial` and `minimal_polynomial` directly
#      through the lossless `ExactUnivariatePoly ↔ UnivariatePolynomial` bridge.
#    - Factors `χ_A(λ)` using Phase 3C `factor_polynomial`, separating known eigenvalues
#      (linear factors with exact algebraic multiplicities) from nonlinear irreducible
#      factors requiring Phase 3D algebraic field extensions (linking quadratic factors
#      over ℚ directly to GEN4D `QuadraticFieldElement`).
#    - Independently verifies `m_A(λ) | χ_A(λ)` via Phase 3C `poly_divrem_verified`
#      and `verify_polynomial_division`.
#
# 2. Formal `KernelChecked` Theorems (SetSemantics, `_KERNEL_MAX_WORK` untouched):
#    - `divides_formula(R, d, x)`: `∃q ∈ R, ∀p ∈ P_mul, (m1(p)=d ∧ m2(p)=q) ⇒ mul(p)=x`
#    - `prove_divides_reflexive`: `∀a ∈ R, Divides(a, a)` (over any `UnitalRing`)
#    - `prove_divides_zero`: `∀a ∈ R, Divides(a, 0(a))` (over any `Ring`)
#    - `prove_divides_sum`: `∀c ∈ R, ∀pa ∈ P_add, (Divides(c, a1(pa)) ∧ Divides(c, a2(pa))) ⇒ Divides(c, add(pa))`
#      (core distributivity lemma for Bézout GCD optimality!)
#    - `prove_divides_mul_right`: `∀c ∈ R, ∀pm ∈ P_mul, Divides(c, m1(pm)) ⇒ Divides(c, mul(pm))`
#      (core associativity lemma for Bézout GCD optimality!)

# ---------------------------------------------------------------------------
# 1. GEN4D Spectral Computation Bridge
# ---------------------------------------------------------------------------

"""
    SpectralFactorAnalysis{D<:CoefficientDomain, C}

Result of bridging GEN4D `characteristic_polynomial` into Phase 3C factorization:
- `charpoly`: Phase 3C `UnivariatePolynomial` for `χ_A(λ)`
- `factorization`: `FactorizationResult` of `χ_A(λ)`
- `factorization_verified`: independent verification result
- `linear_eigenvalues`: `Vector{Tuple{C, Int}}` (exact eigenvalues in `domain` with algebraic multiplicity)
- `extension_required_factors`: nonlinear irreducible factors requiring Phase 3D field extensions
- `quadratic_extensions`: for degree-2 irreducible factors over `ℚ`, explicit `(factor, radicand, roots_in_Q_sqrt_d)`
  bridged to GEN4D `QuadraticFieldElement`!
"""
struct SpectralFactorAnalysis{D<:CoefficientDomain, C}
    status::Symbol
    charpoly::Union{Nothing, UnivariatePolynomial{D, C}}
    factorization::Union{Nothing, FactorizationResult{D, C}}
    factorization_verified::Bool
    linear_eigenvalues::Vector{Tuple{C, Int}}
    extension_required_factors::Vector{Tuple{UnivariatePolynomial{D, C}, Int}}
    quadratic_extensions::Vector{NamedTuple}
    reason::String
end

"""
    analyze_characteristic_polynomial(A::AbstractMatrix, domain::D; var=:λ) -> SpectralFactorAnalysis{D, C}

Computes `χ_A(λ)` via GEN4D `characteristic_polynomial`, bridges it to Phase 3C
`UnivariatePolynomial`, factors it via `factor_polynomial`, verifies the factorization,
extracts exact eigenvalues in `domain`, and identifies irreducible nonlinear factors
needing Phase 3D field extensions (linking degree-2 factors over `ℚ` to `QuadraticFieldElement`).
"""
function analyze_characteristic_polynomial(
        A::AbstractMatrix,
        domain::D;
        var::Symbol = :λ) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    cp_res = characteristic_polynomial(A, domain; var=string(var))
    if cp_res.status != :SUCCESS || cp_res.polynomial === nothing
        return SpectralFactorAnalysis{D, C}(
            cp_res.status, nothing, nothing, false,
            Tuple{C, Int}[], Tuple{UnivariatePolynomial{D, C}, Int}[], NamedTuple[],
            "GEN4D characteristic_polynomial failed: $(cp_res.reason)")
    end

    R = univariate_polynomial_ring(domain, var; var_display=string(var))
    chi = from_exact_univariate_poly(R, cp_res.polynomial)
    fres = factor_polynomial(chi)
    vchk = verify_factorization(fres)

    lin_eigs = Tuple{C, Int}[]
    ext_factors = Tuple{UnivariatePolynomial{D, C}, Int}[]
    quad_exts = NamedTuple[]

    for (i, (fac, mult)) in enumerate(fres.factors)
        deg = poly_degree(fac)
        if deg == 1
            # Monic linear factor x + c_0 => root is -c_0
            fm = poly_make_monic(fac)
            root = coeff_neg(domain, poly_coeff(fm, 0))
            push!(lin_eigs, (root, mult))
        else
            push!(ext_factors, (fac, mult))
            # Bridge irreducible quadratic over ℚ to GEN4D QuadraticFieldElement
            if domain isa RationalDomain && deg == 2 && i <= length(fres.irreducibility_evidences) &&
               fres.irreducibility_evidences[i].status == :IRREDUCIBLE
                fm = poly_make_monic(fac)
                b_c = poly_coeff(fm, 1)
                c_c = poly_coeff(fm, 0)
                disc = b_c^2 - 4 * c_c   # Rational{BigInt}
                # Write disc = (num * den) / den^2 => radicand = square-free part of num*den
                num_d = numerator(disc) * denominator(disc)
                den_d = denominator(disc)
                # Extract square factor from num_d (keep small/exact)
                sgn_d = num_d < 0 ? BigInt(-1) : BigInt(1)
                rem_d = abs(num_d)
                sq_out = BigInt(1)
                k = BigInt(2)
                while k * k <= rem_d && k <= 10_000
                    while mod(rem_d, k * k) == 0
                        rem_d = div(rem_d, k * k)
                        sq_out *= k
                    end
                    k += (k == 2 ? 1 : 2)
                end
                radicand = sgn_d * rem_d
                # Roots are (-b_c / 2) ± (sq_out / (2 * den_d)) * √radicand
                if radicand != 1 && radicand != 0
                    half_b = -b_c // 2
                    coef_r = Rational{BigInt}(sq_out, 2 * den_d)
                    r1 = QuadraticFieldElement(half_b, coef_r, radicand)
                    r2 = QuadraticFieldElement(half_b, -coef_r, radicand)
                    push!(quad_exts, (
                        factor = fm,
                        multiplicity = mult,
                        radicand = radicand,
                        roots = (r1, r2),
                        extension_needed = "ℚ(√$(radicand)) (Phase 3D algebraic field extension)"
                    ))
                end
            end
        end
    end

    return SpectralFactorAnalysis{D, C}(
        fres.status, chi, fres, vchk.verified, lin_eigs, ext_factors, quad_exts,
        "Analyzed χ_A($(var)) = $(chi): $(length(lin_eigs)) linear factor(s), $(length(ext_factors)) nonlinear factor(s) needing extension.")
end

"""
    verify_minpoly_divides_charpoly(A::AbstractMatrix, domain::D; var=:λ) -> NamedTuple

Computes both `χ_A` and `m_A` via GEN4D, converts both to Phase 3C `UnivariatePolynomial`,
and independently verifies `m_A | χ_A` via Phase 3C `poly_divrem_verified` +
`verify_polynomial_division`, returning quotient `χ_A / m_A` and full division evidence.
"""
function verify_minpoly_divides_charpoly(A::AbstractMatrix, domain::D; var::Symbol = :λ) where {D<:CoefficientDomain}
    cp_res = characteristic_polynomial(A, domain; var=string(var))
    mp_res = minimal_polynomial(A, domain; var=string(var), charpoly=cp_res.polynomial)
    if cp_res.status != :SUCCESS || mp_res.status != :SUCCESS
        return (verified = false, charpoly = nothing, minpoly = nothing,
                division_evidence = nothing,
                reason = "GEN4D charpoly/minpoly failed (cp=$(cp_res.status), mp=$(mp_res.status)).")
    end
    R = univariate_polynomial_ring(domain, var; var_display=string(var))
    chi = from_exact_univariate_poly(R, cp_res.polynomial)
    mu = from_exact_univariate_poly(R, mp_res.polynomial)
    div_ev = poly_divrem_verified(chi, mu)
    div_chk = verify_polynomial_division(div_ev)
    divides_ok = div_chk.verified && poly_iszero(div_ev.remainder)
    return (
        verified = divides_ok,
        charpoly = chi,
        minpoly = mu,
        quotient = div_ev.quotient,
        remainder = div_ev.remainder,
        division_evidence = div_ev,
        reason = divides_ok ? "Independently verified m_A | χ_A with quotient $(div_ev.quotient) and remainder 0." :
                              "Divisibility check m_A | χ_A failed."
    )
end

# ---------------------------------------------------------------------------
# 2. Formal KernelChecked Divisibility Theorems in SetSemantics
# ---------------------------------------------------------------------------

"""
    divides_formula(R::Ring, d::FormalTerm, x::FormalTerm; context)

Formal divisibility predicate over any `Ring`:
    `Divides(d, x) := ∃q ∈ R, ∀p ∈ P_mul, (m1(p) =_R d ∧ m2(p) =_R q) ⇒ mul(p) =_R x`
"""
function divides_formula(
        R::Ring,
        d::FormalTerm,
        x::FormalTerm;
        context::FormationContext = FormationContext())
    S = algebra_carrier(R).symbol
    mul_op = multiplicative_operation(R)
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym
    return exists_in(S; context=context) do q, ctx_q
        forall_in(P; context=ctx_q) do p, ctx_p
            implies_formula(
                and_formula(
                    element_equality_formula(S, apply_term(m1, p; context=ctx_p), d; formation_context=ctx_p),
                    element_equality_formula(S, apply_term(m2, p; context=ctx_p), q; formation_context=ctx_p)
                ),
                element_equality_formula(S, apply_term(mul, p; context=ctx_p), x; formation_context=ctx_p)
            )
        end
    end
end

"""
    divides_reflexive_formula(UR::UnitalRing)

Formula: `∀a ∈ R, Divides(a, a)`.
"""
function divides_reflexive_formula(UR::UnitalRing)
    S = algebra_carrier(UR).symbol
    return forall_in(S) do a, ctx_a
        divides_formula(UR.ring, a, a; context=ctx_a)
    end
end

"""
    prove_divides_reflexive(theory::TheorySnapshot, UR::UnitalRing; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem over any `UnitalRing`: `∀a ∈ R, Divides(a, a)` (witnessed by `q = 1(a)`
using right identity `a · 1 = a`).
"""
function prove_divides_reflexive(
        theory::TheorySnapshot,
        UR::UnitalRing;
        key::String = "$(operation_key(multiplicative_operation(UR))).divides_refl",
        name::String = "Divisibility is reflexive in any UnitalRing (a | a)")
    R = UR.ring
    R_car = algebra_carrier(R)
    S = R_car.symbol
    mul_op = multiplicative_operation(R)
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym
    mm = UR.multiplicative_monoid
    o = mm.identity_sym

    target = divides_reflexive_formula(UR)
    prems = (
        AdmissionAssumptionPremise(R_car.trans_ref),
        _premise_for(mm.identity_constant),
        _premise_for(mm.right_identity),
    )

    bt = _CertBuilder()
    av = ParameterTerm("dr_a", ObjectKind)
    pv = ParameterTerm("dr_p", ObjectKind)
    ctx_ap = FormationContext(membership_formula(av, S), membership_formula(pv, P))

    # prems: 1=trans, 2=id_const, 3=right_id
    # hyps:  4=a∈S, 5=p∈P, 6=(m1(p)=a ∧ m2(p)=1(a))
    oa = apply_term(o, av; context=ctx_ap)
    m1p = apply_term(m1, pv; context=ctx_ap)
    m2p = apply_term(m2, pv; context=ctx_ap)
    om1p = apply_term(o, m1p; context=ctx_ap)
    mp = apply_term(mul, pv; context=ctx_ap)

    h_eqs = _hyp!(bt, 6)
    h_eq1 = _and_l!(bt, h_eqs)   # m1(p) = a
    h_eq2 = _and_r!(bt, h_eqs)   # m2(p) = 1(a)

    # 1(a) = 1(m1(p))
    h_oa_om1p = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), av), m1p)
    # m2(p) = 1(a) = 1(m1(p))
    h_m2_om1p = _eq_trans!(bt, _hyp!(bt, 1), m2p, oa, om1p, h_eq2, h_oa_om1p)
    # right_id: mul(p) = m1(p)
    h_mp_m1p = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), pv), h_m2_om1p)
    # mul(p) = m1(p) = a
    h_mp_a = _eq_trans!(bt, _hyp!(bt, 1), mp, m1p, av, h_mp_m1p, h_eq1)

    fa_a = target
    ex_q = substitute_bound(fa_a.body, av)
    fa_p = substitute_bound(ex_q.body, oa)
    imp_f = substitute_bound(fa_p.body, pv)

    node = _forall_intro!(bt, fa_a, av,
        _exists_intro!(bt, ex_q, oa,
            _forall_intro!(bt, fa_p, pv,
                _imp_intro!(bt, imp_f.antecedent, h_mp_a))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    divides_zero_formula(R::Ring)

Formula: `∀a ∈ R, Divides(a, 0(a))`.
"""
function divides_zero_formula(R::Ring)
    S = algebra_carrier(R).symbol
    z = zero_sym(R)
    return forall_in(S) do a, ctx_a
        divides_formula(R, a, apply_term(z, a; context=ctx_a); context=ctx_a)
    end
end

"""
    prove_divides_zero(theory::TheorySnapshot, R::Ring; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem over any `Ring`: `∀a ∈ R, Divides(a, 0(a))` (witnessed by `q = 0(a)`
using `prove_ring_right_zero_absorption`: `a · 0 = 0`).
"""
function prove_divides_zero(
        theory::TheorySnapshot,
        R::Ring;
        key::String = "$(operation_key(multiplicative_operation(R))).divides_zero",
        name::String = "Every element divides zero in any Ring (a | 0)")
    theory, add_lc = prove_left_cancellation(theory, R.additive.group)
    theory, rz_thm = prove_ring_right_zero_absorption(theory, R, add_lc)
    R_car = algebra_carrier(R)
    S = R_car.symbol
    mul_op = multiplicative_operation(R)
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym
    am = R.additive.group.monoid
    z = am.identity_sym

    target = divides_zero_formula(R)
    prems = (
        AdmissionAssumptionPremise(R_car.trans_ref),
        _premise_for(am.identity_constant),
        TheoremPremise(declaration_ref(rz_thm)),
    )

    bt = _CertBuilder()
    av = ParameterTerm("dz_a", ObjectKind)
    pv = ParameterTerm("dz_p", ObjectKind)
    ctx_ap = FormationContext(membership_formula(av, S), membership_formula(pv, P))

    # prems: 1=trans, 2=z_const, 3=rz_thm
    # hyps:  4=a∈S, 5=p∈P, 6=(m1(p)=a ∧ m2(p)=0(a))
    za = apply_term(z, av; context=ctx_ap)
    m1p = apply_term(m1, pv; context=ctx_ap)
    m2p = apply_term(m2, pv; context=ctx_ap)
    zm1p = apply_term(z, m1p; context=ctx_ap)
    mp = apply_term(mul, pv; context=ctx_ap)

    h_eq2 = _and_r!(bt, _hyp!(bt, 6))   # m2(p) = 0(a)
    h_za_zm1p = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), av), m1p)
    h_zm1p_za = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), m1p), av)
    h_m2_zm1p = _eq_trans!(bt, _hyp!(bt, 1), m2p, za, zm1p, h_eq2, h_za_zm1p)
    h_mp_zm1p = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), pv), h_m2_zm1p)
    h_mp_za = _eq_trans!(bt, _hyp!(bt, 1), mp, zm1p, za, h_mp_zm1p, h_zm1p_za)

    fa_a = target
    ex_q = substitute_bound(fa_a.body, av)
    fa_p = substitute_bound(ex_q.body, za)
    imp_f = substitute_bound(fa_p.body, pv)

    node = _forall_intro!(bt, fa_a, av,
        _exists_intro!(bt, ex_q, za,
            _forall_intro!(bt, fa_p, pv,
                _imp_intro!(bt, imp_f.antecedent, h_mp_za))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    divides_sum_formula(R::Ring)

Formula (core distributivity lemma for Bézout GCD optimality):
    `∀c ∈ R, ∀pa ∈ P_add, (Divides(c, a1(pa)) ∧ Divides(c, a2(pa))) ⇒ Divides(c, add(pa))`
"""
function divides_sum_formula(R::Ring)
    S = algebra_carrier(R).symbol
    add_op = additive_operation(R)
    PA = add_op.presentation.product_carrier.symbol
    a1 = add_op.presentation.proj1_sym
    a2 = add_op.presentation.proj2_sym
    add = add_op.op_sym
    return forall_in(S) do c, ctx_c
        forall_in(PA; context=ctx_c) do pa, ctx_pa
            implies_formula(
                and_formula(
                    divides_formula(R, c, apply_term(a1, pa; context=ctx_pa); context=ctx_pa),
                    divides_formula(R, c, apply_term(a2, pa; context=ctx_pa); context=ctx_pa)
                ),
                divides_formula(R, c, apply_term(add, pa; context=ctx_pa); context=ctx_pa)
            )
        end
    end
end

"""
    prove_divides_sum(theory::TheorySnapshot, R::Ring; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem over any `Ring`:
If `c | a` and `c | b`, then `c | (a + b)` (witnessed by `q = q1 + q2` via left distributivity
`c · (q1 + q2) = (c · q1) + (c · q2) = a + b`).
"""
function prove_divides_sum(
        theory::TheorySnapshot,
        R::Ring;
        key::String = "$(operation_key(multiplicative_operation(R))).divides_sum",
        name::String = "Common divisor divides sum in any Ring (c|a ∧ c|b ⇒ c|(a+b))")
    R_car = algebra_carrier(R)
    S = R_car.symbol
    add_op = additive_operation(R)
    PA = add_op.presentation.product_carrier.symbol
    a1 = add_op.presentation.proj1_sym
    a2 = add_op.presentation.proj2_sym
    add = add_op.op_sym

    mul_op = multiplicative_operation(R)
    PM = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym
    m2 = mul_op.presentation.proj2_sym
    mul = mul_op.op_sym

    target = divides_sum_formula(R)
    prems = (
        AdmissionAssumptionPremise(R_car.sym_ref),                        # 1: sym
        AdmissionAssumptionPremise(R_car.trans_ref),                      # 2: trans
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_exists)),  # 3: add_pair_exists
        TopLevelAxiomPremise(declaration_ref(add_op.presentation.pair_unique)),  # 4: add_pair_unique
        AdmissionAssumptionPremise(add_op.op_resp_ref),                   # 5: add_resp
        TopLevelAxiomPremise(declaration_ref(mul_op.presentation.pair_exists)),  # 6: mul_pair_exists
        _premise_for(R.left_distributivity),                              # 7: left_distrib
    )

    bt = _CertBuilder()
    cv  = ParameterTerm("ds_c", ObjectKind)
    pav = ParameterTerm("ds_pa", ObjectKind)
    q1v = ParameterTerm("ds_q1", ObjectKind)
    q2v = ParameterTerm("ds_q2", ObjectKind)
    pqv = ParameterTerm("ds_pq", ObjectKind)
    pv  = ParameterTerm("ds_p", ObjectKind)
    p1v = ParameterTerm("ds_p1", ObjectKind)
    p2v = ParameterTerm("ds_p2", ObjectKind)
    prv = ParameterTerm("ds_pr", ObjectKind)

    ctx = FormationContext(
        membership_formula(cv, S), membership_formula(pav, PA),
        membership_formula(q1v, S), membership_formula(q2v, S),
        membership_formula(pqv, PA), membership_formula(pv, PM),
        membership_formula(p1v, PM), membership_formula(p2v, PM),
        membership_formula(prv, PA))

    a_t    = apply_term(a1, pav; context=ctx)
    b_t    = apply_term(a2, pav; context=ctx)
    ab_t   = apply_term(add, pav; context=ctx)
    a1pq   = apply_term(a1, pqv; context=ctx)
    a2pq   = apply_term(a2, pqv; context=ctx)
    q_t    = apply_term(add, pqv; context=ctx)
    m1p    = apply_term(m1, pv; context=ctx)
    m2p    = apply_term(m2, pv; context=ctx)
    mp     = apply_term(mul, pv; context=ctx)
    m1p1   = apply_term(m1, p1v; context=ctx)
    m2p1   = apply_term(m2, p1v; context=ctx)
    mp1    = apply_term(mul, p1v; context=ctx)
    m1p2   = apply_term(m1, p2v; context=ctx)
    m2p2   = apply_term(m2, p2v; context=ctx)
    mp2    = apply_term(mul, p2v; context=ctx)
    a1pr   = apply_term(a1, prv; context=ctx)
    a2pr   = apply_term(a2, prv; context=ctx)
    addpr  = apply_term(add, prv; context=ctx)

    # Hypothesis indices inside all binders:
    # 1..7   = prems
    # 8      = c ∈ S
    # 9      = pa ∈ PA
    # 10     = Divides(c, a) ∧ Divides(c, b)
    # 11     = q1 ∈ S, 12 = body(q1)
    # 13     = q2 ∈ S, 14 = body(q2)
    # 15     = pq ∈ PA, 16 = (a1(pq)=q1 ∧ a2(pq)=q2)
    # 17     = p ∈ PM,  18 = (m1(p)=c ∧ m2(p)=add(pq))
    # 19     = p1 ∈ PM, 20 = (m1(p1)=c ∧ m2(p1)=q1)
    # 21     = p2 ∈ PM, 22 = (m1(p2)=c ∧ m2(p2)=q2)
    # 23     = pr ∈ PA, 24 = (a1(pr)=mul(p1) ∧ a2(pr)=mul(p2))

    h_pq_eqs = _hyp!(bt, 16)
    h_pq1 = _and_l!(bt, h_pq_eqs); h_pq2 = _and_r!(bt, h_pq_eqs)
    h_p_eqs = _hyp!(bt, 18)
    h_p1_eq = _and_l!(bt, h_p_eqs); h_p2_eq = _and_r!(bt, h_p_eqs)
    h_p1_eqs = _hyp!(bt, 20)
    h_p1_1 = _and_l!(bt, h_p1_eqs); h_p1_2 = _and_r!(bt, h_p1_eqs)
    h_p2_eqs = _hyp!(bt, 22)
    h_p2_1 = _and_l!(bt, h_p2_eqs); h_p2_2 = _and_r!(bt, h_p2_eqs)
    h_pr_eqs = _hyp!(bt, 24)
    h_pr1 = _and_l!(bt, h_pr_eqs); h_pr2 = _and_r!(bt, h_pr_eqs)

    # mul(p1) = a and mul(p2) = b
    h_mp1_a = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 12), p1v), h_p1_eqs)
    h_mp2_b = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 14), p2v), h_p2_eqs)

    # Left distributivity premises
    h_c_m1p = _eq_sym!(bt, _hyp!(bt, 1), m1p, cv, h_p1_eq)
    h_m1p1_m1p = _eq_trans!(bt, _hyp!(bt, 2), m1p1, cv, m1p, h_p1_1, h_c_m1p)
    h_q1_a1pq = _eq_sym!(bt, _hyp!(bt, 1), a1pq, q1v, h_pq1)
    h_m2p1_a1pq = _eq_trans!(bt, _hyp!(bt, 2), m2p1, q1v, a1pq, h_p1_2, h_q1_a1pq)
    h_m1p2_m1p = _eq_trans!(bt, _hyp!(bt, 2), m1p2, cv, m1p, h_p2_1, h_c_m1p)
    h_q2_a2pq = _eq_sym!(bt, _hyp!(bt, 1), a2pq, q2v, h_pq2)
    h_m2p2_a2pq = _eq_trans!(bt, _hyp!(bt, 2), m2p2, q2v, a2pq, h_p2_2, h_q2_a2pq)

    h_ld = _forall_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _forall_elim!(bt,
        _hyp!(bt, 7), pqv), pv), p1v), p2v), prv)
    h_ld_ant = _and_intro!(bt,
        _and_intro!(bt, h_p2_eq, _and_intro!(bt, h_m1p1_m1p, h_m2p1_a1pq)),
        _and_intro!(bt, _and_intro!(bt, h_m1p2_m1p, h_m2p2_a2pq), h_pr_eqs))
    h_mp_addpr = _imp_elim!(bt, h_ld, h_ld_ant)

    # add(pr) = add(pa) via _op_congruence!
    h_a1pr_a = _eq_trans!(bt, _hyp!(bt, 2), a1pr, mp1, a_t, h_pr1, h_mp1_a)
    h_a2pr_b = _eq_trans!(bt, _hyp!(bt, 2), a2pr, mp2, b_t, h_pr2, h_mp2_b)
    h_addpr_ab = _op_congruence!(bt, _hyp!(bt, 4), _hyp!(bt, 5), prv, pav, h_a1pr_a, h_a2pr_b)

    # mul(p) = add(pr) = add(pa)
    h_mp_ab = _eq_trans!(bt, _hyp!(bt, 2), mp, addpr, ab_t, h_mp_addpr, h_addpr_ab)

    # Close inner existentials: pr, p2, p1
    h_ex_pr = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), mp1), mp2)
    n_pr = _exists_elim!(bt, h_ex_pr, prv, h_mp_ab)

    h_ex_p2 = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 6), cv), q2v)
    n_p2 = _exists_elim!(bt, h_ex_p2, p2v, n_pr)

    h_ex_p1 = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 6), cv), q1v)
    n_p1 = _exists_elim!(bt, h_ex_p1, p1v, n_p2)

    # Reconstruct formulas for intro nodes
    fa_c = target
    fa_pa = substitute_bound(fa_c.body, cv)
    imp_f = substitute_bound(fa_pa.body, pav)
    ex_q = imp_f.consequent
    fa_p = substitute_bound(ex_q.body, q_t)
    imp_p = substitute_bound(fa_p.body, pv)

    n_p = _forall_intro!(bt, fa_p, pv, _imp_intro!(bt, imp_p.antecedent, n_p1))
    n_q = _exists_intro!(bt, ex_q, q_t, n_p)

    # Close outer existentials: pq, q2, q1
    h_ex_pq = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), q1v), q2v)
    n_pq = _exists_elim!(bt, h_ex_pq, pqv, n_q)

    h_div_b = _and_r!(bt, _hyp!(bt, 10))
    n_q2 = _exists_elim!(bt, h_div_b, q2v, n_pq)

    h_div_a = _and_l!(bt, _hyp!(bt, 10))
    n_q1 = _exists_elim!(bt, h_div_a, q1v, n_q2)

    node = _forall_intro!(bt, fa_c, cv,
        _forall_intro!(bt, fa_pa, pav,
            _imp_intro!(bt, imp_f.antecedent, n_q1)))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end
