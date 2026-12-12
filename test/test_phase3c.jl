# Algebra Phase 3C Comprehensive Test Suite
# Covers:
# 1. Generic CoefficientDomain traits, VerifiedRingDomain (ℤ/4ℤ), EffectiveFractionFieldDomain
# 2. Univariate Polynomial Rings R[x]: variable identity, formal vs. function distinction,
#    zero polynomial (-Inf degree), zero-divisor degree & non-constant units in (ℤ/4ℤ)[x],
#    ExactUnivariatePoly bridge, Horner & matrix evaluation, negative tests
# 3. Property-Driven Polynomial Division & Pseudo-Division + independent verification
# 4. Unified Euclidean Domains (ℤ and K[x]), Extended GCD, Bézout identity, edge cases & budget
# 5. Principal Ideals in K[x], PID/UFD/Bézout hierarchy, ℤ[x] non-PID counterexample (2, x),
#    Integer Content, Primitive Parts & Gauss's Lemma Bridge (ℤ[x] ↔ ℚ[x])
# 6. Irreducibility, Square-Free Decomposition (char 0 & char p), Rabin Test,
#    Rational/Integer/Finite-Field Factorization, Polynomial Quotient Rings K[x]/(f)
# 7. Multivariate Polynomials R[x₁,...,x_n], Lex/GrLex, Partial Derivatives, Noncommutative refusal, ScalarPoly bridge
# 8. Rational Function Fields K(x) & K(x, y), Original Denominator Restrictions,
#    RationalFunctionDomain <: CoefficientDomain, GEN4C Symbolic Linear Solving,
#    Exact Symbolic Resolvent G(z) = (zI - H)⁻¹ & Parametric G(z, t) = (zI - H(t))⁻¹
# 9. GEN4D Spectral Bridge (χ_A factorization, m_A | χ_A, QuadraticFieldElement link)
# 10. Formal KernelChecked Divisibility Theorems (prove_divides_reflexive, prove_divides_zero, prove_divides_sum)
# 11. Post-Freeze Unknown User-Defined Field 𝔽₄ Generativity Test (char=2, order=4)

using Test
using SetSemantics
using Algebra

# Helper to build ℤ/nℤ RingRoleBindings for Phase 3A -> VerifiedRingDomain testing
function _make_zn_bindings(n::Int)
    t = TheorySnapshot(SemanticSetCore())
    t, car = algebraic_carrier(t, "test3c.Z$(n)", "ℤ/$(n)ℤ")
    t, add_op = binary_operation(t, car, "test3c.Z$(n).add", "+")
    t, mul_op = binary_operation(t, car, "test3c.Z$(n).mul", "*")
    elems = collect(0:(n - 1))
    ec = finite_carrier_representation(t, car, elems)
    add_dict = Dict((a, b) => mod(a + b, n) for a in elems, b in elems)
    mul_dict = Dict((a, b) => mod(a * b, n) for a in elems, b in elems)
    eff_add = finite_operation_table(t, add_op, [ec, ec], ec, add_dict)
    eff_mul = finite_operation_table(t, mul_op, [ec, ec], ec, mul_dict)
    return ring_role_bindings(ec, eff_add, eff_mul, 0; one_val=1, has_one=true, ring_name="ℤ/$(n)ℤ")
end

@testset "Algebra Phase 3C: Polynomial Rings, Euclidean Domains, Factorization & Rational Function Fields" begin

    @testset "1. Univariate Polynomial Rings, Identities, Formal vs. Function & Zero Divisors" begin
        Qx1 = polynomial_ring(RationalDomain(); generators=[:x])
        Qx2 = polynomial_ring(RationalDomain(); generators=[:x])
        x1 = generator(Qx1, :x)
        x2 = generator(Qx2, :x)

        # Distinct polynomial rings with same display name :x cannot be silently mixed!
        @test Qx1 != Qx2
        @test Qx1.var != Qx2.var
        @test_throws ArgumentError (x1 + x2)
        @test_throws ArgumentError (x1 * x2)

        # Different coefficient domains cannot be mixed
        Zx = polynomial_ring(IntegerDomain(); generators=[:x])
        xz = generator(Zx, :x)
        @test_throws ArgumentError (x1 + xz)

        # Negative exponents and silent Float64 coercion strictly rejected
        @test_throws ArgumentError univariate_poly_from_terms(Qx1, [-1 => 1])
        @test_throws ArgumentError (x1^(-1))
        @test_throws ArgumentError univariate_poly(Qx1, [1.5, 2.0])
        @test_throws ArgumentError univariate_poly(Zx, [1.0])

        # Zero polynomial degree convention (-Inf) vs non-zero constants (0)
        z0 = poly_zero(Qx1)
        @test poly_iszero(z0)
        @test poly_degree_or_neg_inf(z0) == -Inf
        @test poly_degree(z0) == -1
        @test poly_degree(poly_one(Qx1)) == 0
        @test poly_is_constant(poly_const(Qx1, 5))
        @test !poly_is_constant(x1)
        @test !Qx1.is_field   # K[x] is NOT a field

        # Formal polynomial vs. polynomial function in 𝔽₂[x]: x² - x != 0 yet p(a) == 0 ∀a ∈ 𝔽₂
        F2 = FiniteFieldPrimeDomain(2)
        F2x = polynomial_ring(F2; generators=[:x])
        xf2 = generator(F2x, :x)
        p_f2 = xf2^2 - xf2
        @test !poly_iszero(p_f2)
        @test poly_degree(p_f2) == 2
        @test poly_eval(p_f2, 0) == 0 && poly_eval(p_f2, 1) == 0
        @test poly_function_equal_on_finite_domain(p_f2, poly_zero(F2x))
        @test p_f2 != poly_zero(F2x)

        # Ring with zero divisors: R = ℤ/4ℤ via VerifiedRingDomain
        rep_z4 = inspect_ring_properties(_make_zn_bindings(4))
        @test rep_z4.ring_axioms.status == :VERIFIED
        @test rep_z4.is_integral_domain.status == :REFUTED
        @test rep_z4.is_field.status == :REFUTED
        Z4_dom = effective_ring_domain(rep_z4; name="ℤ/4ℤ")
        @test !coeff_is_integral_domain(Z4_dom)
        @test !coeff_is_field(Z4_dom)
        Z4x = polynomial_ring(Z4_dom; generators=[:x])
        @test !Z4x.is_integral_domain
        x4 = generator(Z4x, :x)
        # (2x) != 0 yet (2x)² = 0 (deg(pq) != deg(p) + deg(q)!)
        p_zd = 2 * x4
        @test !poly_iszero(p_zd)
        @test poly_iszero(p_zd * p_zd)
        # Non-constant unit polynomial: (1 + 2x)² = 1 in (ℤ/4ℤ)[x]!
        u_nc = 1 + 2 * x4
        @test !poly_is_constant(u_nc)
        @test u_nc * u_nc == poly_one(Z4x)

        # Lossless ExactUnivariatePoly bridge & matrix evaluation
        p_test = 3 * x1^2 - 2 * x1 + 5
        ep = to_exact_univariate_poly(p_test)
        @test from_exact_univariate_poly(Qx1, ep) == p_test
        A = [1 2; 0 3]
        pA = eval_matrix_poly(p_test, A)
        # p(A) = 3*A^2 - 2*A + 5*I = 3*[1 8; 0 9] - [2 4; 0 6] + [5 0; 0 5] = [6 20; 0 26]
        @test pA == Rational{BigInt}[6 20; 0 26]
    end

    @testset "2. Property-Driven Polynomial Division & Pseudo-Division" begin
        Qx = polynomial_ring(RationalDomain(); generators=[:x])
        x = generator(Qx, :x)
        f = x^4 - 1
        g = x^3 - 1
        ev = poly_divrem_verified(f, g)
        @test ev.status == :VERIFIED
        @test ev.quotient == x
        @test ev.remainder == x - 1
        @test verify_polynomial_division(ev).verified

        # Division by zero polynomial refused
        ev_zero = poly_divrem_verified(f, poly_zero(Qx))
        @test ev_zero.status == :INVALID_INPUT
        @test !verify_polynomial_division(ev_zero).verified

        # General commutative unital ring ℤ[x]: monic divisor succeeds, non-unit lc refused!
        Zx = polynomial_ring(IntegerDomain(); generators=[:x])
        xz = generator(Zx, :x)
        ev_monic = poly_divrem_verified(xz^3 + 2 * xz + 5, xz - 1)
        @test ev_monic.status == :VERIFIED
        @test verify_polynomial_division(ev_monic).verified
        @test ev_monic.remainder == poly_const(Zx, 8)

        # Negative test: dividing x by 2x in ℤ[x] MUST be refused (no silent 1/2!)
        ev_nonunit = poly_divrem_verified(xz, 2 * xz)
        @test ev_nonunit.status == :UNSUPPORTED
        @test_throws DomainError poly_divrem(xz, 2 * xz)

        # Pseudo-division in ℤ[x]: lc(g)^k * f = q * g + r
        pdiv = poly_pseudo_divrem(xz^3 + xz + 1, 2 * xz + 1)
        @test pdiv.status == :VERIFIED
        @test pdiv.scaling_exponent == 3
        @test pdiv.scaling_factor == BigInt(8)
        @test verify_pseudo_division(pdiv).verified

        # Tampered division evidence rejected by independent verifier
        bad_ev = PolynomialDivisionEvidence(
            :VERIFIED, Qx.fingerprint, "Q", f, g, x + 1, x - 1, Rational{BigInt}(1),
            "tampered", 1, "fake")
        @test !verify_polynomial_division(bad_ev).verified
    end

    @testset "3. Unified Euclidean Domains (ℤ and K[x]), Extended GCD & Bézout" begin
        # ℚ[x]: gcd(x⁴ - 1, x³ - 1) = x - 1
        Qx = polynomial_ring(RationalDomain(); generators=[:x])
        x = generator(Qx, :x)
        eg = extended_gcd(x^4 - 1, x^3 - 1)
        @test eg.status == :VERIFIED
        @test eg.gcd_val == x - 1
        @test verify_gcd_evidence(eg).verified

        # Unified Euclidean algorithm on ℤ
        egz = extended_gcd(252, 105)
        @test egz.status == :VERIFIED
        @test egz.gcd_val == BigInt(21)
        @test verify_gcd_evidence(egz).verified
        egz_neg = extended_gcd(-48, 18)
        @test egz_neg.gcd_val == BigInt(6)
        @test verify_gcd_evidence(egz_neg).verified

        # Edge cases: gcd(0, 0), gcd(f, 0), gcd(0, g), coprime, repeated factors
        @test extended_gcd(poly_zero(Qx), poly_zero(Qx)).gcd_val == poly_zero(Qx)
        @test verify_gcd_evidence(extended_gcd(poly_zero(Qx), poly_zero(Qx))).verified
        @test extended_gcd(2 * x + 4, poly_zero(Qx)).gcd_val == x + 2
        @test extended_gcd(poly_zero(Qx), 3 * x - 6).gcd_val == x - 2
        @test extended_gcd(x^2 + 1, x + 1).gcd_val == poly_one(Qx)

        # Budget limit returns :RESOURCE_LIMIT (never fakes partial remainder as GCD!)
        eg_lim = extended_gcd(x^4 - 1, x^3 - 1; max_steps=1)
        @test eg_lim.status == :RESOURCE_LIMIT
        @test eg_lim.gcd_val === nothing
        @test !verify_gcd_evidence(eg_lim).verified

        # Non-Euclidean ring ℤ[x] strictly rejected by extended_gcd
        Zx = polynomial_ring(IntegerDomain(); generators=[:x])
        xz = generator(Zx, :x)
        @test_throws ArgumentError extended_gcd(poly_const(Zx, 2), xz)
    end

    @testset "4. Principal Ideals, ℤ[x] Non-PID Counterexample, Content & Gauss Bridge" begin
        Qx = polynomial_ring(RationalDomain(); generators=[:x])
        x = generator(Qx, :x)
        pi_ev = principalize_ideal(x^4 - 1, x^3 - 1)
        @test pi_ev.status == :VERIFIED
        @test verify_principal_ideal_evidence(pi_ev).verified
        @test is_in_principal_ideal(x^2 - 1, pi_ev.principal_ideal).member == :YES
        @test is_in_principal_ideal(x^2 + 1, pi_ev.principal_ideal).member == :NO

        # Structural hierarchy & ℤ[x] non-PID counterexample (2, x)
        @test !RING_HIERARCHY_CONTRACTS[:ufd_vs_pid].equivalent
        @test !RING_HIERARCHY_CONTRACTS[:bezout_vs_pid].equivalent
        @test !RING_HIERARCHY_CONTRACTS[:gcd_domain_vs_bezout].equivalent
        Zx = polynomial_ring(IntegerDomain(); generators=[:x])
        cex = verify_zx_not_pid_counterexample(Zx)
        @test cex.verified
        @test cex.refused_bezout

        # Content & primitive part
        xz = generator(Zx, :x)
        h = 6 * xz^2 + 9 * xz + 3
        @test poly_content(h) == BigInt(3)
        pp = primitive_part(h)
        @test pp.content == BigInt(3)
        @test pp.primitive_part == 2 * xz^2 + 3 * xz + 1
        @test verify_primitive_part(pp).verified
        @test is_primitive_poly(pp.primitive_part)
        @test !is_primitive_poly(h)

        # Negative leading coeff & zero polynomial content
        pp_neg = primitive_part(-4 * xz - 6; positive_leading=true)
        @test pp_neg.content == BigInt(-2)
        @test pp_neg.primitive_part == 2 * xz + 3
        @test verify_primitive_part(pp_neg).verified
        @test poly_content(poly_zero(Zx)) == BigInt(0)

        # Gauss's Lemma computational instance check
        g1 = 2 * xz + 3
        g2 = 3 * xz^2 - 5 * xz + 1
        gl = verify_gauss_lemma_instance(g1, g2)
        @test gl.verified && gl.both_primitive && gl.product_primitive && gl.scope == :computational_instance

        # ℤ[x] ↔ ℚ[x] denominator clearing
        fq = poly_const(Qx, Rational{BigInt}(3, 2)) * x^2 + poly_const(Qx, Rational{BigInt}(9, 4)) * x
        cl = clear_denominators_to_zx(Zx, fq)
        @test poly_smul(cl.rational_scale, embed_zx_to_qx(Qx, cl.primitive_zx)) == fq
    end

    @testset "5. Irreducibility, Square-Free (Char 0 & Char p), Factorization & Quotients" begin
        Qx = polynomial_ring(RationalDomain(); generators=[:x])
        x = generator(Qx, :x)

        # Irreducible & reducible benchmarks in ℚ[x]
        @test check_irreducibility(x^2 - 2).status == :IRREDUCIBLE
        @test check_irreducibility(x^3 - 2).status == :IRREDUCIBLE

        f_x4m1 = factor_polynomial(x^4 - 1)
        @test f_x4m1.status == :COMPLETE_IRREDUCIBLE
        @test verify_factorization(f_x4m1).complete_irreducible
        @test length(f_x4m1.factors) == 3

        # Crucial negative trap: x⁴ + 4 has NO rational roots yet is REDUCIBLE = (x²-2x+2)(x²+2x+2)!
        f_sg = factor_polynomial(x^4 + 4)
        @test f_sg.status == :COMPLETE_IRREDUCIBLE
        @test verify_factorization(f_sg).complete_irreducible
        @test length(f_sg.factors) == 2
        @test check_irreducibility(x^4 + 4).status == :REDUCIBLE

        # Repeated factors in char 0: (x-1)³(x+2)²
        f_rep0 = factor_polynomial((x - 1)^3 * (x + 2)^2)
        @test verify_factorization(f_rep0).complete_irreducible
        @test Set(f_rep0.factors) == Set([(x - 1, 3), (x + 2, 2)])

        # Eisenstein criterion in ℤ[x]
        Zx = polynomial_ring(IntegerDomain(); generators=[:x])
        xz = generator(Zx, :x)
        eis = check_eisenstein_criterion(xz^5 - 2 * xz + 2)
        @test eis.status == :IRREDUCIBLE && eis.details[:prime] == BigInt(2)
        f_int = factor_polynomial(6 * xz^2 - 6)
        @test verify_factorization(f_int).complete_irreducible && f_int.unit_factor == BigInt(6)

        # High-degree without Eisenstein: honestly marked :PARTIAL / :UNKNOWN (never falsely irreducible!)
        f_deg6 = factor_polynomial((x^2 + 1) * (x^4 + x + 1) + poly_const(Qx, 1) - poly_const(Qx, 1))
        # x^6 + x^4 + x^3 + x^2 + x + 1 has no rational roots? Wait: at x=-1 it's 1+1-1+1-1+1=2 !=0; at x=1 it's 6.
        # Even simpler: (x^2 + 1)^2 * (x^2 + 2) - let's test an uncertified degree-6 polynomial x^6 + x + 1:
        f_uncert = factor_polynomial(x^6 + x + 1)
        @test f_uncert.status == :PARTIAL
        v_uncert = verify_factorization(f_uncert)
        @test v_uncert.verified
        @test !v_uncert.complete_irreducible

        # Positive characteristic 𝔽₂[x]: x⁴ + x² + 1 = (x² + x + 1)² where derivative is 0!
        F2x = polynomial_ring(FiniteFieldPrimeDomain(2); generators=[:x])
        t = generator(F2x, :x)
        p_ch2 = t^4 + t^2 + 1
        @test poly_iszero(poly_derivative(p_ch2))
        f_ch2 = factor_polynomial(p_ch2)
        @test f_ch2.status == :COMPLETE_IRREDUCIBLE
        @test verify_factorization(f_ch2).complete_irreducible
        @test f_ch2.factors == [(t^2 + t + 1, 2)]

        # 𝔽₅[x]: complete factorization & Rabin irreducibility
        F5x = polynomial_ring(FiniteFieldPrimeDomain(5); generators=[:x])
        u = generator(F5x, :x)
        @test check_irreducibility(u^2 + 2).status == :IRREDUCIBLE
        @test check_irreducibility(u^2 + 1).status == :REDUCIBLE   # (u-2)(u-3) in 𝔽₅
        f_f5 = factor_polynomial(u^5 - u)
        @test verify_factorization(f_f5).complete_irreducible
        @test length(f_f5.factors) == 5

        # Polynomial quotient ring 𝔽₂[x]/(x² + x + 1) (field) vs 𝔽₂[x]/(x² + 1) (non-field)
        Q_irred = poly_quotient_ring(t^2 + t + 1)
        @test Q_irred.is_field_verified
        inv_x = poly_mod_inv(Q_irred, t)
        @test inv_x.invertible && inv_x.inverse == t + 1

        Q_red = poly_quotient_ring(t^2 + 1)
        @test !Q_red.is_field_verified
        inv_zd = poly_mod_inv(Q_red, t + 1)
        @test !inv_zd.invertible   # (x + 1) is a zero divisor in 𝔽₂[x]/(x² + 1)!
    end

    @testset "6. Multivariate Polynomials, Noncommutative Refusal & ScalarPoly Bridge" begin
        Pxy = polynomial_ring(RationalDomain(); generators=[:x, :y])
        @test !Pxy.is_pid && !Pxy.is_euclidean
        xm = generator(Pxy, :x)
        ym = generator(Pxy, :y)
        p = xm^2 * ym + 3 * ym^2 - 2
        @test total_degree(p) == 3
        @test partial_degree(p, :x) == 2
        @test partial_degree(p, :y) == 2
        @test partial_derivative(p, :x) == 2 * xm * ym
        @test partial_derivative(p, :y) == xm^2 + 6 * ym
        @test mv_eval(p, Dict(:x => 2, :y => 3)) == Rational{BigInt}(4 * 3 + 27 - 2)
        @test leading_monomial(p, PolyLexOrder()) == [2, 1]

        # ScalarPoly lossless bridge
        sp = to_scalar_poly(p)
        @test from_scalar_poly(Pxy, sp) == p

        # Noncommutative target refusal: matrices A, B with A*B != B*A rejected!
        A_nc = Rational{BigInt}[0 1; 0 0]
        B_nc = Rational{BigInt}[0 0; 1 0]
        @test_throws ArgumentError mv_eval_algebra(
            xm * ym, +, *, ==,
            zeros(Rational{BigInt}, 2, 2), Rational{BigInt}[1 0; 0 1],
            c -> c * Rational{BigInt}[1 0; 0 1], [A_nc, B_nc])
    end

    @testset "7. Rational Function Fields, GEN4C Symbolic Solver & Exact Resolvent" begin
        Qx = polynomial_ring(RationalDomain(); generators=[:x])
        x = generator(Qx, :x)
        Fx = fraction_field(Qx)

        # Zero denominator strictly rejected
        @test_throws DomainError rational_function(Fx, x, poly_zero(Qx))

        # (x² - 1)/(x - 1) == x + 1 in ℚ(x), yet original denominator x - 1 preserved!
        r = rational_function(Fx, x^2 - 1, x - 1)
        @test r == rational_function(Fx, x + 1)
        @test r.num == x + 1 && r.den == poly_one(Qx)
        @test any(d -> d == x - 1, r.original_denominators)

        # Formal nonzero vs. pointwise evaluation at x = 1
        ev_at_1 = eval_rational_function(r, 1; check_original_denominators=true)
        @test ev_at_1.status == :REMOVABLE_SINGULARITY && ev_at_1.value == Rational{BigInt}(2)
        ev_at_2 = eval_rational_function(r, 2)
        @test ev_at_2.status == :DEFINED && ev_at_2.value == Rational{BigInt}(3)
        r_pole = rf_inv(rational_function(Fx, x - 1))
        @test eval_rational_function(r_pole, 1).status == :UNDEFINED_POLE

        # Non-integral-domain polynomial ring (ℤ/4ℤ)[x] refused by fraction_field
        Z4_dom = effective_ring_domain(inspect_ring_properties(_make_zn_bindings(4)))
        Z4x = polynomial_ring(Z4_dom; generators=[:x])
        @test_throws ArgumentError fraction_field(Z4x)

        # Symbolic linear solve: α*x = β over ℚ(α, β) records generic scope & pivot condition α ≠ 0
        Pab = polynomial_ring(RationalDomain(); generators=[:α, :β])
        α = generator(Pab, :α); β = generator(Pab, :β)
        Fab = fraction_field(Pab)
        sol_ab = solve_symbolic_linear_system(Fab, reshape([α], 1, 1), [β])
        @test sol_ab.status == :UNIQUE_SOLUTION
        @test sol_ab.verified
        @test sol_ab.solution_scope == :generic_rational_function_solution
        @test sol_ab.solve_result.solution_space.particular[1] == rational_function(Fab, β, α)
        @test any(p -> p == α, sol_ab.pivot_nonzero_conditions)

        # Exact Symbolic Resolvent G(z) = (zI - H)⁻¹ for H = [2 1; 1 3]
        H = [2 1; 1 3]
        res = compute_resolvent(H, RationalDomain(); var=:z)
        @test res.status == :VERIFIED
        @test verify_resolvent(res).verified
        Pz = res.field.poly_ring
        z = generator(Pz, :z)
        denom = z^2 - 5 * z + 5
        @test res.resolvent[1, 1] == rational_function(res.field, z - 3, denom)
        @test res.resolvent[1, 2] == rational_function(res.field, poly_one(Pz), denom)
        @test res.resolvent[2, 1] == rational_function(res.field, poly_one(Pz), denom)
        @test res.resolvent[2, 2] == rational_function(res.field, z - 2, denom)

        # Parametric Resolvent G(z, t) = (zI - H(t))⁻¹ for H(t) = [t 1; 1 -t] over ℚ(z, t)
        Pzt = polynomial_ring(RationalDomain(); generators=[:z, :t])
        zm = generator(Pzt, :z); tm = generator(Pzt, :t)
        Fzt = fraction_field(Pzt)
        Mzt = [zm - tm  mv_const(Pzt, -1); mv_const(Pzt, -1)  zm + tm]
        res_zt = compute_parametric_resolvent(Fzt, Mzt)
        @test res_zt.status == :VERIFIED
        @test verify_resolvent(res_zt).verified
        d_zt = zm^2 - tm^2 - 1
        @test res_zt.resolvent[1, 1] == rational_function(Fzt, zm + tm, d_zt)
        @test res_zt.resolvent[1, 2] == rational_function(Fzt, mv_one(Pzt), d_zt)
        @test res_zt.resolvent[2, 2] == rational_function(Fzt, zm - tm, d_zt)
    end

    @testset "8. GEN4D Spectral Computation Bridge" begin
        # H = [0 13; 1 0]: χ_H(λ) = λ² - 13 irreducible over ℚ -> QuadraticFieldElement ℚ(√13)
        spec = analyze_characteristic_polynomial([0 13; 1 0], RationalDomain(); var=:λ)
        @test spec.status == :COMPLETE_IRREDUCIBLE
        @test spec.factorization_verified
        @test isempty(spec.linear_eigenvalues)
        @test length(spec.quadratic_extensions) == 1
        @test spec.quadratic_extensions[1].radicand == BigInt(13)

        # Minimal polynomial strictly divides characteristic polynomial: I_3
        mdiv = verify_minpoly_divides_charpoly([1 0 0; 0 1 0; 0 0 1], RationalDomain(); var=:λ)
        @test mdiv.verified
        @test poly_degree(mdiv.minpoly) == 1
        @test poly_degree(mdiv.charpoly) == 3
        @test poly_degree(mdiv.quotient) == 2
    end

    @testset "9. Formal KernelChecked Divisibility Theorems (SetSemantics)" begin
        t = TheorySnapshot(SemanticSetCore())
        t, R_car = algebraic_carrier(t, "test3c.formal.R", "R")
        t, add_op = binary_operation(t, R_car, "test3c.formal.add", "+")
        t, mul_op = binary_operation(t, R_car, "test3c.formal.mul", "*")
        add_mag = magma(t, R_car, add_op)
        t, add_sg = declare_semigroup(t, add_mag, "test3c.formal.add_sg", "R+")
        t, add_mon = declare_monoid(t, add_sg, "test3c.formal.add_mon", "R+")
        t, add_grp = declare_group(t, add_mon, "test3c.formal.add_grp", "R+")
        t, add_ag = declare_abelian_group(t, add_grp, "test3c.formal.add_ag", "R+")
        mul_mag = magma(t, R_car, mul_op)
        t, mul_sg = declare_semigroup(t, mul_mag, "test3c.formal.mul_sg", "R*")
        t, rng = declare_ring(t, add_ag, mul_sg, "test3c.formal.ring", "R")
        t, ur = declare_unital_ring(t, rng, "test3c.formal.uring", "R")

        t, th1 = prove_divides_reflexive(t, ur)
        @test th1 isa Theorem
        @test th1.statement == divides_reflexive_formula(ur)

        t, th2 = prove_divides_zero(t, ur.ring)
        @test th2 isa Theorem
        @test th2.statement == divides_zero_formula(ur.ring)

        t, th3 = prove_divides_sum(t, ur.ring)
        @test th3 isa Theorem
        @test th3.statement == divides_sum_formula(ur.ring)
    end

    @testset "10. Post-Freeze User-Defined Unknown Field 𝔽₄ Generativity" begin
        elems = [:zero, :one, :w, :w1]
        idx = Dict(e => i for (i, e) in enumerate(elems))
        add_tbl = [:zero :one :w :w1; :one :zero :w1 :w; :w :w1 :zero :one; :w1 :w :one :zero]
        mul_tbl = [:zero :zero :zero :zero; :zero :one :w :w1; :zero :w :w1 :one; :zero :w1 :one :w]
        t = TheorySnapshot(SemanticSetCore())
        t, F4_car = algebraic_carrier(t, "test3c.F4", "𝔽₄")
        t, add_op = binary_operation(t, F4_car, "test3c.F4.add", "+")
        t, mul_op = binary_operation(t, F4_car, "test3c.F4.mul", "*")
        ec = finite_carrier_representation(t, F4_car, elems)
        eff_add = finite_operation_table(t, add_op, [ec, ec], ec, Dict((a, b) => add_tbl[idx[a], idx[b]] for a in elems, b in elems))
        eff_mul = finite_operation_table(t, mul_op, [ec, ec], ec, Dict((a, b) => mul_tbl[idx[a], idx[b]] for a in elems, b in elems))
        bindings = ring_role_bindings(ec, eff_add, eff_mul, :zero; one_val=:one, has_one=true, ring_name="𝔽₄")
        rep = inspect_ring_properties(bindings)
        @test rep.is_field.status == :VERIFIED

        K = effective_coefficient_domain(rep; name="𝔽₄")
        @test coeff_characteristic(K) == BigInt(2)
        @test coeff_order(K) == BigInt(4)

        P = polynomial_ring(K; generators=[:x])
        x = generator(P, :x)
        w = poly_const(P, :w)
        w2 = poly_const(P, :w1)

        # x⁴ - x splits completely into 4 distinct linear factors over 𝔽₄
        res1 = factor_polynomial(x^4 - x)
        @test verify_factorization(res1).complete_irreducible
        @test length(res1.factors) == 4

        # x² + ω = (x + ω²)² (char 2, derivative = 0, repeated linear factor!)
        res2 = factor_polynomial(x^2 + w)
        @test verify_factorization(res2).complete_irreducible
        @test res2.factors == [(x + w2, 2)]

        # Resolvent over 𝔽₄(z)
        res_f4 = compute_resolvent(Any[:one :w; :w1 :zero], K; var=:z)
        @test verify_resolvent(res_f4).verified
    end

end
