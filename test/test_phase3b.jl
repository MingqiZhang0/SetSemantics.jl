using Test
using SetSemantics
using Algebra

function _p3b_make_zmodn(n::Int; name::String="Z/$(n)Z")
    t = TheorySnapshot(SemanticSetCore())
    t, S_car = algebraic_carrier(t, "p3b_z$(n).S", name)
    t, add_op = binary_operation(t, S_car, "p3b_z$(n).add", "+")
    t, mul_op = binary_operation(t, S_car, "p3b_z$(n).mul", "*")
    t, neg_op = unary_operation(t, S_car, S_car, "p3b_z$(n).neg", "-")
    elems = collect(0:(n-1))
    ec = finite_carrier_representation(t, S_car, elems;
        eq_decider=(x, y) -> mod(x - y, n) == 0 ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> mod(x + y, n))
    eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> mod(x * y, n))
    eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> mod(-x, n))
    return ring_role_bindings(ec, eff_add, eff_mul, 0;
        neg_op=eff_neg, one_val=mod(1, n), has_one=true, ring_name=name)
end

function _p3b_make_formal_comm_ring(prefix::String="p3b_cr")
    t = TheorySnapshot(SemanticSetCore())
    t, R_car = algebraic_carrier(t, "$(prefix).R", "CR $(prefix)")
    t, add_op = binary_operation(t, R_car, "$(prefix).add", "add")
    t, mul_op = binary_operation(t, R_car, "$(prefix).mul", "mul")
    t, add_sg = declare_semigroup(t, magma(t, R_car, add_op), "$(prefix).add_sg", "add sg")
    t, add_mon = declare_monoid(t, add_sg, "$(prefix).add_mon", "add mon")
    t, add_grp = declare_group(t, add_mon, "$(prefix).add_grp", "add grp")
    t, add_ag = declare_abelian_group(t, add_grp, "$(prefix).add_ag", "add ag")
    t, mul_sg = declare_semigroup(t, magma(t, R_car, mul_op), "$(prefix).mul_sg", "mul sg")
    t, r = declare_ring(t, add_ag, mul_sg, "$(prefix).ring", "ring")
    t, ur = declare_unital_ring(t, r, "$(prefix).uring", "unital ring")
    t, cr = declare_commutative_ring(t, ur, "$(prefix).cr", "comm ring")
    return t, cr, ur
end

@testset "Algebra Phase 3B: Localization, Fraction Fields, Prime & Maximal Ideals" begin

    @testset "1. Multiplicative Sets (Positive & Negative Contracts)" begin
        z12 = _p3b_make_zmodn(12)
        z6  = _p3b_make_zmodn(6)
        z5  = _p3b_make_zmodn(5)
        z1  = _p3b_make_zmodn(1; name="ZeroRing")

        # Case B: S = ⟨2⟩ in Z/12Z = {1, 2, 4, 8}
        S2 = generate_multiplicative_set(z12, [2])
        @test S2.evidence.status == :VERIFIED
        @test S2.is_complete_enumeration
        @test Set(S2.elements) == Set([1, 2, 4, 8])
        @test S2.evidence.contains_zero === false
        @test S2.evidence.all_regular === false   # 2, 4, 8 are zero divisors in Z/12Z!
        @test S2.evidence.all_units === false
        @test is_in_multiplicative_set(S2, 4) == :MEMBER
        @test is_in_multiplicative_set(S2, 3) == :NOT_MEMBER

        # Case C: Units of Z/12Z = {1, 5, 7, 11}
        Su = unit_multiplicative_set(z12)
        @test Su.evidence.status == :VERIFIED
        @test Set(Su.elements) == Set([1, 5, 7, 11])
        @test Su.evidence.all_units === true
        @test Su.evidence.all_regular === true

        # Case D: Nonzero elements of field Z/5Z
        Snz5 = nonzero_multiplicative_set(z5)
        @test Snz5.evidence.status == :VERIFIED
        @test Set(Snz5.elements) == Set([1, 2, 3, 4])
        @test Snz5.evidence.all_regular === true

        # Case E: Multiplicative set containing 0: S = {0, 1}
        S0 = multiplicative_set(z12, [0, 1]; name="S_with_zero")
        @test S0.evidence.status == :VERIFIED
        @test S0.evidence.contains_zero === true
        @test_throws ArgumentError multiplicative_set(z12, [0, 1]; require_zero_free=true)

        # Negative tests (Section 71):
        # Missing 1
        ev_no1 = verify_multiplicative_set(z12, [2, 4, 8])
        @test ev_no1.status == :REFUTED
        @test ev_no1.contains_one === false
        @test_throws ArgumentError multiplicative_set(z12, [2, 4, 8])

        # Not closed under multiplication
        ev_unclosed = verify_multiplicative_set(z12, [1, 2])
        @test ev_unclosed.status == :REFUTED
        @test ev_unclosed.closed_under_mul === false
        @test ev_unclosed.witness.product == 4

        # Nonzero elements of Z/6Z are NOT multiplicatively closed (2*3 = 0)
        @test_throws ArgumentError nonzero_multiplicative_set(z6)
        ev_nz6 = verify_multiplicative_set(z6, [1, 2, 3, 4, 5])
        @test ev_nz6.status == :REFUTED
        @test ev_nz6.witness.product == 0

        # Zero ring nonzero_multiplicative_set fails (empty -> missing 1)
        @test_throws ArgumentError nonzero_multiplicative_set(z1)

        # Infinite ring generated set does NOT pretend to be complete
        Z = integer_ring_bindings()
        SZ2 = generate_multiplicative_set(Z, [BigInt(2)])
        @test !SZ2.is_complete_enumeration
        @test SZ2.elements === nothing
        @test is_in_multiplicative_set(SZ2, BigInt(1)) == :MEMBER
        @test is_in_multiplicative_set(SZ2, BigInt(2)) == :MEMBER
        @test is_in_multiplicative_set(SZ2, BigInt(4)) == :UNKNOWN
    end

    @testset "2. General Localization: Z/12Z at S = {1,2,4,8} ≅ Z/3Z, Units, & Zero-in-S" begin
        z12 = _p3b_make_zmodn(12)
        z3  = _p3b_make_zmodn(3)

        # 2a. Core acceptance: Z/12Z at S = {1, 2, 4, 8}
        S2 = generate_multiplicative_set(z12, [2])
        # General relation with zero-divisor witness u=4: (0,1) ~ (3,1) since 4*(0-3) = -12 ≡ 0 mod 12
        w03 = check_fraction_equivalence(S2, 0, 1, 3, 1)
        @test w03.equiv == :EQUAL
        @test w03.mode == :general_witness
        @test w03.witness in (4, 8)
        @test mod(w03.witness * (0 * 1 - 3 * 1), 12) == 0

        L2 = localize(z12, S2)
        @test L2.is_finite_quotient
        @test length(L2.equivalence_classes) == 3
        @test L2.is_zero_ring === false
        @test L2.is_canonical_injective === false
        @test Set(L2.kernel_elements) == Set([0, 3, 6, 9])
        @test verify_localization(L2).status == :VERIFIED

        # Check arithmetic & identity in L2
        f0 = canonical_map(L2, 0)
        f3 = canonical_map(L2, 3)
        @test f0 == f3  # 0/1 = 3/1 in S⁻¹(Z/12Z)
        f2 = canonical_map(L2, 2)
        inv2 = invert_denominator(L2, 2)
        @test f2 * inv2 == canonical_map(L2, 1)
        @test fraction(L2, 1, 2) + fraction(L2, 1, 4) == fraction(L2, 6, 8)

        # Verify genuine isomorphism S⁻¹(Z/12Z) ≅ Z/3Z
        # Map class [a/s] -> a * s⁻¹ mod 3
        iso_fn = cidx -> begin
            a, s = L2.class_representatives[cidx]
            mod(a * invmod(mod(s, 3), 3), 3)
        end
        @test verify_localization_isomorphism(L2, z3, iso_fn).status == :VERIFIED

        # Localized ring S⁻¹(Z/12Z) IS a field!
        rep_L2 = inspect_localization_properties(L2)
        @test rep_L2.is_field.status == :VERIFIED

        # 2b. Localization at unit group S = (Z/12Z)× = {1, 5, 7, 11}: S⁻¹R ≅ Z/12Z (NOT a field!)
        Su = unit_multiplicative_set(z12)
        Lu = localize(z12, Su)
        @test length(Lu.equivalence_classes) == 12
        @test Lu.is_canonical_injective === true
        @test Set(Lu.kernel_elements) == Set([0])
        @test verify_localization(Lu).status == :VERIFIED
        # Genuine isomorphism a/s ↦ a · s⁻¹ mod 12
        iso_u = cidx -> begin
            a, s = Lu.class_representatives[cidx]
            mod(a * invmod(s, 12), 12)
        end
        @test verify_localization_isomorphism(Lu, z12, iso_u).status == :VERIFIED
        rep_Lu = inspect_localization_properties(Lu)
        @test rep_Lu.is_field.status == :REFUTED

        # 2c. Localization with 0 ∈ S yields the zero ring (NOT a field!)
        S0 = multiplicative_set(z12, [0, 1]; name="S0")
        L0 = localize(z12, S0; allow_zero_in_S=true)
        @test length(L0.equivalence_classes) == 1
        @test L0.is_zero_ring === true
        @test verify_localization(L0).status == :VERIFIED
        @test inspect_localization_properties(L0).is_field.status == :REFUTED
        @test_throws ArgumentError localize(z12, S0; allow_zero_in_S=false)

        # 2d. Negative tests: illegal denominator, mixing distinct localizations
        @test_throws ArgumentError fraction(L2, 1, 3)   # 3 ∉ {1,2,4,8}
        @test_throws ArgumentError (canonical_map(L2, 1) + canonical_map(Lu, 1))
        @test_throws ArgumentError (canonical_map(L2, 1) == canonical_map(Lu, 1))
    end

    @testset "3. Universal Property of Localization (Positive & Negative)" begin
        z12 = _p3b_make_zmodn(12)
        z3  = _p3b_make_zmodn(3)
        z6  = _p3b_make_zmodn(6)
        S2  = generate_multiplicative_set(z12, [2])
        L2  = localize(z12, S2)

        # Positive: f : Z/12Z → Z/3Z, a ↦ a mod 3 sends S = {1,2,4,8} into (Z/3Z)× = {1,2}
        f_mod3 = a -> mod(a, 3)
        ind_hom = induce_localization_homomorphism(L2, z3, f_mod3)
        @test ind_hom.evidence.status == :VERIFIED
        @test ind_hom.evidence.original_hom_verified == :VERIFIED
        @test ind_hom.evidence.denominators_inverted == :VERIFIED
        @test ind_hom.evidence.rep_independent == :VERIFIED
        @test ind_hom.evidence.induced_hom_verified == :VERIFIED
        @test ind_hom.evidence.factorization_verified == :VERIFIED
        # f̄(1/2) = 1 * 2⁻¹ = 2 in Z/3Z
        @test evaluate_localization_hom(ind_hom, fraction(L2, 1, 2)) == 2
        # f̄(ι(a)) = f(a) for all a ∈ Z/12Z
        @test all(a -> evaluate_localization_hom(ind_hom, canonical_map(L2, a)) == f_mod3(a), 0:11)

        # Negative 1: f : Z/12Z → Z/6Z, a ↦ a mod 6 sends 2 ∈ S to 2 ∉ (Z/6Z)× -> MUST reject!
        @test_throws ArgumentError induce_localization_homomorphism(L2, z6, a -> mod(a, 6))

        # Negative 2: Non-homomorphism callback -> MUST reject!
        @test_throws ArgumentError induce_localization_homomorphism(L2, z3, a -> mod(a + 1, 3))

        # Negative 3: Evaluating induced hom on element from a different localization -> MUST reject!
        Su = unit_multiplicative_set(z12)
        Lu = localize(z12, Su)
        @test_throws ArgumentError evaluate_localization_hom(ind_hom, canonical_map(Lu, 1))
    end

    @testset "4. Fraction Fields, Frac(ℤ), RationalDomain Bridge, ℤ[1/2] & ℤ_(5)" begin
        # 4a. Frac(ℤ) with gcd normalization
        FQ = construct_integer_fraction_field(; normalize_with_gcd=true)
        @test FQ.evidence.status == :VERIFIED
        x = frac_element(FQ, 2, 3)
        y = frac_element(FQ, 5, 7)
        @test x + y == frac_element(FQ, 29, 21)
        @test x * y == frac_element(FQ, 10, 21)
        @test frac_inv(x) == frac_element(FQ, 3, 2)
        @test frac_element(FQ, 6, 8) == frac_element(FQ, 3, 4)
        @test_throws DomainError frac_element(FQ, 1, 0)
        @test_throws DomainError frac_inv(frac_zero(FQ))
        @test_throws ArgumentError frac_element(FQ, 1.5, 2)  # Float64 forbidden!

        # 4b. Frac(ℤ) WITHOUT gcd normalization (proves gcd is NOT an existence prerequisite)
        FQ_raw = construct_integer_fraction_field(; normalize_with_gcd=false)
        r1 = frac_element(FQ_raw, 6, 8)
        r2 = frac_element(FQ_raw, 3, 4)
        @test r1.num == 6 && r1.den == 8
        @test r1 == r2
        @test r1 + frac_element(FQ_raw, 1, 4) == frac_one(FQ_raw)

        # 4c. RationalDomain correspondence + GEN4C exact linear solving over Frac(ℤ)
        samples = [frac_zero(FQ), frac_one(FQ), x, y, -x, frac_element(FQ, 6, 8)]
        @test verify_rational_domain_correspondence(FQ, samples).status == :VERIFIED
        A_q = [frac_element(FQ, 2, 1) frac_element(FQ, 1, 1);
               frac_element(FQ, 1, 1) frac_element(FQ, -1, 1)]
        b_q = [frac_element(FQ, 5, 1), frac_element(FQ, 1, 1)]
        # 2x + y = 5, x - y = 1 => x = 2, y = 1
        sol_q = solve_linear_system_over_fraction_field(FQ, A_q, b_q)
        @test sol_q.status == :UNIQUE_SOLUTION
        @test sol_q.solution_elements == [frac_element(FQ, 2, 1), frac_element(FQ, 1, 1)]

        # 4d. Finite integral domain fraction field vs non-domain/zero-ring rejection
        z5 = _p3b_make_zmodn(5)
        z6 = _p3b_make_zmodn(6)
        z1 = _p3b_make_zmodn(1; name="ZeroRing")
        FF5 = construct_fraction_field(z5)
        @test FF5.evidence.status == :VERIFIED
        @test length(FF5.localization.equivalence_classes) == 5
        @test_throws ArgumentError construct_fraction_field(z6)
        @test_throws ArgumentError construct_fraction_field(z1)

        # 4e. ℤ[1/2]: specific infinite localization of ℤ
        Zhalf = construct_z_localized_at_element(2)
        @test zloc_element(Zhalf, 1, 2) + zloc_element(Zhalf, 1, 4) == zloc_element(Zhalf, 3, 4)
        @test zloc_element(Zhalf, 3, 8) * zloc_element(Zhalf, 2, 1) == zloc_element(Zhalf, 3, 4)
        # Raw denominator 3 or 6 rejected by default
        @test_throws ArgumentError zloc_element(Zhalf, 2, 3)
        @test_throws ArgumentError zloc_element(Zhalf, 3, 6)
        # Distinguish rational representability: 3/6 = 1/2 IS representable in ℤ[1/2], 2/3 is NOT
        @test zloc_element(Zhalf, 3, 6; allow_equivalent_rational=true) == zloc_element(Zhalf, 1, 2)
        @test_throws ArgumentError zloc_element(Zhalf, 2, 3; allow_equivalent_rational=true)
        # Exact divisibility unit check: 2 is a unit, 3 is NOT a unit -> ℤ[1/2] is NOT a field
        @test check_zloc_unit(zloc_element(Zhalf, 2, 1)).status == :VERIFIED
        u3 = check_zloc_unit(zloc_element(Zhalf, 3, 1))
        @test u3.status == :REFUTED
        @test u3.witness.non_invertible_factor == 3
        # Field solver rejects ℤ[1/2] with :UNSUPPORTED
        @test solve_linear_system_over_ring(Zhalf, reshape([2], 1, 1), [1]).status == :UNSUPPORTED

        # 4f. Local ring ℤ_(5) = {a/b ∈ ℚ : 5 ∤ b}, maximal ideal 5ℤ_(5), residue field ≅ 𝔽_5
        Z5loc = construct_z_localized_at_prime(5)
        e_half = zlocal_element(Z5loc, 1, 2)
        e_third = zlocal_element(Z5loc, 1, 3)
        e_five = zlocal_element(Z5loc, 5, 2)
        @test_throws ArgumentError zlocal_element(Z5loc, 1, 5)
        @test is_unit_in_zlocal(e_half)
        @test is_unit_in_zlocal(e_third)
        @test zlocal_inv(e_half) == zlocal_element(Z5loc, 2, 1)
        @test is_in_local_maximal_ideal(e_five)
        @test !is_unit_in_zlocal(e_five)
        @test_throws DomainError zlocal_inv(e_five)
        # Residue map ℤ_(5) → 𝔽_5 preserves + and * and kills 5ℤ_(5)
        @test zlocal_residue_map(e_five) == 0
        @test zlocal_residue_map(e_half + e_third) == mod(zlocal_residue_map(e_half) + zlocal_residue_map(e_third), 5)
        @test zlocal_residue_map(e_half * e_third) == mod(zlocal_residue_map(e_half) * zlocal_residue_map(e_third), 5)
    end

    @testset "5. Prime Ideals, Maximal Ideals, Residue Fields & GEN4C Solving" begin
        z12 = _p3b_make_zmodn(12)
        z1  = _p3b_make_zmodn(1; name="ZeroRing")

        I2 = construct_effective_ideal(z12, [2])
        I3 = construct_effective_ideal(z12, [3])
        I4 = construct_effective_ideal(z12, [4])
        I6 = construct_effective_ideal(z12, [6])
        I1 = construct_effective_ideal(z12, [1])   # whole ring (not proper)

        # Prime ideal checks on Z/12Z
        @test check_prime_ideal(z12, I2).status == :VERIFIED
        @test check_prime_ideal(z12, I3).status == :VERIFIED
        p4 = check_prime_ideal(z12, I4)
        @test p4.status == :REFUTED
        @test p4.counterexample.a == 2 && p4.counterexample.b == 2
        p6 = check_prime_ideal(z12, I6)
        @test p6.status == :REFUTED
        @test mod(p6.counterexample.a * p6.counterexample.b, 6) == 0
        @test check_prime_ideal(z12, I1).status == :REFUTED

        # Maximal ideal checks on Z/12Z (constructive inverse witnesses!)
        m2 = check_maximal_ideal(z12, I2)
        m3 = check_maximal_ideal(z12, I3)
        @test m2.status == :VERIFIED && m2.constructive_maximality_verified
        @test m3.status == :VERIFIED && m3.constructive_maximality_verified
        m4 = check_maximal_ideal(z12, I4)
        m6 = check_maximal_ideal(z12, I6)
        @test m4.status == :REFUTED && m4.counterexample.strictly_larger_proper_ideal.is_proper
        @test m6.status == :REFUTED && m6.counterexample.strictly_larger_proper_ideal.is_proper
        @test check_maximal_ideal(z12, I1).status == :REFUTED

        # Negative: Zero ring has NO prime or maximal ideals
        Iz = construct_effective_ideal(z1, [0])
        @test !Iz.is_proper
        @test check_prime_ideal(z1, Iz).status == :REFUTED
        @test check_maximal_ideal(z1, Iz).status == :REFUTED

        # Negative: Non-ideal subset rejected
        fake_ideal = EffectiveIdeal(z12, Any[0, 1, 2], Any[1, 2], false, false, "fake", UInt64(0))
        @test check_prime_ideal(z12, fake_ideal).status == :REFUTED
        @test check_maximal_ideal(z12, fake_ideal).status == :REFUTED

        # Ideal enumeration on Z/12Z: divisors of 12 -> 6 ideals: (0),(6),(4),(3),(2),(1)
        all_ideals = enumerate_finite_ideals(z12)
        @test length(all_ideals) == 6

        # Residue field κ((3)) = (Z/12Z)/(3) ≅ F_3 -> GEN4C exact linear solving!
        K3 = construct_residue_field(z12, I3)
        @test K3.quotient.report.is_field.status == :VERIFIED
        # Solve 2x + y = 1, x + y = 0 in κ((3)): x = 1, y = 2 (in coset classes of 1 and 2)
        c0 = K3.quotient.canonical_projection(0)
        c1 = K3.quotient.canonical_projection(1)
        c2 = K3.quotient.canonical_projection(2)
        sol_k3 = solve_linear_system_over_ring(K3, [c2 c1; c1 c1], [c1, c0])
        @test sol_k3.status == :UNIQUE_SOLUTION
        @test sol_k3.solve_result.solution_space.particular == Any[c1, c2]

        # Localization-to-field -> GEN4C exact linear solving!
        # L2 = {1,2,4,8}⁻¹(Z/12Z) ≅ F_3; solve 2x + y = 1, x + y = 0
        S2 = generate_multiplicative_set(z12, [2])
        L2 = localize(z12, S2)
        l0 = canonical_map(L2, 0); l1 = canonical_map(L2, 1); l2 = canonical_map(L2, 2)
        sol_l2 = solve_linear_system_over_ring(L2, [l2 l1; l1 l1], [l1, l0])
        @test sol_l2.status == :UNIQUE_SOLUTION
        @test sol_l2.solve_result.solution_space.particular == Any[l1.class_index, l2.class_index]

        # Non-field localization (units of Z/12Z) returns :UNSUPPORTED
        Lu = localize(z12, unit_multiplicative_set(z12))
        @test solve_linear_system_over_ring(Lu, reshape([canonical_map(Lu, 2)], 1, 1), [canonical_map(Lu, 1)]).status == :UNSUPPORTED

        # Prime ideal correspondence on L2 = {1,2,4,8}⁻¹(Z/12Z):
        # Only prime ideal of Z/12Z disjoint from {1,2,4,8} is (3); only prime ideal of F_3 is (0)
        corr = verify_prime_ideal_correspondence(L2)
        @test corr.status == :VERIFIED
        @test length(corr.disjoint_primes_in_R) == 1
        @test length(corr.primes_in_localization) == 1
    end

    @testset "6. Representative KernelChecked Formal Theorems & ST0+ST1 Carrier Bridge" begin
        t, cr, ur = _p3b_make_formal_comm_ring("p3b_thm")

        # Use recovered ST0 formal unit carrier R× ↪ R as our formal multiplicative subset S!
        t, u_car, u_inc, u_compat = construct_formal_unit_carrier(t, ur)
        @test u_compat isa Theorem
        @test u_car isa AlgebraicCarrier
        @test u_inc isa SubcarrierInclusion

        # L2: General localization equivalence relation is reflexive (KernelChecked!)
        t, thm_l2 = prove_localization_equiv_reflexive(t, cr, u_inc)
        @test thm_l2 isa Theorem

        # L3: General localization equivalence relation is symmetric (KernelChecked!)
        t, thm_l3 = prove_localization_equiv_symmetric(t, cr, u_inc)
        @test thm_l3 isa Theorem

        # L11: Prime ideal complement R\P is closed under multiplication (KernelChecked!)
        t, p_ax = declare_axiom(t, "p3b_thm.prime_ax", "Disjunctive prime ideal axiom",
            disjunctive_prime_ideal_formula(cr, u_inc))
        t, thm_l11 = prove_prime_complement_mul_closed(t, cr, u_inc, p_ax)
        @test thm_l11 isa Theorem

        # ST0 + ST1 formal localization product carrier R × S
        prod_res = construct_formal_localization_product_carrier(t, cr, u_inc)
        @test prod_res.product_carrier isa AlgebraicCarrier
        @test prod_res.proj1 isa MapDeclaration
        @test prod_res.proj2 isa MapDeclaration
    end

    @testset "7. Post-Freeze Generativity Experiment: User-Defined Unknown Ring F_2 × Z/4Z" begin
        # User defines R = F_2 × Z/4Z (8 elements) without ANY specialized production code!
        t = TheorySnapshot(SemanticSetCore())
        t, R_car = algebraic_carrier(t, "custom_f2z4.R", "F_2 × Z/4Z")
        t, add_op = binary_operation(t, R_car, "custom_f2z4.add", "+")
        t, mul_op = binary_operation(t, R_car, "custom_f2z4.mul", "*")
        t, neg_op = unary_operation(t, R_car, R_car, "custom_f2z4.neg", "-")

        elems = [(a, b) for a in 0:1 for b in 0:3]
        ec = finite_carrier_representation(t, R_car, elems)
        eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> (mod(x[1] + y[1], 2), mod(x[2] + y[2], 4)))
        eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> (mod(x[1] * y[1], 2), mod(x[2] * y[2], 4)))
        eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> (mod(-x[1], 2), mod(-x[2], 4)))
        R_bind = ring_role_bindings(ec, eff_add, eff_mul, (0, 0);
            neg_op=eff_neg, one_val=(1, 1), has_one=true, ring_name="F_2 × Z/4Z")

        # Idempotent e = (0, 1): e² = e
        e = (0, 1)
        @test check_idempotent(R_bind, e).status == :IDEMPOTENT

        # Generate S = ⟨e⟩ = {(1,1), (0,1)}
        S = generate_multiplicative_set(R_bind, [e])
        @test S.evidence.status == :VERIFIED
        @test Set(S.elements) == Set([(1, 1), (0, 1)])

        # Localize R at S -> S⁻¹R ≅ Z/4Z, ker(ι) = F_2 × {0} = {(0,0), (1,0)}, NOT a field!
        L = localize(R_bind, S)
        @test length(L.equivalence_classes) == 4
        @test Set(L.kernel_elements) == Set([(0, 0), (1, 0)])
        @test L.is_canonical_injective === false
        @test verify_localization(L).status == :VERIFIED

        # Verify genuine isomorphism S⁻¹(F_2 × Z/4Z) ≅ Z/4Z via second coordinate projection
        z4 = _p3b_make_zmodn(4)
        iso_z4 = cidx -> begin
            a, _s = L.class_representatives[cidx]
            a[2]   # s[2] = 1 for all s ∈ {(1,1), (0,1)}
        end
        @test verify_localization_isomorphism(L, z4, iso_z4).status == :VERIFIED

        # Localized ring is NOT a field (Z/4Z has zero divisor 2), and GEN4C refuses field Gauss-Jordan
        rep_L = inspect_localization_properties(L)
        @test rep_L.is_field.status == :REFUTED
        @test solve_linear_system_over_ring(L, reshape([canonical_map(L, (0, 2))], 1, 1), [canonical_map(L, (0, 1))]).status == :UNSUPPORTED
    end
end
