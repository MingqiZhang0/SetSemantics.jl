using Test
using SetSemantics
using Algebra

# Helper to build a formal LeftModule + AbelianGroup + UnitalRing in SetSemantics for formal proof tests
function _build_formal_left_module_fixture(t::TheorySnapshot, R::UnitalRing, prefix::String, name::String)
    t, M_car = algebraic_carrier(t, "$(prefix).M", "$(name)_M")
    t, m_add = binary_operation(t, M_car, "$(prefix).add", "$(name)_add")
    t, m_sg = declare_semigroup(t, magma(t, M_car, m_add), "$(prefix).sg", "$(name)_sg")
    t, m_mon = declare_monoid(t, m_sg, "$(prefix).mon", "$(name)_mon")
    t, m_G = declare_group(t, m_mon, "$(prefix).G", "$(name)_G")
    t, M_ab = declare_abelian_group(t, m_G, "$(prefix).ab", "$(name)_ab")
    R_car = algebra_carrier(R)
    t, act_op = heterogeneous_binary_operation(t, R_car, M_car, M_car, "$(prefix).smul", "$(name)_smul")
    t, lm = declare_left_module(t, R, M_ab, act_op, "$(prefix).lm", "$(name)_lm")
    return t, lm
end

function _build_formal_unital_ring_fixture(prefix::String="p4a_f")
    t = TheorySnapshot()
    t, R_car = algebraic_carrier(t, "$(prefix).R", "R")
    t, r_add = binary_operation(t, R_car, "$(prefix).addR", "addR")
    t, r_mul = binary_operation(t, R_car, "$(prefix).mulR", "mulR")
    t, r_asg = declare_semigroup(t, magma(t, R_car, r_add), "$(prefix).asg", "R_asg")
    t, r_amon = declare_monoid(t, r_asg, "$(prefix).amon", "R_amon")
    t, r_aG = declare_group(t, r_amon, "$(prefix).aG", "R_aG")
    t, R_ab = declare_abelian_group(t, r_aG, "$(prefix).Rab", "R_add")
    t, r_msg = declare_semigroup(t, magma(t, R_car, r_mul), "$(prefix).msg", "R_msg")
    t, R_ring = declare_ring(t, R_ab, r_msg, "$(prefix).Rring", "R_ring")
    t, R_uring = declare_unital_ring(t, R_ring, "$(prefix).Rur", "R_uring")
    return t, R_uring
end

@testset "Algebra Phase 4A: Module Theory, Free Modules, Quotients, Direct Sums & Bridges" begin

    @testset "1. Left, Right, Bimodules, Zero Ring, Setoids & Negative Tests" begin
        Z4 = zmod_scalar_ring(4)
        @test Z4.ring_verified == :VERIFIED
        @test Z4.is_commutative == :VERIFIED
        @test Z4.is_field == :REFUTED
        @test Z4.is_integral_domain == :REFUTED
        @test Z4.is_zero_ring == :REFUTED
        @test Z4.has_ibn == :VERIFIED

        # A. ℤ/4ℤ as left regular module
        M_Z4 = regular_left_module(Z4)
        @test M_Z4.verification.status == :VERIFIED

        # B. ℤ/2ℤ as ℤ/4ℤ-module via restriction of scalars along mod 2 ring homomorphism
        Z2 = zmod_scalar_ring(2)
        M_Z2_over_Z2 = regular_left_module(Z2)
        M_Z2_over_Z4 = restrict_scalars(M_Z2_over_Z2, Z4, r -> mod(r, 2); name="ℤ/2ℤ_as_ℤ/4ℤ_mod")
        @test M_Z2_over_Z4.verification.status == :VERIFIED
        @test mod_smul_left(M_Z2_over_Z4, 2, 1) == 0
        @test mod_smul_left(M_Z2_over_Z4, 3, 1) == 1

        # Negative: non-homomorphism rejected by restrict_scalars
        @test_throws ArgumentError restrict_scalars(M_Z2_over_Z2, Z4, r -> (r == 0 ? 0 : 1))

        # C. M₂(𝔽₂) as left module, right module, and bimodule
        M2F2 = matrix_ring_2x2_f2()
        @test M2F2.ring_verified == :VERIFIED
        @test M2F2.is_commutative == :REFUTED
        @test M2F2.has_ibn == :UNKNOWN

        L_M2 = regular_left_module(M2F2)
        R_M2 = regular_right_module(M2F2)
        B_M2 = regular_bimodule(M2F2)
        @test L_M2.verification.status == :VERIFIED
        @test R_M2.verification.status == :VERIFIED
        @test B_M2.verification.status == :VERIFIED

        # Negative: incompatible left & right actions rejected as bimodule!
        # Use r·X = r*X and X·s = s*X (left multiplication on both sides fails (rX)s = r(Xs)!)
        bad_bimod = effective_bimodule(M2F2, M2F2, "BadBimod";
            elements=M2F2.elements, is_complete_finite=true,
            is_valid=M2F2.is_valid, eq_decider=M2F2.eq_decider,
            add=M2F2.add, neg=M2F2.neg, zero=M2F2.zero,
            left_action=(r, m) -> M2F2.mul(r, m),
            right_action=(m, s) -> M2F2.mul(s, m),
            verify=true)
        @test bad_bimod.verification.status == :REFUTED
        @test bad_bimod.verification.counterexample !== nothing

        # D. Zero ring ℤ/1ℤ: 0 = 1, only trivial module valid
        Z1 = zmod_scalar_ring(1; name="ZeroRing")
        @test Z1.is_zero_ring == :VERIFIED
        @test Z1.has_ibn == :REFUTED
        M_Z1 = regular_left_module(Z1)
        @test M_Z1.verification.status == :VERIFIED
        # Non-trivial 2-element group cannot be a unital module over ZeroRing!
        bad_zero_mod = effective_left_module(Z1, "BadOverZeroRing";
            elements=Any[0, 1], is_complete_finite=true,
            is_valid=x -> (x == 0 || x == 1),
            add=(a, b) -> xor(a, b), neg=a -> a, zero=0,
            action=(r, m) -> 0, verify=true)
        @test bad_zero_mod.verification.status == :REFUTED

        # E. Non-trivial setoid equality on {0..7} mod 4
        setoid_mod = effective_left_module(Z4, "SetoidZ4";
            elements=Any[0, 1, 2, 3, 4, 5, 6, 7], is_complete_finite=true,
            is_valid=x -> (x isa Int && 0 <= x <= 7),
            eq_decider=(a, b) -> (mod(a - b, 4) == 0 ? :EQUAL : :NOT_EQUAL),
            add=(a, b) -> mod(a + b, 8),
            neg=a -> mod(-a, 8),
            zero=0,
            action=(r, m) -> mod(r * m, 8),
            verify=true)
        @test setoid_mod.verification.status == :VERIFIED

        # Non-respectful action on setoid must be REFUTED (0 ≡ 4 mod 4, but 1·0=0, 1·4=1)
        bad_setoid_mod = effective_left_module(Z4, "BadSetoidZ4";
            elements=Any[0, 1, 2, 3, 4, 5, 6, 7], is_complete_finite=true,
            is_valid=x -> (x isa Int && 0 <= x <= 7),
            eq_decider=(a, b) -> (mod(a - b, 4) == 0 ? :EQUAL : :NOT_EQUAL),
            add=(a, b) -> mod(a + b, 8),
            neg=a -> mod(-a, 8),
            zero=0,
            action=(r, m) -> (m >= 4 ? mod(r * m + 1, 8) : mod(r * m, 8)),
            verify=true)
        @test bad_setoid_mod.verification.status == :REFUTED

        # Negative: broken distributivity, broken unit, non-abelian addition, partial enumeration
        bad_unit = effective_left_module(Z4, "BadUnit";
            elements=Any[0, 1, 2, 3], is_complete_finite=true,
            add=(a, b) -> mod(a + b, 4), neg=a -> mod(-a, 4), zero=0,
            action=(r, m) -> 0, verify=true)
        @test bad_unit.verification.status == :REFUTED

        bad_assoc = effective_left_module(Z4, "BadAssoc";
            elements=Any[0, 1, 2, 3], is_complete_finite=true,
            add=(a, b) -> mod(a + b, 4), neg=a -> mod(-a, 4), zero=0,
            action=(r, m) -> (r == 1 ? m : mod(r * r * m, 4)), verify=true)
        @test bad_assoc.verification.status == :REFUTED

        # Non-abelian addition (S_3 on 0..5)
        s3_mul = [
            0 1 2 3 4 5;
            1 2 0 5 3 4;
            2 0 1 4 5 3;
            3 4 5 0 1 2;
            4 5 3 2 0 1;
            5 3 4 1 2 0
        ]
        s3_inv = [0, 2, 1, 3, 4, 5]
        non_ab = effective_left_module(Z2, "NonAbelian";
            elements=Any[0, 1, 2, 3, 4, 5], is_complete_finite=true,
            add=(a, b) -> s3_mul[a + 1, b + 1], neg=a -> s3_inv[a + 1], zero=0,
            action=(r, m) -> (r == 0 ? 0 : m), verify=true)
        @test non_ab.verification.status == :REFUTED
        @test non_ab.verification.checks[:add_comm] == :REFUTED

        # Partial enumeration must NOT be upgraded to :VERIFIED
        partial_mod = effective_left_module(Z4, "PartialZ4";
            elements=Any[0, 1], is_complete_finite=false,
            is_valid=x -> (x isa Int && 0 <= x <= 3),
            add=(a, b) -> mod(a + b, 4), neg=a -> mod(-a, 4), zero=0,
            action=(r, m) -> mod(r * m, 4), verify=true)
        @test partial_mod.verification.status == :UNKNOWN
    end

    @testset "2. Finite-Rank Free Modules R^n, R^0, Coordinates, IBN & Universal Extensions" begin
        Z4 = zmod_scalar_ring(4)
        Z2 = zmod_scalar_ring(2)
        Z1 = zmod_scalar_ring(1)
        M2F2 = matrix_ring_2x2_f2()

        # R^0 is singleton {Any[]}, NOT empty!
        F0 = free_left_module(Z4, 0; verify=true)
        @test F0.verification.status == :VERIFIED
        @test length(F0.elements) == 1
        @test F0.elements[1] == Any[]
        @test isempty(standard_basis(F0))
        vb0 = verify_basis(F0, standard_basis(F0))
        @test vb0.verified
        @test vb0.basis_length == 0
        @test vb0.rank_uniqueness_status == :VERIFIED_IBN

        # Zero ring free modules: basis length != invariant rank!
        F0_z1 = free_left_module(Z1, 0)
        F2_z1 = free_left_module(Z1, 2)
        vb_z1 = verify_basis(F2_z1, standard_basis(F2_z1))
        @test vb_z1.rank_uniqueness_status == :REFUTED_ZERO_RING

        # Noncommutative ring: IBN is :UNKNOWN_NONCOMMUTATIVE_IBN
        F2_nc = free_left_module(M2F2, 2)
        vb_nc = verify_basis(F2_nc, standard_basis(F2_nc))
        @test vb_nc.verified
        @test vb_nc.rank_uniqueness_status == :UNKNOWN_NONCOMMUTATIVE_IBN

        # R^2 over ℤ/4ℤ
        F2 = free_left_module(Z4, 2; verify=true)
        @test F2.verification.status == :VERIFIED
        @test length(F2.elements) == 16
        e = standard_basis(F2)
        @test e == Any[Any[1, 0], Any[0, 1]]
        v = module_element(F2, [3, 2])
        @test coordinates(F2, v) == Any[3, 2]
        @test mod_eq(F2, reconstruct_from_coordinates(F2, [3, 2]), v) == :EQUAL
        @test verify_basis(F2, e).verified

        # Universal extension to M = ℤ/4ℤ: f(e1) = 2, f(e2) = 1 => f(a, b) = 2a + b
        M_Z4 = regular_left_module(Z4)
        ext1 = extend_generator_map(F2, M_Z4, [2, 1]; name="f_2a_plus_b")
        @test ext1.basis_agreement_verified
        @test ext1.hom_verification.status == :VERIFIED
        @test evaluate_hom(ext1.hom, [3, 1]) == mod(2 * 3 + 1, 4)

        # Same extend_generator_map to NON-FREE M = ℤ/2ℤ over ℤ/4ℤ: f(e1)=1, f(e2)=1 => a+b mod 2
        M_Z2_over_Z4 = restrict_scalars(regular_left_module(Z2), Z4, r -> mod(r, 2); name="Z2_over_Z4")
        ext2 = extend_generator_map(F2, M_Z2_over_Z4, [1, 1]; name="f_to_nonfree")
        @test ext2.basis_agreement_verified
        @test ext2.hom_verification.status == :VERIFIED
        @test check_injective(ext2.hom).is_injective == false
        @test check_surjective(ext2.hom).is_surjective == true
        @test evaluate_hom(ext2.hom, [3, 2]) == mod(3 + 2, 2)

        # Negative: check_is_free_of_finite_rank refutes ℤ/2ℤ over ℤ/4ℤ!
        fr = check_is_free_of_finite_rank(M_Z2_over_Z4)
        @test fr.status == :REFUTED
        @test fr.is_free == false
        @test_throws ArgumentError standard_basis(M_Z2_over_Z4)

        # Negative: dependent candidate [2] in ℤ/4ℤ is NOT a basis (2·2 = 0)
        @test !verify_basis(M_Z4, [2]).verified

        # P2: Infinite finitely-supported free module boundary
        Z_ring = effective_scalar_ring(IntegerDomain())
        F_inf = effective_free_infinite_module(Z_ring)
        @test !F_inf.is_complete_finite
        @test F_inf.metadata[:formal_carrier_constructed] == false
        u = Dict{Any, Any}(:x => BigInt(3), :y => BigInt(-1))
        w = Dict{Any, Any}(:y => BigInt(1), :z => BigInt(5))
        s = mod_add(F_inf, u, w)
        @test !haskey(s, :y) && s[:x] == BigInt(3) && s[:z] == BigInt(5)
    end

    @testset "3. Generated Submodules (Phase 2C), Kernels, Images, Quotients & First Iso Theorem" begin
        Z4 = zmod_scalar_ring(4)
        Z2 = zmod_scalar_ring(2)
        M_Z4 = regular_left_module(Z4)
        M_Z2_over_Z4 = restrict_scalars(regular_left_module(Z2), Z4, r -> mod(r, 2); name="Z2_over_Z4")

        # Generate ⟨2⟩_R in ℤ/4ℤ reusing Phase 2C generate_submodule with fixed scalar sort R
        N = generate_effective_submodule(M_Z4, [2]; name="2Z4", independent_exhaustive=true)
        @test N.minimality_verified
        @test length(N.elements) == 2
        @test Set(N.elements) == Set([0, 2])
        @test check_is_free_of_finite_rank(N.submodule).is_free == false
        @test !verify_basis(N.submodule, [2]).verified

        # Negative: {0, 1} is NOT a submodule of ℤ/4ℤ
        @test !verify_submodule(M_Z4, [0, 1]).valid

        # Homomorphism f(m) = 2m on ℤ/4ℤ
        f2 = effective_module_hom(M_Z4, M_Z4, m -> mod(2 * m, 4); name="mul2")
        @test f2.evidence.status == :VERIFIED
        ker_f2 = module_kernel(f2)
        im_f2 = module_image(f2)
        @test Set(ker_f2.elements) == Set([0, 2])
        @test Set(im_f2.elements) == Set([0, 2])
        @test factorize_module_hom(f2).factorization_verified

        # Quotient module Q = (ℤ/4ℤ) / 2(ℤ/4ℤ)
        Q = effective_quotient_module(M_Z4, N)
        @test Q.congruence_verified
        @test length(Q.classes) == 2
        @test module_scalar_ring(Q.quotient).ring_id == Z4.ring_id
        # Verify 2 · [1] = [0] in Q!
        c1 = evaluate_hom(Q.projection, 1)
        c0 = evaluate_hom(Q.projection, 0)
        @test mod_eq(Q.quotient, mod_smul_left(Q.quotient, 2, c1), c0) == :EQUAL

        # Universal property of Q: mod 2 map factors through Q, while identity map does NOT!
        q_to_z2 = effective_module_hom(M_Z4, M_Z2_over_Z4, m -> mod(m, 2); name="mod2")
        ind_ok = induce_quotient_homomorphism(Q, q_to_z2)
        @test ind_ok.factoring_verified && ind_ok.hom_verified
        iso_q_z2 = check_module_isomorphism(ind_ok.induced_hom)
        @test iso_q_z2.is_isomorphism == true

        # Negative: N ⊈ ker(id_M) must throw!
        @test_throws ArgumentError induce_quotient_homomorphism(Q, identity_module_hom(M_Z4))

        # First Isomorphism Theorem on f(m) = 2m: R/2R ≅ 2R
        fit = effective_first_isomorphism_theorem(f2)
        @test fit.is_isomorphism
        @test fit.factoring_verified
        @test length(fit.quotient.classes) == 2
        @test length(fit.image.elements) == 2

        # Negative: additive-only map (not R-linear) vs Hom abelian group & noncommutative scaling
        M2F2 = matrix_ring_2x2_f2()
        L_M2 = regular_left_module(M2F2)
        id_m2 = identity_module_hom(L_M2)
        sum_m2 = add_module_homs(id_m2, id_m2; verify=true)
        @test sum_m2.evidence.status == :VERIFIED
        @test homs_equal_finite(sum_m2, zero_module_hom(L_M2, L_M2)) == :EQUAL
        # Scaling Hom over noncommutative ring M₂(𝔽₂) must be REFUSED!
        @test_throws ArgumentError scale_module_hom((1, 1, 0, 1), id_m2)
        # Scaling Hom over commutative ring ℤ/4ℤ succeeds!
        scaled_f2 = scale_module_hom(3, f2; verify=true)
        @test scaled_f2.evidence.status == :VERIFIED

        # P1: Free generating map & module presentation (ℤ/4ℤ)^1 / ⟨[2]⟩ ≅ ℤ/2ℤ
        pres = module_presentation(Z4, 1, [[2]]; name="Z4_mod_2")
        @test length(pres.presented_module.elements) == 2
        fgm = free_generating_map(M_Z2_over_Z4, [1])
        @test fgm.is_surjective == true
        @test length(fgm.relation_kernel.elements) == 2
    end

    @testset "4. Direct Sums, Universal Properties, Internal Direct Sum, Non-Split SES & Torsion" begin
        Z4 = zmod_scalar_ring(4)
        Z2 = zmod_scalar_ring(2)
        M_Z4 = regular_left_module(Z4)
        M_Z2_Z4 = restrict_scalars(regular_left_module(Z2), Z4, r -> mod(r, 2); name="Z2_over_Z4")

        # External direct sum M_Z4 ⊕ M_Z2_Z4 over SAME scalar ring ℤ/4ℤ
        DS = external_direct_sum(M_Z4, M_Z2_Z4)
        @test DS.identities_verified
        @test module_scalar_ring(DS.direct_sum).ring_id == Z4.ring_id
        @test length(DS.direct_sum.elements) == 8

        # Universal product pairing & coproduct
        f1 = identity_module_hom(M_Z4)
        f2 = effective_module_hom(M_Z4, M_Z2_Z4, x -> mod(x, 2); name="mod2")
        pp = direct_sum_product_pairing(DS, EffectiveModuleHom[f1, f2])
        @test pp.factoring_verified

        u1 = effective_module_hom(M_Z4, M_Z2_Z4, x -> mod(x, 2); name="u1")
        u2 = identity_module_hom(M_Z2_Z4)
        cp = direct_sum_coproduct_map(DS, EffectiveModuleHom[u1, u2])
        @test cp.factoring_verified

        # Internal direct sum on (ℤ/2ℤ)²
        F2_Z2 = free_left_module(Z2, 2)
        N1 = generate_effective_submodule(F2_Z2, [[1, 0]]; name="N1")
        N2 = generate_effective_submodule(F2_Z2, [[0, 1]]; name="N2")
        N_diag = generate_effective_submodule(F2_Z2, [[1, 1]]; name="Ndiag")
        ids_ok = verify_internal_direct_sum(F2_Z2, N1, N2)
        @test ids_ok.is_internal_direct_sum == true
        # Negative: N1 and N1 have non-trivial intersection and don't cover F2_Z2
        @test verify_internal_direct_sum(F2_Z2, N1, N1).is_internal_direct_sum == false

        # Core Non-Split Short Exact Sequence: 0 → ℤ/2ℤ —(i:1↦2)→ ℤ/4ℤ —(q:a↦a mod 2)→ ℤ/2ℤ → 0
        i_hom = effective_module_hom(M_Z2_Z4, M_Z4, a -> mod(2 * a, 4); name="i_1to2")
        q_hom = effective_module_hom(M_Z4, M_Z2_Z4, a -> mod(a, 2); name="q_mod2")
        ses = check_short_exact_sequence(i_hom, q_hom)
        @test ses.is_exact == true
        sp = check_right_splitting(q_hom)
        @test sp.status == :DOES_NOT_SPLIT
        @test sp.splits == false
        @test sp.section === nothing

        # Split SES example: 0 → M_Z4 → M_Z4 ⊕ M_Z2_Z4 → M_Z2_Z4 → 0
        ses_split = check_short_exact_sequence(DS.embeddings[1], DS.projections[2])
        @test ses_split.is_exact == true
        sp2 = check_right_splitting(DS.projections[2])
        @test sp2.status == :SPLITS
        @test sp2.splits == true

        # Torsion check: integral domain (ℤ/2ℤ) vs zero-divisor ring (ℤ/4ℤ)
        tor_z2 = check_torsion_elements(F2_Z2)
        @test tor_z2.scalar_ring_is_integral_domain == true
        @test tor_z2.is_torsion_free == true
        tor_z4 = check_torsion_elements(M_Z4)
        @test tor_z4.scalar_ring_is_integral_domain == false
        @test length(tor_z4.annihilated_elements) == 2   # {0, 2} annihilated by 2
        @test tor_z4.torsion_submodule === nothing       # does NOT apply integral-domain theorem!
    end

    @testset "5. Noncommutative Matrices, General Finite Solving & GEN4C/GEN4D/Phase 3D Bridges" begin
        # A. Noncommutative matrix ring M₂(𝔽₂): T(X) = X*E12 is left R-linear; U(X) = E12*X is NOT!
        M2F2 = matrix_ring_2x2_f2()
        L_M2 = regular_left_module(M2F2)
        E12 = (0, 1, 0, 0)
        T_right_mul = effective_module_hom(L_M2, L_M2, X -> M2F2.mul(X, E12); name="T_XE12")
        @test T_right_mul.evidence.status == :VERIFIED

        U_left_mul = effective_module_hom(L_M2, L_M2, X -> M2F2.mul(E12, X); name="U_E12X")
        @test U_left_mul.evidence.status == :REFUTED
        @test U_left_mul.evidence.counterexample !== nothing

        # Left free module M₂(𝔽₂)²: :left_row_coordinate succeeds; :column_coordinate REFUSED!
        F2L = free_left_module(M2F2, 2)
        E21 = (0, 0, 1, 0)
        I2 = M2F2.one
        Z2m = M2F2.zero
        ext_S = extend_generator_map(F2L, F2L, [Any[E12, I2], Any[Z2m, E21]]; name="S_nc", verify_finite=false)
        ext_T = extend_generator_map(F2L, F2L, [Any[E21, Z2m], Any[I2, E12]]; name="T_nc", verify_finite=false)
        mr_S = matrix_realization(ext_S.hom; convention=:left_row_coordinate, verify=true)
        mr_T = matrix_realization(ext_T.hom; convention=:left_row_coordinate, verify=true)
        @test mr_S.verified && mr_T.verified
        comp_nc = compose_matrix_realizations(mr_T, mr_S)
        @test comp_nc.agrees_with_composition
        @test_throws ArgumentError matrix_realization(ext_S.hom; convention=:column_coordinate)

        # Right free module M₂(𝔽₂)²: :right_column_coordinate preserves right scalar order!
        F2R = free_right_module(M2F2, 2)
        ext_SR = extend_generator_map(F2R, F2R, [Any[E12, I2], Any[Z2m, E21]]; name="SR_nc", verify_finite=false)
        ext_TR = extend_generator_map(F2R, F2R, [Any[E21, Z2m], Any[I2, E12]]; name="TR_nc", verify_finite=false)
        mr_SR = matrix_realization(ext_SR.hom; convention=:right_column_coordinate, verify=true)
        mr_TR = matrix_realization(ext_TR.hom; convention=:right_column_coordinate, verify=true)
        @test mr_SR.verified && mr_TR.verified
        @test compose_matrix_realizations(mr_TR, mr_SR).agrees_with_composition

        # B. Finite module equation solving over ℤ/4ℤ: f(x) = 2x
        Z4 = zmod_scalar_ring(4)
        M_Z4 = regular_left_module(Z4)
        f2 = effective_module_hom(M_Z4, M_Z4, x -> mod(2 * x, 4); name="mul2")
        sol0 = solve_module_equation(f2, 0)
        @test sol0.status == :ALL_SOLUTIONS_FINITE && sol0.verified
        @test Set(sol0.solutions) == Set([0, 2])
        sol1 = solve_module_equation(f2, 1)
        @test sol1.status == :NO_SOLUTION && sol1.verified
        sol2 = solve_module_equation(f2, 2)
        @test sol2.status == :ALL_SOLUTIONS_FINITE && sol2.verified
        @test Set(sol2.solutions) == Set([1, 3])
        # Explicitly refuses Gauss-Jordan on non-field ℤ/4ℤ!
        gj_refused = solve_module_equation(f2, 2; strategy=:gauss_jordan)
        @test gj_refused.status == :UNSUPPORTED
        @test_throws ArgumentError free_module_to_linear_space(free_left_module(Z4, 2))

        # C. Algebraic field K = ℚ[x]/(x² - 2) -> Free K-module K² -> GEN4C exact solve!
        Q_dom = RationalDomain()
        Qx = univariate_polynomial_ring(Q_dom, :x)
        x_poly = generator(Qx)
        f_sqrt2 = x_poly^2 - poly_const(Qx, 2 // 1)
        K_ext = algebraic_extension(Q_dom, f_sqrt2; name="Q(sqrt2)")
        DK = effective_coefficient_domain(K_ext)
        K_ring = effective_scalar_ring(DK)
        α = extension_generator(K_ext)
        oneK = ext_one(K_ext); zeroK = ext_zero(K_ext)

        FK2 = free_left_module(K_ring, 2; name="Q(sqrt2)^2")
        # T(x, y) = (αx + y, x + αy) => T(e1) = (α, 1), T(e2) = (1, α)
        ext_T_K = extend_generator_map(FK2, FK2, [Any[α, oneK], Any[oneK, α]]; name="T_sqrt2", verify_finite=false)
        mr_K = matrix_realization(ext_T_K.hom; convention=:column_coordinate, verify=true)
        @test mr_K.verified
        @test mr_K.matrix == Any[α oneK; oneK α]

        sol_K = solve_module_equation(ext_T_K.hom, Any[oneK, zeroK])
        @test sol_K.status == :UNIQUE_SOLUTION && sol_K.strategy == :gen4c_gauss_jordan && sol_K.verified
        @test sol_K.particular == Any[α, -oneK]

        # GEN4D EffectiveLinearSpace bridge
        els_K = free_module_to_linear_space(FK2)
        @test els_K.dimension == 2 && els_K.verified

        # D. Phase 3D Field Extension L = ℚ(√2) as ℚ-module -> reproduces multiplication_matrix(1 + α) = [1 2; 1 1]!
        L_mod = extension_as_left_module(K_ext)
        a_el = oneK + α
        T_a = left_multiplication_hom(L_mod, a_el)
        mr_Ta = matrix_realization(T_a; convention=:column_coordinate, verify=true)
        mm_3d = multiplication_matrix(a_el)
        @test mr_Ta.verified
        @test mr_Ta.matrix == Any[1//1 2//1; 1//1 1//1]
        @test mr_Ta.matrix == mm_3d.matrix

        # E. Finite extension 𝔽₄ = 𝔽₂[x]/(x² + x + 1) -> Free 𝔽₄-module 𝔽₄² -> GEN4C exact solve!
        F2_dom = FiniteFieldPrimeDomain(2)
        F2x = univariate_polynomial_ring(F2_dom, :t)
        t_p = generator(F2x)
        F4_ext = algebraic_extension(F2_dom, t_p^2 + t_p + poly_one(F2x); name="F4")
        DF4 = effective_coefficient_domain(F4_ext)
        F4_ring = effective_scalar_ring(DF4)
        ω = extension_generator(F4_ext)
        o4 = ext_one(F4_ext); z4 = ext_zero(F4_ext)
        FF4_2 = free_left_module(F4_ring, 2; name="F4^2")
        ext_F4 = extend_generator_map(FF4_2, FF4_2, [Any[ω, o4], Any[o4, z4]]; name="T_F4", verify_finite=false)
        sol_F4 = solve_module_equation(ext_F4.hom, Any[o4, ω])
        @test sol_F4.status == :UNIQUE_SOLUTION && sol_F4.verified
        @test mod_eq(FF4_2, evaluate_hom(ext_F4.hom, sol_F4.particular), Any[o4, ω]) == :EQUAL
    end

    @testset "6. Formal KernelChecked Module Theorems & ST0/ST1 Longitudinal Constructions" begin
        t, R = _build_formal_unital_ring_fixture("p4a_thm")
        t, M = _build_formal_left_module_fixture(t, R, "p4a_thm.M", "M")
        t, N = _build_formal_left_module_fixture(t, R, "p4a_thm.N", "N")
        t, P = _build_formal_left_module_fixture(t, R, "p4a_thm.P", "P")

        M_car = algebra_carrier(M.additive); N_car = algebra_carrier(N.additive); P_car = algebra_carrier(P.additive)
        M_grp = forget_to_group(M.additive); N_grp = forget_to_group(N.additive); P_grp = forget_to_group(P.additive)

        # Declare module homomorphisms f : M → N and g : N → P
        t, f_gh = declare_group_homomorphism(t, M_grp, N_grp, "p4a_thm.f", "f")
        t, f_scal = declare_axiom(t, "p4a_thm.f_scal", "f preserves scalar",
            scalar_preservation_formula(M.action, N.action, f_gh.map_sym))
        mh_f = module_homomorphism(t, M, N, f_gh, f_scal)

        t, g_gh = declare_group_homomorphism(t, N_grp, P_grp, "p4a_thm.g", "g")
        t, g_scal = declare_axiom(t, "p4a_thm.g_scal", "g preserves scalar",
            scalar_preservation_formula(N.action, P.action, g_gh.map_sym))
        mh_g = module_homomorphism(t, N, P, g_gh, g_scal)

        # T1 & T2: f(0_M) = 0_N and f(-m) = -f(m)
        t, lc_N = prove_left_cancellation(t, N_grp)
        t, inv_uniq_N = prove_inverse_uniqueness(t, N_grp.monoid)
        t, thm_f0 = prove_module_hom_preserves_zero(t, mh_f, lc_N)
        @test verification_class(thm_f0) == KernelChecked
        t, thm_fneg = prove_module_hom_preserves_neg(t, mh_f, thm_f0, inv_uniq_N)
        @test verification_class(thm_fneg) == KernelChecked

        # T3: Composition h = g ∘ f preserves scalar action (KernelChecked!)
        t, h_uop = unary_operation(t, M_car, P_car, "p4a_thm.h", "h")
        t, comp_ax = declare_axiom(t, "p4a_thm.h_comp", "h = g ∘ f",
            map_composition_formula(M_car.symbol, P_car.symbol, f_gh.map_sym, g_gh.map_sym, h_uop.op_sym))
        t, thm_h_scal = prove_module_hom_composition_scalar(t, mh_f, mh_g, h_uop.op_map, h_uop.op_resp_ref, comp_ax)
        @test verification_class(thm_h_scal) == KernelChecked

        # T4 & T5 + Formal ST0 Kernel Construction: ker(f) carrier + add_closed + scalar_closed!
        t, mt2_N = prove_module_zero_vector(t, N, lc_N)
        fker = construct_formal_module_kernel(t, mh_f, mt2_N; key_prefix="p4a_thm.kerf", name="ker(f)")
        t = fker.theory
        @test verification_class(fker.compat_thm) == KernelChecked
        @test verification_class(fker.add_closed_thm) == KernelChecked
        @test verification_class(fker.scalar_closed_thm) == KernelChecked

        # T6: Zero ring module is trivial (∀m∈M, m = 0_M)
        t, lc_M = prove_left_cancellation(t, M_grp)
        t, mt1_M = prove_module_zero_scalar(t, M, lc_M)
        t, zr_ax = declare_axiom(t, "p4a_thm.zero_ring", "1_R = 0_R", zero_ring_hypothesis_formula(R))
        t, thm_triv = prove_zero_ring_module_trivial(t, M, zr_ax, mt1_M)
        @test verification_class(thm_triv) == KernelChecked

        # Formal ST1 rank-2 free module carrier R² + KernelChecked coordinate uniqueness!
        fr2 = construct_formal_free_rank2_carrier(t, R; key="p4a_thm.R2", name="R^2")
        @test verification_class(fr2.coord_unique_thm) == KernelChecked
    end

end
