using Test
using Algebra
using SetSemantics

@testset "Algebra Phase 3D: Field Extensions, Algebraic Elements, Minimal Polynomials & Effective Algebraic Fields" begin

    @testset "1. General Simple Extensions, Irreducibility Anti-Forgery & Negative Cases" begin
        Q = RationalDomain()
        Qx = univariate_polynomial_ring(Q, :x)
        x = generator(Qx)

        # Degree-1 trivial extension ℚ[x]/(x - 5) ≅ ℚ
        L1 = algebraic_extension(Q, x - 5; generator_name=:a)
        @test L1.degree == 1
        @test L1.is_trivial_degree_one == true
        @test verify_extension(L1).is_field_verified
        @test extension_generator(L1) == ext_const(L1, 5)

        # Non-field base domain (ℤ) rejected
        Zx = univariate_polynomial_ring(IntegerDomain(), :x)
        zx = generator(Zx)
        @test_throws ArgumentError algebraic_extension(IntegerDomain(), zx^2 - 2)

        # Zero and constant polynomials rejected
        @test_throws ArgumentError algebraic_extension(Q, poly_zero(Qx))
        @test_throws ArgumentError algebraic_extension(Q, poly_const(Qx, 7))

        # Reducible polynomials rejected: x² - 4 in ℚ[x] and x² + 1 = (x+1)² in 𝔽₂[x]
        @test_throws ArgumentError algebraic_extension(Q, x^2 - 4)
        F2 = FiniteFieldPrimeDomain(2)
        F2x = univariate_polynomial_ring(F2, :x)
        tx = generator(F2x)
        @test_throws ArgumentError algebraic_extension(F2, tx^2 + 1)

        # Forged IrreducibilityEvidence MUST be rejected!
        forged_reducible = IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
            :IRREDUCIBLE, Qx.fingerprint, x^2 - 4, :no_rational_root_deg_2_3, nothing,
            Dict{Symbol, Any}(), "forged claim")
        @test !verify_irreducibility_evidence(forged_reducible).verified
        @test_throws ArgumentError algebraic_extension(Q, x^2 - 4; irreducibility_evidence=forged_reducible)

        forged_method = IrreducibilityEvidence{RationalDomain, Rational{BigInt}}(
            :IRREDUCIBLE, Qx.fingerprint, x^2 - 2, :fake_oracle, nothing,
            Dict{Symbol, Any}(), "forged method")
        @test !verify_irreducibility_evidence(forged_method).verified
        @test_throws ArgumentError algebraic_extension(Q, x^2 - 2; irreducibility_evidence=forged_method)

        # Evidence from wrong ring fingerprint rejected
        Qx2 = univariate_polynomial_ring(Q, :x)
        ev_other = check_irreducibility(generator(Qx2)^2 - 2)
        @test_throws ArgumentError algebraic_extension(Q, x^2 - 2; irreducibility_evidence=ev_other)

        # Unknown irreducibility (degree-6 uncertified over ℚ): refused by default,
        # allowed ONLY as :CONDITIONAL_ASSUMED_IRREDUCIBLE (not verified field domain!)
        f6 = x^6 + x + 1
        @test check_irreducibility(f6).status == :UNKNOWN
        @test_throws ArgumentError algebraic_extension(Q, f6)
        L_cond = algebraic_extension(Q, f6; allow_assumed_irreducible=true)
        @test L_cond.qualification == :CONDITIONAL_ASSUMED_IRREDUCIBLE
        @test !L_cond.is_field_verified
        @test_throws ArgumentError effective_coefficient_domain(L_cond)

        # Distinct extensions with identical generator display name :α cannot be mixed!
        La = algebraic_extension(Q, x^2 - 2; generator_name=:α)
        Lb = algebraic_extension(Q, x^2 - 3; generator_name=:α)
        αa = extension_generator(La)
        αb = extension_generator(Lb)
        @test αa != αb
        @test_throws ArgumentError αa + αb
        @test_throws ArgumentError αa * αb

        # Zero inversion & silent Float64 coercion rejected
        @test !ext_inv_verified(ext_zero(La)).invertible
        @test_throws DomainError inv(ext_zero(La))
        @test_throws ArgumentError ext_const(La, 1.5)
        @test_throws ArgumentError coeff_coerce(effective_coefficient_domain(La), 1.414)
    end

    @testset "2. Algebraic Number Fields ℚ(√2), ℚ(∛2), ℚ(i), Bases & Coordinates" begin
        Q = RationalDomain()
        Qx = univariate_polynomial_ring(Q, :x)
        x = generator(Qx)

        # ℚ(√2)
        L2 = algebraic_extension(Q, x^2 - 2; generator_name=:α)
        @test verify_extension(L2).is_field_verified
        α = extension_generator(L2)
        @test α^2 == ext_const(L2, 2)
        inv1 = ext_inv_verified(1 + α)
        @test verify_extension_inverse(inv1).verified
        @test inv1.inverse == α - 1
        @test (3 + 2 * α) * (3 - 2 * α) == ext_one(L2)

        # Power basis & coordinates
        B2 = power_basis(L2)
        @test verify_extension_basis(B2).verified
        @test ext_coordinates(B2, 3 + 2 * α) == Rational{BigInt}[3, 2]
        @test ext_reconstruct(B2, [3, 2]) == 3 + 2 * α

        # Canonical embedding
        emb2 = canonical_embedding(L2)
        @test verify_field_embedding(emb2).verified
        @test embed_element(emb2, 7//3) == ext_const(L2, 7//3)

        # ℚ(∛2)
        L3 = algebraic_extension(Q, x^3 - 2; generator_name=:β)
        @test verify_extension(L3).is_field_verified
        β = extension_generator(L3)
        @test β^3 == ext_const(L3, 2)
        inv_b = ext_inv_verified(β)
        @test verify_extension_inverse(inv_b).verified
        @test inv_b.inverse == (1//2) * β^2
        inv_1pb = ext_inv_verified(1 + β)
        @test verify_extension_inverse(inv_1pb).verified
        @test inv_1pb.inverse == (1//3) * (1 - β + β^2)
        @test verify_extension_basis(power_basis(L3)).verified

        # ℚ(i) & complex conjugation automorphism
        Li = algebraic_extension(Q, x^2 + 1; generator_name=:i)
        @test verify_extension(Li).is_field_verified
        im_u = extension_generator(Li)
        @test im_u^2 == -ext_one(Li)
        @test inv(im_u) == -im_u
        conj_hom = induce_extension_homomorphism(Li, effective_coefficient_domain(Li), canonical_embedding(Li), -im_u)
        @test verify_extension_homomorphism(conj_hom).verified
        @test (3 + 4 * im_u) * apply_extension_hom(conj_hom, 3 + 4 * im_u) == ext_const(Li, 25)

        # Lossless QuadraticFieldElement bridge & selected real embeddings
        Lq = quadratic_extension_from_radicand(2; generator_name=:α)
        q1 = QuadraticFieldElement(1, 1, 2)
        q2 = QuadraticFieldElement(3, -2, 2)
        e1 = from_quadratic_element(Lq, q1)
        e2 = from_quadratic_element(Lq, q2)
        @test to_quadratic_element(e1 + e2) == q1 + q2
        @test to_quadratic_element(e1 * e2) == q1 * q2
        @test to_quadratic_element(inv(e1)) == inv(q1)
        @test_throws ArgumentError quadratic_extension_from_radicand(4)

        epos = selected_real_embedding(Lq, sqrt(2.0))
        eneg = selected_real_embedding(Lq, -sqrt(2.0))
        @test approx_value(epos, extension_generator(Lq)) > 0
        @test approx_value(eneg, extension_generator(Lq)) < 0
        @test_throws ArgumentError selected_real_embedding(Lq, 2.0)
    end

    @testset "3. Finite Field Extensions 𝔽₄, 𝔽₈, Budget Guard & Tower 𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆" begin
        F2 = FiniteFieldPrimeDomain(2)
        F2x = univariate_polynomial_ring(F2, :x)
        x = generator(F2x)

        # 𝔽₄
        F4 = algebraic_extension(F2, x^2 + x + 1; generator_name=:ω, name="𝔽₄")
        @test verify_extension(F4).is_field_verified
        @test F4.characteristic == BigInt(2)
        @test F4.order == BigInt(4)
        ω = extension_generator(F4)
        @test ω^2 == ω + 1
        @test ω^3 == ext_one(F4)
        @test inv(ω) == ω + 1
        @test iszero(ω + ω)   # char 2, NOT ℤ/4ℤ!
        e4 = enumerate_extension_elements(F4)
        @test e4.status == :COMPLETE && length(e4.elements) == 4

        # 𝔽₈
        F8 = algebraic_extension(F2, x^3 + x + 1; generator_name=:α, name="𝔽₈")
        @test verify_extension(F8).is_field_verified
        @test F8.order == BigInt(8) && F8.characteristic == BigInt(2)
        α = extension_generator(F8)
        @test α^3 == α + 1
        @test α * (α^2 + 1) == ext_one(F8)
        e8 = enumerate_extension_elements(F8)
        @test e8.status == :COMPLETE && length(e8.elements) == 8
        @test all(e -> iszero(e) || (e * inv(e) == ext_one(F8)), e8.elements)

        # Enumeration budget guard
        @test enumerate_extension_elements(F8; max_elements=4).status == :RESOURCE_LIMIT

        # Recursive tower 𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆
        DF4 = effective_coefficient_domain(F4)
        F4y = univariate_polynomial_ring(DF4, :y)
        y = generator(F4y)
        g = y^2 + y + poly_const(F4y, ω)
        @test check_irreducibility(g).status == :IRREDUCIBLE
        F16_top = algebraic_extension(DF4, g; generator_name=:β, name="𝔽₁₆")
        @test verify_extension(F16_top).is_field_verified
        @test F16_top.degree == 2
        @test F16_top.order == BigInt(16)
        @test F16_top.characteristic == BigInt(2)
        β = extension_generator(F16_top)
        @test β^2 + β == ext_const(F16_top, ω)

        T = extension_tower(F4, F16_top)
        @test verify_extension_tower(T).verified
        @test tower_degree(T) == 4
        @test length(tower_product_basis(T)) == 4
        elem_test = ext_const(F16_top, ω + 1) + ext_const(F16_top, ω) * β
        fc = tower_coordinates(T, elem_test)
        @test length(fc) == 4
        @test tower_reconstruct(T, fc) == elem_test
    end

    @testset "4. Minimal Polynomials (Simple & Relative over Towers)" begin
        Q = RationalDomain()
        Qx = univariate_polynomial_ring(Q, :x)
        x = generator(Qx)
        L2 = algebraic_extension(Q, x^2 - 2; generator_name=:α)
        α = extension_generator(L2)

        # m_{1+α, ℚ}(t) = t² - 2t - 1
        mp1 = algebraic_minimal_polynomial(1 + α; var=:t)
        @test verify_algebraic_minimal_polynomial(mp1).verified
        @test mp1.degree == 2
        tvar = generator(mp1.polynomial.ring)
        @test mp1.polynomial == tvar^2 - 2 * tvar - 1

        # m_{α², ℚ}(t) = t - 2 (NOT x² - 2!)
        mp2 = algebraic_minimal_polynomial(α^2; var=:t)
        @test verify_algebraic_minimal_polynomial(mp2).verified
        @test mp2.degree == 1
        @test mp2.polynomial == generator(mp2.polynomial.ring) - 2

        # Relative minimal polynomial of α over ℚ(√2) itself is t - α
        DL2 = effective_coefficient_domain(L2)
        mp_self = algebraic_minimal_polynomial(α; base_field=DL2, var=:t)
        @test verify_algebraic_minimal_polynomial(mp_self).verified
        @test mp_self.degree == 1

        # Tower 𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆: m_{β, 𝔽₄} = t² + t + ω, m_{β, 𝔽₂} = t⁴ + t + 1
        F2 = FiniteFieldPrimeDomain(2)
        F2x = univariate_polynomial_ring(F2, :x)
        F4 = algebraic_extension(F2, generator(F2x)^2 + generator(F2x) + 1; generator_name=:ω)
        DF4 = effective_coefficient_domain(F4)
        F4y = univariate_polynomial_ring(DF4, :y)
        y = generator(F4y)
        F16_top = algebraic_extension(DF4, y^2 + y + poly_const(F4y, extension_generator(F4)); generator_name=:β)
        T = extension_tower(F4, F16_top)
        β = extension_generator(F16_top)

        mp_f4 = algebraic_minimal_polynomial(β; tower=T, base_field=DF4, var=:t)
        @test verify_algebraic_minimal_polynomial(mp_f4; tower=T).verified
        @test mp_f4.degree == 2

        mp_f2 = algebraic_minimal_polynomial(β; tower=T, base_field=F2, var=:t)
        @test verify_algebraic_minimal_polynomial(mp_f2; tower=T).verified
        @test mp_f2.degree == 4
        t2 = generator(mp_f2.polynomial.ring)
        @test mp_f2.polynomial == t2^4 + t2 + 1
    end

    @testset "5. Extension Homomorphisms, 𝔽₁₆ Isomorphism, Frobenius & Separability" begin
        F2 = FiniteFieldPrimeDomain(2)
        F2x = univariate_polynomial_ring(F2, :x)
        F4 = algebraic_extension(F2, generator(F2x)^2 + generator(F2x) + 1; generator_name=:ω)
        DF4 = effective_coefficient_domain(F4)
        F4y = univariate_polynomial_ring(DF4, :y)
        y = generator(F4y)
        F16_tow = algebraic_extension(DF4, y^2 + y + poly_const(F4y, extension_generator(F4)); generator_name=:β)
        T = extension_tower(F4, F16_tow)
        β = extension_generator(F16_tow)

        F2z = univariate_polynomial_ring(F2, :z)
        z = generator(F2z)
        F16_dir = algebraic_extension(F2, z^4 + z + 1; generator_name=:γ)
        DF16_dir = effective_coefficient_domain(F16_dir)
        DF16_tow = effective_coefficient_domain(F16_tow)
        γ = extension_generator(F16_dir)

        # Two distinct objects even though both have order 16!
        @test F16_tow != F16_dir

        # Invalid generator image (does not satisfy defining polynomial) MUST be rejected!
        @test_throws ArgumentError induce_extension_homomorphism(F4, DF16_dir, canonical_embedding(F16_dir), ext_one(F16_dir))

        # Valid mutually inverse isomorphisms
        phi_F4 = induce_extension_homomorphism(F4, DF16_dir, canonical_embedding(F16_dir), γ^2 + γ)
        phi_fwd = induce_extension_homomorphism(F16_tow, DF16_dir, as_field_embedding(phi_F4), γ)
        psi_inv = induce_extension_homomorphism(F16_dir, DF16_tow, T.total_embedding, β)
        @test verify_finite_field_isomorphism(phi_fwd, psi_inv).verified

        # Frobenius (absolute vs relative, and refused in char 0)
        frob_abs = frobenius_map(F16_tow; relative_to_base=false)
        frob_rel = frobenius_map(F16_tow; relative_to_base=true)
        @test frob_abs.exponent == BigInt(2)
        @test frob_rel.exponent == BigInt(4)
        @test verify_frobenius_map(frob_abs).verified
        @test verify_frobenius_map(frob_rel).verified
        orb = frobenius_orbit(β; relative_to_base=true)
        @test orb.status == :COMPLETE && orb.period == 2

        Q = RationalDomain()
        Qx = univariate_polynomial_ring(Q, :x)
        L2 = algebraic_extension(Q, generator(Qx)^2 - 2)
        @test_throws ArgumentError frobenius_map(L2)

        # Separability & imperfect-field inseparability: f(x) = x² - t over 𝔽₂(t)
        @test check_separability(generator(Qx)^2 - 2).is_separable
        @test !check_separability((generator(Qx) - 1)^2).is_separable

        F2t_ring = univariate_polynomial_ring(F2, :t)
        F2t_field = fraction_field(F2t_ring)
        DF2t = RationalFunctionDomain(F2t_field)
        F2t_x = univariate_polynomial_ring(DF2t, :x)
        xv = generator(F2t_x)
        t_rf = rational_function(F2t_field, generator(F2t_ring), poly_one(F2t_ring))
        insep_poly = xv^2 - poly_const(F2t_x, t_rf)
        sep_res = check_separability(insep_poly)
        @test sep_res.status == :INSEPARABLE
        @test !sep_res.is_separable
        @test poly_iszero(sep_res.derivative)
    end

    @testset "6. Multiplication Matrix, Field Trace & Field Norm (Simple & Tower)" begin
        Q = RationalDomain()
        Qx = univariate_polynomial_ring(Q, :x)
        x = generator(Qx)

        L2 = algebraic_extension(Q, x^2 - 2; generator_name=:α)
        α = extension_generator(L2)
        a = 1 + α
        b = 3 - α
        mm = multiplication_matrix(a)
        @test mm.matrix == Rational{BigInt}[1 2; 1 1]
        @test field_trace(a) == 2//1
        @test field_norm(a) == -1//1
        @test verify_trace_and_norm(a).verified
        # Linearity of Tr and multiplicativity of N
        @test field_trace(a + b) == field_trace(a) + field_trace(b)
        @test field_trace(5 * a) == 5 * field_trace(a)
        @test field_norm(a * b) == field_norm(a) * field_norm(b)
        @test field_norm(ext_one(L2)) == 1//1

        L3 = algebraic_extension(Q, x^3 - 2; generator_name=:β)
        β = extension_generator(L3)
        @test field_trace(β) == 0//1
        @test field_norm(β) == 2//1
        @test field_norm(1 + β) == 3//1
        @test verify_trace_and_norm(1 + β).verified

        # Tower transitivity of Tr and N on 𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆
        F2 = FiniteFieldPrimeDomain(2)
        F2x = univariate_polynomial_ring(F2, :x)
        F4 = algebraic_extension(F2, generator(F2x)^2 + generator(F2x) + 1; generator_name=:ω)
        DF4 = effective_coefficient_domain(F4)
        F4y = univariate_polynomial_ring(DF4, :y)
        y = generator(F4y)
        F16_top = algebraic_extension(DF4, y^2 + y + poly_const(F4y, extension_generator(F4)); generator_name=:β)
        T = extension_tower(F4, F16_top)
        β16 = extension_generator(F16_top)
        @test field_trace(β16; tower=T) == field_trace(field_trace(β16))
        @test field_norm(β16; tower=T) == field_norm(field_norm(β16))
    end

    @testset "7. Effective CoefficientDomain Reuse: Phase 3C, GEN4B, GEN4C" begin
        Q = RationalDomain()
        Qx = univariate_polynomial_ring(Q, :x)
        L2 = algebraic_extension(Q, generator(Qx)^2 - 2; generator_name=:α)
        DL2 = effective_coefficient_domain(L2)
        α = extension_generator(L2)

        # GEN4C exact linear solve: [α 1; 1 α][x, y]ᵀ = [1, 0]ᵀ => [α, -1]
        M = Matrix{coeff_type(DL2)}([α ext_one(L2); ext_one(L2) α])
        rhs = coeff_type(DL2)[ext_one(L2), ext_zero(L2)]
        unks = [ScalarUnknown("x", DL2), ScalarUnknown("y", DL2)]
        sys = ExactLinearSystem{typeof(DL2), coeff_type(DL2)}(DL2, M, rhs, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres = solve_exact_linear_system(sys)
        @test lres.status == :UNIQUE_SOLUTION
        @test verify_linear_solution_space(sys, lres.solution_space).valid
        @test lres.solution_space.particular == [α, -ext_one(L2)]

        # GEN4C inconsistent system over ℚ(√2)
        M_inc = Matrix{coeff_type(DL2)}([α ext_const(L2, 2); ext_one(L2) α])
        rhs_inc = coeff_type(DL2)[ext_one(L2), ext_zero(L2)]
        sys_inc = ExactLinearSystem{typeof(DL2), coeff_type(DL2)}(DL2, M_inc, rhs_inc, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres_inc = solve_exact_linear_system(sys_inc)
        @test lres_inc.status == :NO_SOLUTION
        @test verify_inconsistency_certificate(sys_inc, lres_inc.inconsistency_cert).valid

        # GEN4B noncommutative algebra over ℚ(√2): H = αA + B => H² = 3I
        gA = nc_generator("A"; display_name="A", algebra_id="test3d_clifford")
        gB = nc_generator("B"; display_name="B", algebra_id="test3d_clifford")
        A = gnc_gen(DL2, gA); B = gnc_gen(DL2, gB); I_nc = gnc_one(DL2)
        rels = [nc_relation_eq("A2", "A²=I", A*A, I_nc), nc_relation_eq("B2", "B²=I", B*B, I_nc), nc_relation_eq("AB", "AB+BA=0", A*B + B*A, gnc_zero(DL2))]
        rws = build_rewrite_system(presented_nc_algebra("test3d_clifford", "Clifford", DL2, [gA, gB], rels), DegLexOrder([gA, gB]))
        H_nc = gnc_smul(α, A) + B
        @test normal_form(rws, H_nc * H_nc).polynomial == gnc_const(DL2, ext_const(L2, 3))

        # Phase 3C polynomial GCD over ℚ(√2)[z]
        L2z = univariate_polynomial_ring(DL2, :z)
        z = generator(L2z)
        p1 = (z - poly_const(L2z, α)) * (z - poly_const(L2z, ext_one(L2)))
        p2 = (z - poly_const(L2z, α)) * (z + poly_const(L2z, α))
        gev = extended_gcd(p1, p2)
        @test verify_gcd_evidence(gev).verified
        @test gev.gcd_val == (z - poly_const(L2z, α))
    end

    @testset "8. Longitudinal Exact Algebraic Spectrum & Diagonalization (Positive & Negative)" begin
        Q = RationalDomain()

        # H = [2 3; 3 -2] -> χ_H(λ) = λ² - 13 -> L = ℚ[λ]/(λ² - 13) -> exact diagonalization!
        H = [2 3; 3 -2]
        sp = compute_algebraic_spectrum(H, Q; var=:λ, generator_name=:α)
        @test sp.status == :EXACT_DIAGONALIZED_OVER_EXTENSION
        @test sp.verified
        @test sp.is_splitting_complete
        @test verify_algebraic_spectrum(sp).verified
        @test length(sp.extension_branches) == 1
        @test length(sp.extension_branches[1].roots_in_extension) == 2
        @test sp.diagonalization !== nothing && sp.diagonalization.verified

        # Defective matrix [1 1; 0 1] MUST NOT be claimed diagonalizable!
        J = [1 1; 0 1]
        sp_def = compute_algebraic_spectrum(J, Q)
        @test sp_def.status == :EXACT_COMPLETE_DEFECTIVE
        @test sp_def.diagonalization === nothing

        # 3×3 companion matrix of x³ - 2 -> honest :PARTIAL_SINGLE_ROOT_EXTENSION (NOT splitting field!)
        C = [0 0 2; 1 0 0; 0 1 0]
        sp3 = compute_algebraic_spectrum(C, Q; var=:λ, generator_name=:β)
        @test sp3.status == :PARTIAL_SINGLE_ROOT_EXTENSION
        @test !sp3.is_splitting_complete
        @test sp3.diagonalization === nothing
        @test sp3.verified
        @test length(sp3.extension_branches) == 1
        @test length(sp3.extension_branches[1].roots_in_extension) == 1
        @test sp3.extension_branches[1].eigenspaces[1].geometric_multiplicity == 1

        # Non-square matrix rejected
        @test compute_algebraic_spectrum([1 2 3; 4 5 6], Q).status == :INVALID_INPUT
    end

    @testset "9. Formal KernelChecked Field Homomorphism Theorems (SetSemantics)" begin
        function _make_ur_3d(t, prefix, name)
            t, c = algebraic_carrier(t, "$(prefix).car", name)
            t, add_op = binary_operation(t, c, "$(prefix).add", "+_$(name)")
            t, mul_op = binary_operation(t, c, "$(prefix).mul", "*_$(name)")
            t, add_sg = declare_semigroup(t, magma(t, c, add_op), "$(prefix).add_sg", "$(name)+")
            t, add_mon = declare_monoid(t, add_sg, "$(prefix).add_mon", "$(name)+")
            t, add_grp = declare_group(t, add_mon, "$(prefix).add_grp", "$(name)+")
            t, add_ag = declare_abelian_group(t, add_grp, "$(prefix).add_ag", "$(name)+")
            t, mul_sg = declare_semigroup(t, magma(t, c, mul_op), "$(prefix).mul_sg", "$(name)*")
            t, r = declare_ring(t, add_ag, mul_sg, "$(prefix).ring", name)
            t, ur = declare_unital_ring(t, r, "$(prefix).uring", name)
            return t, r, ur
        end

        t = TheorySnapshot(SemanticSetCore())
        t, rK, urK = _make_ur_3d(t, "test3d.formal.K", "K")
        t, drK = declare_division_ring(t, urK, "test3d.formal.drK", "DR_K")
        t, rL, urL = _make_ur_3d(t, "test3d.formal.L", "L")
        t, ntL = declare_axiom(t, "test3d.formal.L.nontriv", "L nontrivial", nontrivial_ring_formula(urL))
        t, rh = declare_ring_homomorphism(t, rK, rL, "test3d.formal.hom", "f")
        t, op_ax = declare_axiom(t, "test3d.formal.hom.one", "f(1)=1",
            unital_one_preservation_formula(urK, urL, rh.additive_hom.map_sym))
        uh = unital_ring_homomorphism(t, urK, urL, rh, op_ax)

        t, th1 = prove_field_hom_preserves_nonzero(t, drK, urL, ntL, uh)
        @test th1 isa Theorem
        @test th1.statement == field_hom_preserves_nonzero_formula(drK, urL, rh.additive_hom.map_sym)

        t, th2 = prove_unital_hom_preserves_inverse_pair(t, uh)
        @test th2 isa Theorem
        @test th2.statement == unital_hom_preserves_inverse_pair_formula(urK, urL, rh.additive_hom.map_sym)

        t, th3 = prove_unital_hom_preserves_square(t, uh)
        @test th3 isa Theorem
        @test th3.statement == unital_hom_preserves_square_formula(urK, urL, rh.additive_hom.map_sym)
    end

end
