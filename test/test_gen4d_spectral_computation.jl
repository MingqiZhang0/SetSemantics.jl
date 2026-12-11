using Test
using LinearAlgebra
using Algebra

@testset "JMC-GEN4D: Linear Operators, Matrix Realizations, Invariant Subspaces & Spectral Computation" begin
    rdom = RationalDomain()

    # -----------------------------------------------------------------------
    # 1. Effective Linear Spaces, Linearity Qualification, Conventions & Guards
    # -----------------------------------------------------------------------
    @testset "1. Effective Linear Spaces, Linearity Qualification & Matrix Conventions" begin
        # Zero-dimensional space
        V0 = free_coordinate_space("V0", rdom, 0)
        @test V0.dimension == 0
        @test space_coordinates(V0, Rational{BigInt}[]).status == :UNIQUE_COORDINATES
        @test space_coordinates(V0, Rational{BigInt}[1]).status == :NOT_IN_SPAN
        op0 = matrix_linear_operator("Z0", V0, V0, Matrix{Rational{BigInt}}(undef, 0, 0))
        real0 = matrix_realization(op0)
        @test real0.status == :CLOSED
        spec0 = compute_spectrum(real0)
        @test spec0.status == :EXACT_COMPLETE
        @test spec0.charpoly.polynomial == exact_univariate_poly(rdom, [1])
        @test spec0.minpoly.polynomial == exact_univariate_poly(rdom, [1])

        # Space-identity guard in composition (two distinct 2D spaces cannot compose!)
        V_a = free_coordinate_space("SpaceA", rdom, 2)
        V_b = free_coordinate_space("SpaceB", rdom, 2)
        op_a = matrix_linear_operator("L_a", V_a, V_a, [1 0; 0 2])
        op_b = matrix_linear_operator("L_b", V_b, V_b, [3 0; 0 4])
        r_a = matrix_realization(op_a)
        r_b = matrix_realization(op_b)
        @test_throws ArgumentError compose_realizations(r_b, r_a)

        # Valid composition on same space
        r_aa = compose_realizations(r_a, r_a)
        @test r_aa.status == :CLOSED
        @test r_aa.matrix == Rational{BigInt}[1 0; 0 4]

        # Negative: unverified nonlinear callback f(x) = x^2 MUST be refused!
        V1 = free_coordinate_space("V1", rdom, 1)
        bad_cb = declare_linear_operator("sq", V1, V1, v -> [v[1]^2])
        @test bad_cb.linearity_qualification == :unverified_callback
        r_bad = matrix_realization(bad_cb)
        @test r_bad.status == :UNQUALIFIED_LINEARITY
        @test r_bad.matrix === nothing

        # Distinct: linear_extension_from_callback explicitly records it is a NEW linear extension
        ext_cb = linear_extension_from_callback("sq_ext", V1, V1, v -> [v[1]^2])
        @test ext_cb.linearity_qualification == :linear_extension_from_basis
        r_ext = matrix_realization(ext_cb)
        @test r_ext.status == :CLOSED
        @test "linear_extension_only_not_callback_linearity" in r_ext.dependencies

        # Row vs Column convention distinction & conversion
        M_asym = Rational{BigInt}[1 2; 3 4]
        op_col = matrix_linear_operator("Asym", V_a, V_a, M_asym; convention=:column_coordinate)
        r_col = matrix_realization(op_col; convention=:column_coordinate)
        r_row = to_row_convention(r_col)
        @test r_col.convention == :column_coordinate
        @test r_row.convention == :operator_row_equation
        @test r_row.matrix == transpose(r_col.matrix)
        @test to_column_convention(r_row).matrix == r_col.matrix

        # Negative: rectangular mapping refused by compute_spectrum
        V3 = free_coordinate_space("V3", rdom, 3)
        op_rect = matrix_linear_operator("Rect", V_a, V3, [1 0; 0 1; 1 1])
        @test !is_endomorphism(op_rect)
        spec_rect = compute_spectrum(matrix_realization(op_rect))
        @test spec_rect.status == :INVALID_INPUT

        # Basis transformation & similarity
        V_c = free_coordinate_space("SpaceA_basisC", rdom, 2)
        P = Rational{BigInt}[1 1; 0 1]
        bt = basis_transformation(V_a, V_c, P)
        @test bt.verified
        r_c = similarity_transform(r_a, bt)
        @test r_c.matrix == Rational{BigInt}[1 -1; 0 2]
        # Singular P rejected
        @test_throws ArgumentError basis_transformation(V_a, V_c, Rational{BigInt}[1 1; 1 1])
    end

    # -----------------------------------------------------------------------
    # 2. Exact Characteristic & Minimal Polynomials (Cases A-G + Negative Cases)
    # -----------------------------------------------------------------------
    @testset "2. Exact Characteristic & Minimal Polynomials (Cases A-G)" begin
        # Case A: diag(1, 2, 3) -> (λ-1)(λ-2)(λ-3) = λ³ - 6λ² + 11λ - 6
        A = Rational{BigInt}[1 0 0; 0 2 0; 0 0 3]
        cpA = characteristic_polynomial(A, rdom)
        mpA = minimal_polynomial(A, rdom; charpoly=cpA.polynomial)
        @test cpA.verified && cpA.polynomial == exact_univariate_poly(rdom, [-6, 11, -6, 1])
        @test mpA.verified && mpA.polynomial == cpA.polynomial

        # Case B: [[0,1],[1,0]] -> λ² - 1
        B = Rational{BigInt}[0 1; 1 0]
        cpB = characteristic_polynomial(B, rdom)
        @test cpB.verified && cpB.polynomial == exact_univariate_poly(rdom, [-1, 0, 1])
        # Spectral projectors for B (eigenvalues +1, -1)
        projB = spectral_projectors_two_eigenvalues(B, 1, -1, rdom)
        @test projB.verified && projB.λ1_present && projB.λ2_present

        # Case C: [[2,3],[3,-2]] -> λ² - 13 (irreducible over Q)
        C = Rational{BigInt}[2 3; 3 -2]
        cpC = characteristic_polynomial(C, rdom)
        mpC = minimal_polynomial(C, rdom; charpoly=cpC.polynomial)
        @test cpC.verified && cpC.polynomial == exact_univariate_poly(rdom, [-13, 0, 1])
        @test mpC.verified && mpC.polynomial == cpC.polynomial
        @test isempty(rational_roots(cpC.polynomial))

        # Case D: Jordan block [[1,1],[0,1]] -> (λ-1)², defective!
        D = Rational{BigInt}[1 1; 0 1]
        cpD = characteristic_polynomial(D, rdom)
        mpD = minimal_polynomial(D, rdom; charpoly=cpD.polynomial)
        @test cpD.verified && cpD.polynomial == exact_univariate_poly(rdom, [1, -2, 1])
        @test mpD.verified && mpD.polynomial == cpD.polynomial
        esD = exact_eigenspace(D, 1, rdom)
        @test esD.verified && esD.geometric_multiplicity == 1 # algebraic mult 2, geometric mult 1!
        specD = compute_spectrum(D; domain=rdom)
        @test specD.status == :DEFECTIVE_NOT_DIAGONALIZABLE

        # Case E: Zero matrix 3x3 -> χ = λ³, m = λ
        Z3 = zeros(Rational{BigInt}, 3, 3)
        cpZ = characteristic_polynomial(Z3, rdom)
        mpZ = minimal_polynomial(Z3, rdom; charpoly=cpZ.polynomial)
        @test cpZ.verified && cpZ.polynomial == exact_univariate_poly(rdom, [0, 0, 0, 1])
        @test mpZ.verified && mpZ.polynomial == exact_univariate_poly(rdom, [0, 1])

        # Case F: Repeated eigenvalue, diagonalizable: diag(2, 2, 5) -> χ=(λ-2)²(λ-5), m=(λ-2)(λ-5)
        Fmat = Rational{BigInt}[2 0 0; 0 2 0; 0 0 5]
        cpF = characteristic_polynomial(Fmat, rdom)
        mpF = minimal_polynomial(Fmat, rdom; charpoly=cpF.polynomial)
        @test cpF.verified && poly_degree(cpF.polynomial) == 3
        @test mpF.verified && mpF.polynomial == exact_univariate_poly(rdom, [10, -7, 1])
        @test poly_divides(mpF.polynomial, cpF.polynomial)

        # Case G: Finite field F_3 with irreducible charpoly λ² + 1 (no roots in F_3!)
        f3 = FiniteFieldPrimeDomain(3)
        G_f3 = [0 2; 1 0] # det(λI - G) = λ² - 2 = λ² + 1 mod 3
        cpG = characteristic_polynomial(G_f3, f3)
        mpG = minimal_polynomial(G_f3, f3; charpoly=cpG.polynomial)
        @test cpG.verified && cpG.polynomial == exact_univariate_poly(f3, [1, 0, 1])
        @test mpG.verified && mpG.polynomial == cpG.polynomial
        specG = compute_spectrum(G_f3; domain=f3)
        @test specG.status == :EXACT_COMPLETE
        @test specG.numeric_eigenvalues === nothing

        # Negative: Annihilating polynomial H = 2I satisfies λ² - 4 = 0, but -2 is NOT in σ(H)!
        H2I = Rational{BigInt}[2 0; 0 2]
        ann = annihilator_spectral_constraints(exact_univariate_poly(rdom, [-4, 0, 1]))
        @test !ann.all_roots_guaranteed_present
        @test Set(ann.candidate_rational_roots) == Set([Rational{BigInt}(2), Rational{BigInt}(-2)])
        @test exact_eigenspace(H2I, 2, rdom).is_eigenvalue == true
        @test exact_eigenspace(H2I, -2, rdom).is_eigenvalue == false
        proj2I = spectral_projectors_two_eigenvalues(H2I, 2, -2, rdom)
        @test proj2I.verified && proj2I.λ1_present && !proj2I.λ2_present

        # Negative: Nilpotent H != 0, H² = 0 -> m(λ) = λ², σ(H) = {0}, defective
        N2 = Rational{BigInt}[0 1; 0 0]
        @test minimal_polynomial(N2, rdom).polynomial == exact_univariate_poly(rdom, [0, 0, 1])
        @test inspect_matrix_properties(N2; domain=rdom).is_nilpotent
    end

    # -----------------------------------------------------------------------
    # 3. Experiment 1: Clifford Hamiltonian H = 2A + 3B from Algebraic Relations
    # -----------------------------------------------------------------------
    @testset "3. Clifford Hamiltonian H = 2A + 3B & ℚ(√13) Exact Eigenvector" begin
        gA = nc_generator("A")
        gB = nc_generator("B")
        pA = gnc_gen(rdom, gA)
        pB = gnc_gen(rdom, gB)
        p1 = gnc_one(rdom)
        rels = [
            nc_relation_eq("A2", "A^2 = 1", pA * pA, p1),
            nc_relation_eq("B2", "B^2 = 1", pB * pB, p1),
            nc_relation_eq("AB", "BA = -AB", pB * pA, gnc_smul(Rational{BigInt}(-1), pA * pB)),
        ]
        pres = presented_nc_algebra("clifford2", "Clifford2", rdom, [gA, gB], rels)
        sys = build_rewrite_system(pres, DegLexOrder([gA, gB]))
        comp = complete_rewrite_system(sys)
        @test comp.status == :COMPLETE

        H_nc = gnc_smul(Rational{BigInt}(2), pA) + gnc_smul(Rational{BigInt}(3), pB)
        H2_nf = normal_form(comp.system, H_nc * H_nc; cert=comp.certificate)
        @test H2_nf.polynomial == gnc_smul(Rational{BigInt}(13), p1)

        # Exact matrix representation
        A_mat = Rational{BigInt}[1 0; 0 -1]
        B_mat = Rational{BigInt}[0 1; 1 0]
        H_mat = 2 * A_mat + 3 * B_mat
        @test H_mat == Rational{BigInt}[2 3; 3 -2]
        @test H_mat * H_mat == 13 * Rational{BigInt}[1 0; 0 1]

        specH = compute_spectrum(H_mat; domain=rdom)
        @test specH.status == :NUMERICALLY_VERIFIED
        @test specH.strategy_name == "HermitianSpectrum"
        @test specH.charpoly.polynomial == exact_univariate_poly(rdom, [-13, 0, 1])
        @test specH.minpoly.polynomial == exact_univariate_poly(rdom, [-13, 0, 1])
        @test specH.verification.passed
        @test sort(specH.numeric_eigenvalues) ≈ [-sqrt(13.0), sqrt(13.0)] atol=1e-10

        # Exact eigenvector in ℚ(√13): v = (3, √13 - 2)ᵀ satisfies H v = √13 v
        λ_plus = QuadraticFieldElement(0, 1, 13)
        v1 = QuadraticFieldElement(3, 0, 13)
        v2 = QuadraticFieldElement(-2, 1, 13)
        Hv1 = QuadraticFieldElement(2, 0, 13) * v1 + QuadraticFieldElement(3, 0, 13) * v2
        Hv2 = QuadraticFieldElement(3, 0, 13) * v1 + QuadraticFieldElement(-2, 0, 13) * v2
        @test Hv1 == λ_plus * v1
        @test Hv2 == λ_plus * v2
    end

    # -----------------------------------------------------------------------
    # 4. Experiment 2: Automatic Symmetry Invariant Subspace & Block Decomposition
    # -----------------------------------------------------------------------
    @testset "4. Symmetry Block Decomposition (Explicit, Scrambled, Defective & Non-Commuting)" begin
        S = Rational{BigInt}[1 0 0 0; 0 1 0 0; 0 0 -1 0; 0 0 0 -1]
        H = Rational{BigInt}[2 1 0 0; 1 3 0 0; 0 0 4 2; 0 0 2 1]

        dec = symmetry_invariant_decomposition(H, S, rdom)
        @test dec.status == :COMPLETE_BLOCK_DECOMPOSITION
        @test dec.verified && dec.off_block_zero && dec.charpoly_product_verified
        @test length(dec.blocks) == 2

        # Scrambled non-block-diagonal similarity transform H' = Q⁻¹ H Q, S' = Q⁻¹ S Q
        Q = Rational{BigInt}[1 1 0 0; 0 1 1 0; 0 0 1 1; 1 0 0 1]
        # det(Q) = 1 - 1 = 0? Let's use invertible Q with det != 0:
        Q = Rational{BigInt}[1 1 0 0; 0 1 1 0; 0 0 1 1; 0 0 0 1]
        Q_inv = exact_matrix_inverse(rdom, Q).inverse
        H_prime = Q_inv * H * Q
        S_prime = Q_inv * S * Q
        @test H_prime != H # genuinely scrambled!

        dec_p = symmetry_invariant_decomposition(H_prime, S_prime, rdom)
        @test dec_p.status == :COMPLETE_BLOCK_DECOMPOSITION
        @test dec_p.verified && dec_p.off_block_zero && dec_p.charpoly_product_verified
        spec_blk = compute_spectrum(H_prime; domain=rdom, symmetry=S_prime)
        @test spec_blk.status == :NUMERICALLY_VERIFIED
        @test spec_blk.strategy_name == "InvariantSubspaceBlockSpectrum"
        @test spec_blk.verification.passed
        @test length(spec_blk.symmetry_labels) == 4

        # Negative: commuting but defective S (Jordan block) -> :PARTIAL_DECOMPOSITION
        S_def = Rational{BigInt}[1 1; 0 1]
        A_com = Rational{BigInt}[2 3; 0 2] # commutes with S_def!
        dec_def = symmetry_invariant_decomposition(A_com, S_def, rdom)
        @test dec_def.status == :PARTIAL_DECOMPOSITION

        # Negative: non-commuting S -> :NOT_COMMUTING
        S_nc = Rational{BigInt}[1 0; 0 -1]
        A_nc = Rational{BigInt}[0 1; 1 0]
        dec_nc = symmetry_invariant_decomposition(A_nc, S_nc, rdom)
        @test dec_nc.status == :NOT_COMMUTING
    end

    # -----------------------------------------------------------------------
    # 5. Inner Products, Non-Orthogonal Basis & Generalized Hermitian Spectrum
    # -----------------------------------------------------------------------
    @testset "5. Generalized Hermitian Eigenproblem & Non-Orthogonal Basis" begin
        # Generalized Hermitian: A = [3 1; 1 3], B = [2 0; 0 1] -> λ = (9 ± √17)/4
        Ag = Rational{BigInt}[3 1; 1 3]
        Bg = Rational{BigInt}[2 0; 0 1]
        gres = solve_generalized_eigenproblem(Ag, Bg; domain=rdom)
        @test gres.status == :NUMERICALLY_VERIFIED
        @test gres.verification.passed
        @test sort(gres.eigenvalues) ≈ [(9 - sqrt(17.0))/4, (9 + sqrt(17.0))/4] atol=1e-10

        # Non-orthogonal basis: A = diag(1, 2), P = [1 1; 0 1], A' = P⁻¹AP = [1 -1; 0 2], G = PᵀP = [1 1; 1 2]
        A_prime = Rational{BigInt}[1 -1; 0 2]
        G_mat = Rational{BigInt}[1 1; 1 2]
        ip = inner_product_realization("NonOrtho", G_mat; domain=rdom)
        @test ip.is_positive_definite && ip.verification_method == :exact_sylvester && !ip.is_orthonormal
        props_no = inspect_matrix_properties(A_prime; domain=rdom, gram=ip)
        @test !props_no.is_hermitian
        @test props_no.is_g_self_adjoint == true
        spec_no = compute_spectrum(A_prime; domain=rdom, gram=ip)
        @test spec_no.status == :NUMERICALLY_VERIFIED
        @test occursin("GeneralizedHermitianSpectrum", spec_no.strategy_name)
        @test sort(spec_no.numeric_eigenvalues) ≈ [1.0, 2.0] atol=1e-10

        # Negative: singular B, indefinite B, non-Hermitian B, complex transpose vs adjoint
        @test solve_generalized_eigenproblem(Ag, Rational{BigInt}[1 0; 0 0]; domain=rdom).status == :UNSUPPORTED
        @test solve_generalized_eigenproblem(Ag, Rational{BigInt}[1 0; 0 -1]; domain=rdom).status == :UNSUPPORTED
        @test solve_generalized_eigenproblem(Ag, Rational{BigInt}[1 2; 0 1]; domain=rdom).status == :UNSUPPORTED

        # Complex transpose vs adjoint: [0 im; -im 0] is Hermitian (A† = A) but NOT symmetric (Aᵀ != A)
        pauli_y = ComplexF64[0 im; -im 0]
        py_props = inspect_matrix_properties(pauli_y)
        @test py_props.is_hermitian && !py_props.is_symmetric
    end

    # -----------------------------------------------------------------------
    # 6. Experiment 3: Two-Mode CAR Hamiltonian, Heisenberg Matrix, Spectrum & Fock Check
    # -----------------------------------------------------------------------
    @testset "6. Two-Mode CAR + Pairing: Auto Heisenberg Matrix, Spectrum, Fock Check & Interaction" begin
        c1, c2, d1, d2 = nc_generator("c1"), nc_generator("c2"), nc_generator("d1"), nc_generator("d2")
        pc1, pc2, pd1, pd2 = gnc_gen(rdom, c1), gnc_gen(rdom, c2), gnc_gen(rdom, d1), gnc_gen(rdom, d2)
        p1 = gnc_one(rdom)

        # Standard CAR relations (ordered d1, d2, c1, c2 -> normal ordering)
        car_rels = [
            nc_relation_eq("c1_sq", "c1^2=0", pc1 * pc1, gnc_zero(rdom)),
            nc_relation_eq("c2_sq", "c2^2=0", pc2 * pc2, gnc_zero(rdom)),
            nc_relation_eq("d1_sq", "d1^2=0", pd1 * pd1, gnc_zero(rdom)),
            nc_relation_eq("d2_sq", "d2^2=0", pd2 * pd2, gnc_zero(rdom)),
            nc_relation_eq("c2c1", "c2c1=-c1c2", pc2 * pc1, gnc_smul(Rational{BigInt}(-1), pc1 * pc2)),
            nc_relation_eq("d2d1", "d2d1=-d1d2", pd2 * pd1, gnc_smul(Rational{BigInt}(-1), pd1 * pd2)),
            nc_relation_eq("c1d1", "c1d1=1-d1c1", pc1 * pd1, p1 - pd1 * pc1),
            nc_relation_eq("c2d2", "c2d2=1-d2c2", pc2 * pd2, p1 - pd2 * pc2),
            nc_relation_eq("c1d2", "c1d2=-d2c1", pc1 * pd2, gnc_smul(Rational{BigInt}(-1), pd2 * pc1)),
            nc_relation_eq("c2d1", "c2d1=-d1c2", pc2 * pd1, gnc_smul(Rational{BigInt}(-1), pd1 * pc2)),
        ]
        pres = presented_nc_algebra("car2", "CAR2", rdom, [d1, d2, c1, c2], car_rels)
        sys = build_rewrite_system(pres, DegLexOrder([d1, d2, c1, c2]))
        comp = complete_rewrite_system(sys)
        @test comp.status == :COMPLETE

        # User-defined quadratic Hamiltonian with pairing: ε1=2, ε2=3, t=s=1, Δ=Γ=1
        H_tot = gnc_smul(Rational{BigInt}(2), pd1 * pc1) +
                gnc_smul(Rational{BigInt}(3), pd2 * pc2) +
                (pd1 * pc2) + (pd2 * pc1) +
                (pd1 * pd2) + (pc2 * pc1)

        V_car = effective_nc_linear_space("CAR_1st", [pc1, pc2, pd1, pd2], comp.system;
            cert=comp.certificate, labels=["c1", "c2", "d1", "d2"])
        @test V_car.dimension == 4 && V_car.verified

        D_H = commutator_linear_operator("Heisenberg_D_H", V_car, H_tot; side=:right)
        @test D_H.linearity_qualification == :algebraic_derivation
        real_row = matrix_realization(D_H; convention=:operator_row_equation)
        @test real_row.status == :CLOSED && real_row.verified

        M_expected = Rational{BigInt}[
            2  1  0  1;
            1  3 -1  0;
            0 -1 -2 -1;
            1  0 -1 -3
        ]
        @test real_row.matrix == M_expected

        spec_car = compute_spectrum(real_row)
        @test spec_car.status == :NUMERICALLY_VERIFIED
        @test spec_car.strategy_name == "HermitianSpectrum"
        @test spec_car.charpoly.polynomial == exact_univariate_poly(rdom, [36, 0, -17, 0, 1]) # λ⁴ - 17λ² + 36
        @test spec_car.verification.passed
        expected_evals = sort([-(sqrt(29.0)+sqrt(5.0))/2, -(sqrt(29.0)-sqrt(5.0))/2,
                                (sqrt(29.0)-sqrt(5.0))/2,  (sqrt(29.0)+sqrt(5.0))/2])
        @test sort(spec_car.numeric_eigenvalues) ≈ expected_evals atol=1e-10

        # Independent exact 4x4 Jordan-Wigner Fock matrix verification of M
        a = Rational{BigInt}[0 1; 0 0]
        adag = Rational{BigInt}[0 0; 1 0]
        Z = Rational{BigInt}[1 0; 0 -1]
        I2 = Rational{BigInt}[1 0; 0 1]
        jw_c1 = kron(a, I2);  jw_c2 = kron(Z, a)
        jw_d1 = kron(adag, I2); jw_d2 = kron(Z, adag)
        jw_ops = [jw_c1, jw_c2, jw_d1, jw_d2]
        H_fock = 2 * (jw_d1 * jw_c1) + 3 * (jw_d2 * jw_c2) + (jw_d1 * jw_c2) + (jw_d2 * jw_c1) + (jw_d1 * jw_d2) + (jw_c2 * jw_c1)
        M_auto = real_row.matrix
        for i in 1:4
            lhs = jw_ops[i] * H_fock - H_fock * jw_ops[i]
            rhs = sum(M_auto[i, j] * jw_ops[j] for j in 1:4)
            @test lhs == rhs
        end

        # Interaction U n1 n2 -> :NOT_CLOSED (higher-order terms preserved!)
        H_int = H_tot + gnc_smul(Rational{BigInt}(1), (pd1 * pc1) * (pd2 * pc2))
        D_Hint = commutator_linear_operator("Heisenberg_Interacting", V_car, H_int; side=:right)
        real_int = matrix_realization(D_Hint; convention=:operator_row_equation)
        @test real_int.status == :NOT_CLOSED
        @test !isempty(real_int.missing_directions)
    end

    # -----------------------------------------------------------------------
    # 7. Post-Freeze Generativity Test: Unknown User Algebra yx = xy + 2x
    # -----------------------------------------------------------------------
    @testset "7. Post-Freeze Unknown User Algebra (yx = xy + 2x) + Backflow" begin
        gx, gy = nc_generator("x"), nc_generator("y")
        px, py = gnc_gen(rdom, gx), gnc_gen(rdom, gy)
        p1 = gnc_one(rdom)
        rel = nc_relation_eq("yx", "yx=xy+2x", py * px, px * py + gnc_smul(Rational{BigInt}(2), px))
        pres = presented_nc_algebra("affine2", "AffineLie2", rdom, [gx, gy], [rel])
        sys = build_rewrite_system(pres, DegLexOrder([gx, gy]))
        comp = complete_rewrite_system(sys)
        @test comp.status == :COMPLETE

        V_poly = effective_nc_linear_space("PolyDeg3", [p1, px, px^2, px^3], comp.system;
            cert=comp.certificate, labels=["1", "x", "x^2", "x^3"])
        L_ad = commutator_linear_operator("ad_y", V_poly, py; side=:left) # [y, z]
        real_ad = matrix_realization(L_ad; convention=:column_coordinate)
        @test real_ad.status == :CLOSED && real_ad.verified
        @test real_ad.matrix == Rational{BigInt}[0 0 0 0; 0 2 0 0; 0 0 4 0; 0 0 0 6]

        spec_ad = compute_spectrum(real_ad)
        @test spec_ad.status == :NUMERICALLY_VERIFIED
        @test sort(spec_ad.numeric_eigenvalues) ≈ [0.0, 2.0, 4.0, 6.0] atol=1e-10
        @test Set(first.(spec_ad.exact_rational_eigenvalues)) == Set(Rational{BigInt}[0, 2, 4, 6])

        # Backflow: reconstruct exact eigen-operator for λ = 4 and verify [y, v] == 4 v in algebra!
        es4 = spec_ad.exact_eigenspaces[Rational{BigInt}(4)]
        @test es4.verified && es4.geometric_multiplicity == 1
        v_alg = reconstruct_eigenoperator(real_ad, es4.basis_vectors[1])
        lhs_nf = normal_form(comp.system, nc_commutator(py, v_alg); cert=comp.certificate).polynomial
        rhs_nf = normal_form(comp.system, gnc_smul(Rational{BigInt}(4), v_alg); cert=comp.certificate).polynomial
        @test lhs_nf == rhs_nf
    end
end
