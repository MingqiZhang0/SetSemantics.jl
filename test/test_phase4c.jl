using Test
using SetSemantics
using Algebra

@testset "Algebra Phase 4C: PID Modules, Smith Normal Form & Rational Canonical Form" begin

    @testset "1. Effective PID Contracts & Negative Qualification" begin
        Z = integer_effective_pid()
        @test pid_is_unit(Z, BigInt(1))
        @test pid_is_unit(Z, BigInt(-1))
        @test !pid_is_unit(Z, BigInt(2))
        @test !pid_is_unit(Z, BigInt(0))
        @test_throws ArgumentError pid_unit_inv(Z, BigInt(2))
        @test_throws ArgumentError pid_coerce(Z, true)
        @test_throws ArgumentError pid_coerce(Z, 1.5)

        # Exact divisibility edge cases
        @test pid_exact_div(Z, BigInt(0), BigInt(0)).divides
        @test !pid_exact_div(Z, BigInt(5), BigInt(0)).divides
        @test pid_exact_div(Z, BigInt(0), BigInt(5)).divides
        @test pid_exact_div(Z, BigInt(12), BigInt(-3)).quotient == BigInt(-4)
        @test !pid_exact_div(Z, BigInt(7), BigInt(3)).divides

        # Non-Euclidean polynomial rings refused
        Zx = univariate_polynomial_ring(IntegerDomain(), :x)
        @test_throws ArgumentError polynomial_effective_pid(Zx)

        # Valid polynomial PID over Q
        Qx = univariate_polynomial_ring(RationalDomain(), :x)
        RQx = polynomial_effective_pid(Qx)
        x = generator(Qx)
        @test pid_is_unit(RQx, poly_const(Qx, 3 // 1))
        @test !pid_is_unit(RQx, x)
        @test !pid_is_unit(RQx, poly_zero(Qx))
        @test_throws ArgumentError pid_unit_inv(RQx, x)
    end

    @testset "2. Unimodular Matrix Operations" begin
        Z = integer_effective_pid()
        @test_throws ArgumentError elem_row_scale(Z, 1, BigInt(2))
        @test_throws ArgumentError elem_col_scale(Z, 1, BigInt(0))

        # [2] is NOT unimodular over Z
        M2 = ring_matrix(Z, reshape([2], 1, 1))
        @test !verify_unimodular_matrix(M2, M2)
    end

    @testset "3. Smith Normal Form — Core Integer, Polynomial & Boundary Cases" begin
        Z = integer_effective_pid()

        # Basic 2x2: [2 4; 6 8] -> diag(2, 4)
        A1 = ring_matrix(Z, [2 4; 6 8])
        res1 = smith_normal_form(A1)
        @test res1.status == :VERIFIED
        @test res1.invariant_factors == BigInt[2, 4]
        @test verify_smith_normal_form(res1).verified

        # Divisibility chain counterexamples
        for (diag_in, expected) in [
            ([6, 10], BigInt[2, 30]),
            ([2, 3], BigInt[1, 6]),
            ([4, 6, 10], BigInt[2, 2, 60]),
        ]
            Ad = ring_diag_matrix(Z, diag_in)
            rd = smith_normal_form(Ad)
            @test rd.status == :VERIFIED
            @test rd.invariant_factors == expected
            @test verify_smith_normal_form(rd).verified
        end

        # Non-square rank-deficient 3x4
        A34 = ring_matrix(Z, [2 4 0 2; 6 8 0 6; 0 0 0 0])
        r34 = smith_normal_form(A34)
        @test r34.status == :VERIFIED
        @test r34.rank == 2
        @test r34.invariant_factors == BigInt[2, 4]
        @test verify_smith_normal_form(r34).verified

        # Dimension boundaries: 0x0, 0x3, 3x0, zero matrix, 1x1
        for (m, n) in [(0, 0), (0, 3), (3, 0), (2, 3)]
            Az = ring_zero_matrix(Z, m, n)
            rz = smith_normal_form(Az)
            @test rz.status == :VERIFIED
            @test rz.rank == 0
            @test isempty(rz.invariant_factors)
            @test verify_smith_normal_form(rz).verified
        end
        A11 = ring_matrix(Z, reshape([-7], 1, 1))
        r11 = smith_normal_form(A11)
        @test r11.status == :VERIFIED
        @test r11.invariant_factors == BigInt[7]
        @test verify_smith_normal_form(r11).verified

        # Polynomial SNF over Q[x]: diag(x, x+1) -> diag(1, x(x+1))
        Qx = univariate_polynomial_ring(RationalDomain(), :x)
        RQx = polynomial_effective_pid(Qx)
        x = generator(Qx)
        Ap = ring_diag_matrix(RQx, [x, poly_add(x, poly_one(Qx))])
        rp = smith_normal_form(Ap)
        @test rp.status == :VERIFIED
        @test rp.invariant_factors == [poly_one(Qx), poly_mul(x, poly_add(x, poly_one(Qx)))]
        @test verify_smith_normal_form(rp).verified

        # Resource budget exhaustion
        r_lim = smith_normal_form(A34; max_ops=1)
        @test r_lim.status == :RESOURCE_LIMIT

        # Negative verifier test: tampered diagonal failing divisibility chain
        bad_D = ring_diag_matrix(Z, [6, 10])
        bad_res = SmithNormalFormResult{BigInt}(
            :VERIFIED, Z, bad_D, bad_D,
            ring_identity_matrix(Z, 2), ring_identity_matrix(Z, 2),
            ring_identity_matrix(Z, 2), ring_identity_matrix(Z, 2),
            BigInt[6, 10], 2, ElementaryMatrixOperation{BigInt}[], ElementaryMatrixOperation{BigInt}[],
            0, 0, "tampered"
        )
        @test !verify_smith_normal_form(bad_res).verified
    end

    @testset "4. PID Linear Solving, Submodules & Column HNF" begin
        Z = integer_effective_pid()

        # 2x = 1 has NO integer solution
        A2 = ring_matrix(Z, reshape([2], 1, 1))
        sol_no = solve_pid_linear_system(A2, [1])
        @test sol_no.status == :INCONSISTENT
        @test sol_no.inconsistency_kind == :DIVISIBILITY_OBSTRUCTION
        @test verify_pid_linear_solution(sol_no).verified

        # Zero-row obstruction
        A34 = ring_matrix(Z, [2 4 0 2; 6 8 0 6; 0 0 0 0])
        sol_zr = solve_pid_linear_system(A34, [2, 6, 1])
        @test sol_zr.status == :INCONSISTENT
        @test sol_zr.inconsistency_kind == :ZERO_ROW_OBSTRUCTION
        @test verify_pid_linear_solution(sol_zr).verified

        # Solvable with nontrivial kernel
        sol_ok = solve_pid_linear_system(A34, [2, 6, 0])
        @test sol_ok.status == :SOLVED
        @test length(sol_ok.kernel_basis) == 2
        @test verify_pid_linear_solution(sol_ok).verified

        # Submodule free basis, membership, sum & intersection
        im_sub = pid_image_submodule(A34)
        @test length(im_sub.basis_vectors) == 2
        @test pid_submodule_contains(im_sub, [2, 6, 0]).in_submodule
        @test !pid_submodule_contains(im_sub, [1, 0, 0]).in_submodule

        N1 = pid_image_submodule(ring_matrix(Z, reshape([2, 0], 2, 1)))
        N2 = pid_image_submodule(ring_matrix(Z, reshape([3, 0], 2, 1)))
        N_sum = pid_submodule_sum(N1, N2)
        N_int = pid_submodule_intersection(N1, N2)
        @test pid_submodule_contains(N_sum, [1, 0]).in_submodule
        @test pid_submodule_contains(N_int, [6, 0]).in_submodule
        @test !pid_submodule_contains(N_int, [2, 0]).in_submodule

        # Column HNF over Z
        hnf = column_hermite_normal_form(A34)
        @test verify_column_hnf(hnf).verified
    end

    @testset "5. Finitely Presented Modules, Torsion, Annihilators, Homs & CRT" begin
        Z = integer_effective_pid()
        # Z^3 / im(A34) ≅ Z ⊕ Z/2Z ⊕ Z/4Z
        A34 = ring_matrix(Z, [2 4 0 2; 6 8 0 6; 0 0 0 0])
        M = finitely_presented_module(A34; name="M_mixed")
        dec = decompose_presented_module(M)
        @test dec.free_rank == 1
        @test dec.torsion_factors == BigInt[2, 4]
        @test !dec.is_free
        @test !dec.is_torsion
        @test verify_module_decomposition(dec).verified
        @test module_annihilator(dec) == BigInt(0)

        # Torsion element vs non-torsion element
        t_gens = torsion_submodule_generators(dec)
        @test length(t_gens) == 2
        @test is_torsion_element(dec, t_gens[1]).is_torsion
        @test element_annihilator(dec, t_gens[1]) == BigInt(2)
        @test element_annihilator(dec, t_gens[2]) == BigInt(4)
        @test !is_torsion_element(dec, [0, 0, 1]).is_torsion

        # Unit factor diag(1, 2, 0) -> Z ⊕ Z/2Z (unit 1 is NOT a torsion summand!)
        M_u = finitely_presented_module(ring_diag_matrix(Z, [1, 2, 0]); name="M_unit")
        dec_u = decompose_presented_module(M_u)
        @test dec_u.free_rank == 1
        @test dec_u.torsion_factors == BigInt[2]
        @test length(dec_u.unit_indices) == 1
        @test verify_module_decomposition(dec_u).verified

        # Pure torsion Z/2Z ⊕ Z/4Z -> module annihilator = 4
        M_tor = finitely_presented_module(ring_diag_matrix(Z, [2, 4]); name="M_tor")
        dec_tor = decompose_presented_module(M_tor)
        @test dec_tor.is_torsion
        @test module_annihilator(dec_tor) == BigInt(4)

        # Induced module homomorphism: Z/2Z -> Z/4Z
        M2 = finitely_presented_module(ring_matrix(Z, reshape([2], 1, 1)); name="Z/2Z")
        M4 = finitely_presented_module(ring_matrix(Z, reshape([4], 1, 1)); name="Z/4Z")
        @test !check_induced_module_hom(M2, M4, ring_matrix(Z, reshape([1], 1, 1))).well_defined
        @test check_induced_module_hom(M2, M4, ring_matrix(Z, reshape([2], 1, 1))).well_defined

        # CRT isomorphism: Z/12Z ≅ Z/4Z ⊕ Z/3Z and Z/72Z ≅ Z/8Z ⊕ Z/9Z
        for (a, b) in [(BigInt(4), BigInt(3)), (BigInt(8), BigInt(9))]
            iso = crt_cyclic_isomorphism(Z, a, b)
            for x in 0:(Int(a * b) - 1)
                r1, r2 = iso.forward(x)
                @test iso.inverse(r1, r2) == BigInt(x)
            end
        end
    end

    @testset "6. K[x]-Modules, Invariant Factors & Rational Canonical Form" begin
        Q = RationalDomain()
        V2 = coordinate_vector_space(Q, 2; name="Q^2")
        B2 = canonical_basis(V2)

        # Same char poly (x-1)^2, NOT similar: J = [1 1; 0 1] vs I = [1 0; 0 1]
        T_J = linear_map_from_matrix(V2, V2, B2, B2, [1//1 1//1; 0//1 1//1]; name="J")
        T_I = linear_map_from_matrix(V2, V2, B2, B2, [1//1 0//1; 0//1 1//1]; name="I")
        sim_JI = check_operators_similar(T_J, T_I)
        @test !sim_JI.similar
        @test length(sim_JI.invariant_factors_1) == 1
        @test length(sim_JI.invariant_factors_2) == 2
        @test verify_rational_canonical_form(sim_JI.rcf_1).verified
        @test verify_rational_canonical_form(sim_JI.rcf_2).verified

        # Same char poly x^6 AND same min poly x^3, NOT similar: J3⊕J3 vs J3⊕J2⊕J1
        V6 = coordinate_vector_space(Q, 6; name="Q^6")
        B6 = canonical_basis(V6)
        M_33 = fill(0//1, 6, 6); M_33[1,2]=1//1; M_33[2,3]=1//1; M_33[4,5]=1//1; M_33[5,6]=1//1
        M_321 = fill(0//1, 6, 6); M_321[1,2]=1//1; M_321[2,3]=1//1; M_321[4,5]=1//1
        T_33 = linear_map_from_matrix(V6, V6, B6, B6, M_33; name="J3+J3")
        T_321 = linear_map_from_matrix(V6, V6, B6, B6, M_321; name="J3+J2+J1")
        sim_6 = check_operators_similar(T_33, T_321)
        @test !sim_6.similar
        @test length(sim_6.invariant_factors_1) == 2
        @test length(sim_6.invariant_factors_2) == 3
        @test to_exact_univariate_poly(sim_6.rcf_1.characteristic_poly) == to_exact_univariate_poly(sim_6.rcf_2.characteristic_poly)
        @test to_exact_univariate_poly(sim_6.rcf_1.minimal_poly) == to_exact_univariate_poly(sim_6.rcf_2.minimal_poly)
        @test verify_rational_canonical_form(sim_6.rcf_1).verified
        @test verify_rational_canonical_form(sim_6.rcf_2).verified

        # Irreducible char poly x^2 + 1 over Q (no complex numbers needed!)
        T_rot = linear_map_from_matrix(V2, V2, B2, B2, [0//1 -1//1; 1//1 0//1]; name="Rot90")
        rcf_rot = rational_canonical_form(T_rot)
        @test verify_rational_canonical_form(rcf_rot).verified
        @test length(rcf_rot.invariant_factors) == 1

        # Multi-block 5D operator conjugated by nontrivial invertible matrix Q_mat
        Qx = univariate_polynomial_ring(Q, :x)
        x = generator(Qx)
        f1 = poly_add(poly_mul(x, x), poly_one(Qx))                       # x^2 + 1
        f2 = poly_mul(f1, poly_sub(x, poly_const(Qx, 2//1)))              # (x^2 + 1)(x - 2)
        C1 = companion_matrix(Q, f1)
        C2 = companion_matrix(Q, f2)
        C_blk = fill(0//1, 5, 5)
        C_blk[1:2, 1:2] = C1
        C_blk[3:5, 3:5] = C2
        Q_mat = Rational{BigInt}[1 1 0 0 1; 0 1 1 0 0; 0 0 1 1 0; 0 0 0 1 1; 0 0 0 0 1]
        Q_inv = exact_matrix_inverse(Q, Q_mat).inverse
        A5 = Q_mat * C_blk * Q_inv
        V5 = coordinate_vector_space(Q, 5; name="Q^5")
        B5 = canonical_basis(V5)
        T5 = linear_map_from_matrix(V5, V5, B5, B5, A5; name="T5_conj")
        T5_blk = linear_map_from_matrix(V5, V5, B5, B5, C_blk; name="T5_blk")
        rcf5 = rational_canonical_form(T5)
        @test verify_rational_canonical_form(rcf5).verified
        @test [to_exact_univariate_poly(f) for f in rcf5.invariant_factors] == [to_exact_univariate_poly(f1), to_exact_univariate_poly(f2)]
        sim5 = check_operators_similar(T5, T5_blk)
        @test sim5.similar
        @test sim5.similarity_matrix * A5 == C_blk * sim5.similarity_matrix

        # Non-standard mathematical object: d/dt on polynomial_vector_space P_3(Q)
        Vp = polynomial_vector_space(Q; maximum_degree=3, var=:t, name="P_3(Q)")
        Bp = canonical_basis(Vp)
        T_diff = effective_linear_map(Vp, Vp, p -> poly_derivative(p); name="d/dt", qualification=:algebraic_derivation)
        rcf_diff = rational_canonical_form(T_diff; basis=Bp)
        @test verify_rational_canonical_form(rcf_diff).verified
        @test length(rcf_diff.invariant_factors) == 1
        @test poly_degree(rcf_diff.invariant_factors[1]) == 4
        @test rcf_diff.cyclic_generators[1] isa UnivariatePolynomial

        # Cyclic subspace test
        cs = cyclic_subspace(T_diff, Bp.vectors[3]) # t^2 -> {t^2, 2t, 2}, dim 3
        @test cs.dimension == 3
        @test poly_degree(cs.annihilating_poly) == 3
    end

    @testset "7. Formal KernelChecked Theorems (Phase 4C)" begin
        # F1: prove_one_divides_all on a UnitalRing
        th = TheorySnapshot()
        th, R_car = algebraic_carrier(th, "p4c_R", "R")
        th, add_op = binary_operation(th, R_car, "p4c_add", "+")
        th, mul_op = binary_operation(th, R_car, "p4c_mul", "*")
        add_mag = magma(th, R_car, add_op)
        mul_mag = magma(th, R_car, mul_op)
        th, add_sg = declare_semigroup(th, add_mag, "p4c_asg", "R_add_sg")
        th, add_mon = declare_monoid(th, add_sg, "p4c_amon", "R_add_mon")
        th, add_grp = declare_group(th, add_mon, "p4c_agrp", "R_add_grp")
        th, ab_grp = declare_abelian_group(th, add_grp, "p4c_ag", "R_add")
        th, mul_sg = declare_semigroup(th, mul_mag, "p4c_sg", "R_mul")
        th, R_ring = declare_ring(th, ab_grp, mul_sg, "p4c_r", "R")
        th, UR = declare_unital_ring(th, R_ring, "p4c_ur", "UR")
        th, thm_od = prove_one_divides_all(th, UR)
        @test thm_od isa Theorem
        @test thm_od.statement == one_divides_all_formula(UR)

        # F4: prove_left_invertible_preserves_kernel
        th2 = TheorySnapshot()
        th2, V_car = algebraic_carrier(th2, "p4c_V", "V")
        th2, zero_op = unary_operation(th2, V_car, V_car, "p4c_zero", "0_V")
        th2, P_op = unary_operation(th2, V_car, V_car, "p4c_P", "P")
        th2, Q_op = unary_operation(th2, V_car, V_car, "p4c_Q", "Q")
        th2, li_ax = declare_axiom(th2, "p4c_li", "Q(P(v))=v",
            left_inverse_pair_formula(V_car.symbol, P_op.op_sym, Q_op.op_sym))
        th2, qz_ax = declare_axiom(th2, "p4c_qz", "Q(0(v))=0(v)",
            map_fixes_zero_formula(V_car.symbol, Q_op.op_sym, zero_op.op_sym))
        th2, thm_ker = prove_left_invertible_preserves_kernel(
            th2, V_car, P_op.op_map, P_op.op_resp_ref, Q_op.op_map, Q_op.op_resp_ref, zero_op,
            li_ax, qz_ax)
        @test thm_ker isa Theorem
        @test thm_ker.statement == left_invertible_kernel_trivial_formula(V_car.symbol, P_op.op_sym, zero_op.op_sym)
    end
end
