using Test
using Algebra
using SetSemantics

@testset "Phase 5A: Tensor Products & Universal Multilinear Maps" begin

    KQ = RationalDomain()
    Z_pid = integer_effective_pid()

    # Helper to make Z/nZ
    zmod(n::Int; name="Z/$(n)Z") = finitely_presented_module(
        ring_matrix(Z_pid, BigInt[n;;]); name=name)
    zfree(r::Int; name="Z^$(r)") = finitely_presented_module(
        ring_matrix(Z_pid, Matrix{BigInt}(undef, r, 0)); name=name)

    # -----------------------------------------------------------------------
    # A. Bilinear Module Maps
    # -----------------------------------------------------------------------
    @testset "A. Bilinear Module Maps" begin
        V = coordinate_vector_space(KQ, 2; name="Q^2")
        W = coordinate_vector_space(KQ, 2; name="Q^2_R")
        P = coordinate_vector_space(KQ, 3; name="Q^3")
        BV = canonical_basis(V)
        BW = canonical_basis(W)
        BP = canonical_basis(P)

        # b((x1, x2), (y1, y2)) = (x1*y1, x1*y2 + x2*y1, x2*y2)
        gv = Matrix{Any}(undef, 2, 2)
        gv[1, 1] = reconstruct_vector(BP, Any[1//1, 0//1, 0//1])
        gv[1, 2] = reconstruct_vector(BP, Any[0//1, 1//1, 0//1])
        gv[2, 1] = reconstruct_vector(BP, Any[0//1, 1//1, 0//1])
        gv[2, 2] = reconstruct_vector(BP, Any[0//1, 0//1, 1//1])

        b = bilinear_map_from_generator_values(V, W, P, gv; name="poly_mul")
        @test verify_bilinear_map(b).verified
        x = reconstruct_vector(BV, Any[2//1, 3//1])
        y = reconstruct_vector(BW, Any[5//1, 7//1])
        # (2*5, 2*7 + 3*5, 3*7) = (10, 29, 21)
        @test vector_eq(P, b(x, y), reconstruct_vector(BP, Any[10//1, 29//1, 21//1])) == :EQUAL
        @test is_balanced_map(b, 4//1, x, y)

        # Phase 4D BilinearPairing adapter
        G = Any[1//1 2//1; 3//1 4//1]
        pair = bilinear_pairing(V, W, G; name="B_pair")
        b_pair = bilinear_map_from_pairing(pair)
        @test b_pair.qualification == :VERIFIED_PAIRING_ADAPTER
        @test b_pair.source_pairing === pair
        @test verify_bilinear_map(b_pair).verified
        @test basis_coordinates(b_pair.codomain_basis, b_pair(x, y)).coordinates[1] == pair(x, y)

        # Unverified callback must be rejected by verify_bilinear_map
        cb = construct_bilinear_map(V, W, P, (u, v) -> vector_zero(P))
        @test cb.qualification == :UNVERIFIED_CALLBACK
        @test !verify_bilinear_map(cb).verified
        @test verify_bilinear_map(cb).status == :MISSING_EVIDENCE

        # Presented PID bilinear map: Z/6Z × Z/4Z -> Z/8Z, b(1, 1) = 4 mod 8
        Z6 = zmod(6)
        Z4 = zmod(4)
        Z8 = zmod(8)
        b_pid = bilinear_map_from_generator_values(Z6, Z4, Z8, reshape([BigInt[4]], 1, 1); name="b_pid")
        @test verify_bilinear_map(b_pid).verified
        @test is_balanced_map(b_pid, BigInt(3), BigInt[1], BigInt[1])

        # Invalid generator value: b(1, 1) = 2 mod 8 fails 6*2 = 12 != 0 mod 8
        @test_throws ArgumentError bilinear_map_from_generator_values(Z6, Z4, Z8, reshape([BigInt[2]], 1, 1))
    end

    # -----------------------------------------------------------------------
    # B. Vector Space Tensor Products
    # -----------------------------------------------------------------------
    @testset "B. Vector Space Tensor Products" begin
        V = coordinate_vector_space(KQ, 2; name="V")
        W = coordinate_vector_space(KQ, 3; name="W")
        T = vector_space_tensor_product(V, W)
        @test vector_space_dimension(T.space).dimension == 6
        @test T.presentation.coord_order == :row_major_left_outer

        BV, BW = canonical_basis(V), canonical_basis(W)
        e1, e2 = BV.vectors[1], BV.vectors[2]
        f1, f2, f3 = BW.vectors[1], BW.vectors[2], BW.vectors[3]

        # Pure tensor and bilinearity
        t1 = pure_tensor(T, e1, f1)
        t2 = pure_tensor(T, e2, f2)
        @test tensor_eq(pure_tensor(T, vector_zero(V), f1), zero_tensor(T))
        @test tensor_eq(pure_tensor(T, e1, vector_zero(W)), zero_tensor(T))
        @test tensor_eq(pure_tensor(T, vector_scale(V, Rational{BigInt}(3), e1), f2), pure_tensor(T, e1, vector_scale(W, Rational{BigInt}(3), f2)))

        # Non-pure (entangled) tensor: e1⊗f1 + e2⊗f2 has rank 2
        t_ent = tensor_add(t1, t2)
        dec_pure = check_pure_tensor_decomposable(t1)
        @test dec_pure.is_pure == true && dec_pure.rank == 1
        dec_ent = check_pure_tensor_decomposable(t_ent)
        @test dec_ent.is_pure == false && dec_ent.rank == 2
        dec_zero = check_pure_tensor_decomposable(zero_tensor(T))
        @test dec_zero.is_pure == true && dec_zero.rank == 0

        # Non-standard basis change: (P ⊗ Q)
        BV2 = extract_basis(V, Any[vector_add(V, e1, e2), e2]; labels=["u1", "u2"]).basis
        BW2 = extract_basis(W, Any[vector_add(W, f1, f2), f2, f3]; labels=["w1", "w2", "w3"]).basis
        bc = tensor_basis_change(T, BV2, BW2)
        @test size(bc.transition_matrix) == (6, 6)
        # Verify x ⊗ y = (P ⊗ Q)(x' ⊗ y')
        x_v = reconstruct_vector(BV2, Any[2//1, -1//1])
        y_w = reconstruct_vector(BW2, Any[3//1, 1//1, 4//1])
        t_xy = pure_tensor(T, x_v, y_w)
        c_old = tensor_coordinates(t_xy)
        c_new = Any[basis_coordinates(BV2, x_v).coordinates[i] * basis_coordinates(BW2, y_w).coordinates[j] for i in 1:2 for j in 1:3]
        d = KQ
        c_check = [sum(bc.transition_matrix[r, c] * c_new[c] for c in 1:6) for r in 1:6]
        @test all(coeff_equal(d, c_old[r], c_check[r]) for r in 1:6)

        # Zero-dimensional space
        Z0 = zero_vector_space(KQ; name="0")
        T0 = vector_space_tensor_product(Z0, W)
        @test vector_space_dimension(T0.space).dimension == 0
    end

    # -----------------------------------------------------------------------
    # C. Finitely Presented PID Module Tensor Products
    # -----------------------------------------------------------------------
    @testset "C. Finitely Presented PID Module Tensor Products" begin
        Z6 = zmod(6)
        Z4 = zmod(4)
        Z2 = zmod(2)
        Z3 = zmod(3)
        Z1 = zfree(1; name="Z")
        Z_2 = zfree(2; name="Z^2")
        Z_3 = zfree(3; name="Z^3")

        # Z/6Z ⊗ Z/4Z ≅ Z/2Z
        T64 = presented_module_tensor_product(Z6, Z4)
        @test verify_presented_tensor_product(T64).verified
        @test T64.decomposition.free_rank == 0
        @test T64.decomposition.torsion_factors == BigInt[2]

        # Z/2Z ⊗ Z/3Z ≅ 0
        T23 = presented_module_tensor_product(Z2, Z3)
        @test verify_presented_tensor_product(T23).verified
        @test T23.decomposition.is_zero

        # Z^2 ⊗ Z^3 ≅ Z^6
        Tf = presented_module_tensor_product(Z_2, Z_3)
        @test verify_presented_tensor_product(Tf).verified
        @test Tf.decomposition.free_rank == 6
        @test isempty(Tf.decomposition.torsion_factors)

        # Z ⊗ Z/6Z ≅ Z/6Z
        T16 = presented_module_tensor_product(Z1, Z6)
        @test verify_presented_tensor_product(T16).verified
        @test T16.decomposition.free_rank == 0
        @test T16.decomposition.torsion_factors == BigInt[6]

        # Representative independence: changing both left and right reps
        t_a = pure_tensor(T64, BigInt[1], BigInt[1])
        t_b = pure_tensor(T64, BigInt[1 + 6 * 3], BigInt[1 + 4 * 5])
        @test tensor_eq(t_a, t_b)

        # Refuse field rank decomposability on PID module
        @test check_pure_tensor_decomposable(t_a).status == :UNSUPPORTED
    end

    # -----------------------------------------------------------------------
    # D. Universal Property
    # -----------------------------------------------------------------------
    @testset "D. Universal Property" begin
        V = coordinate_vector_space(KQ, 2; name="Q^2")
        W = coordinate_vector_space(KQ, 2; name="Q^2_W")
        P = coordinate_vector_space(KQ, 3; name="Q^3")
        T = vector_space_tensor_product(V, W)
        BP = canonical_basis(P)
        gv = Matrix{Any}(undef, 2, 2)
        gv[1, 1] = reconstruct_vector(BP, Any[1//1, 0//1, 0//1])
        gv[1, 2] = reconstruct_vector(BP, Any[0//1, 1//1, 0//1])
        gv[2, 1] = reconstruct_vector(BP, Any[0//1, 1//1, 0//1])
        gv[2, 2] = reconstruct_vector(BP, Any[0//1, 0//1, 1//1])
        b = bilinear_map_from_generator_values(V, W, P, gv; name="b_univ")

        b_bar = extend_bilinear_map(T, b)
        @test verify_tensor_factorization(T, b, b_bar).verified
        b_rec = tensor_linear_map_to_bilinear(T, b_bar)
        b_bar2 = extend_bilinear_map(T, b_rec)
        @test verify_tensor_extension_uniqueness(T, b_bar, b_bar2).verified

        # Presented PID universal property & semantic equality of different lifts
        Z6, Z4, Z8 = zmod(6), zmod(4), zmod(8)
        T64 = presented_module_tensor_product(Z6, Z4)
        b_pid = bilinear_map_from_generator_values(Z6, Z4, Z8, reshape([BigInt[4]], 1, 1))
        L1 = extend_bilinear_map(T64, b_pid)
        @test verify_tensor_factorization(T64, b_pid, L1).verified
        # Different matrix lift [12] ≡ [4] mod 8 represents the SAME module homomorphism!
        L2 = tensor_linear_map_from_lift(T64, Z8, ring_matrix(Z_pid, BigInt[12;;]); name="L2")
        @test compare_tensor_linear_maps(L1, L2)
        @test verify_tensor_extension_uniqueness(T64, L1, L2).verified

        # Finite exhaustive bijection over F2: Hom(F2^2 ⊗ F2^2, F2) ≅ Bil(F2^2, F2^2; F2) (16 maps)
        F2 = FiniteFieldPrimeDomain(2)
        VF = coordinate_vector_space(F2, 2; name="F2^2")
        WF = coordinate_vector_space(F2, 2; name="F2^2_W")
        PF = coordinate_vector_space(F2, 1; name="F2")
        TF = vector_space_tensor_product(VF, WF)
        BPF = canonical_basis(PF)
        ext_mats = Set{Any}()
        for mask in 0:15
            bits = [(mask >> k) & 1 for k in 0:3]
            gvm = Matrix{Any}(undef, 2, 2)
            for i in 1:2, j in 1:2
                gvm[i, j] = reconstruct_vector(BPF, Any[bits[tensor_pair_index(i, j, 2)]])
            end
            bf = bilinear_map_from_generator_values(VF, WF, PF, gvm)
            lf = extend_bilinear_map(TF, bf)
            @test verify_tensor_factorization(TF, bf, lf).verified
            push!(ext_mats, tuple(lf.matrix_lift...))
        end
        @test length(ext_mats) == 16
    end

    # -----------------------------------------------------------------------
    # E. Tensor Linear Maps, Functoriality & Non-Flatness
    # -----------------------------------------------------------------------
    @testset "E. Tensor Linear Maps & Non-Flatness" begin
        # Rectangular maps Q^2 -> Q^3 and Q^3 -> Q^2
        V1 = coordinate_vector_space(KQ, 2; name="V1")
        V2 = coordinate_vector_space(KQ, 3; name="V2")
        W1 = coordinate_vector_space(KQ, 3; name="W1")
        W2 = coordinate_vector_space(KQ, 2; name="W2")
        f = linear_map_from_matrix(V1, V2, canonical_basis(V1), canonical_basis(V2), Any[1//1 0//1; 0//1 1//1; 1//1 1//1]; name="f")
        g = linear_map_from_matrix(W1, W2, canonical_basis(W1), canonical_basis(W2), Any[1//1 2//1 0//1; 0//1 1//1 -1//1]; name="g")
        fg = tensor_linear_map(f, g)
        @test size(fg.matrix_lift) == (6, 6)

        # Isomorphism inverse
        U = coordinate_vector_space(KQ, 2; name="U")
        BU = canonical_basis(U)
        f_iso = linear_map_from_matrix(U, U, BU, BU, Any[1//1 2//1; 0//1 1//1]; name="f_iso")
        f_inv = linear_map_from_matrix(U, U, BU, BU, Any[1//1 -2//1; 0//1 1//1]; name="f_inv")
        TUU = vector_space_tensor_product(U, U)
        iso_res = tensor_isomorphism_inverse(f_iso, f_iso, f_inv, f_inv, TUU, TUU)
        @test iso_res.verified

        # Non-flatness counterexample: f: Z -> Z, f(x) = 2x is injective,
        # but f ⊗ id_{Z/2Z} is the ZERO map!
        Z1 = zfree(1; name="Z")
        Z2 = zmod(2)
        f_mul2 = presented_module_hom(Z1, Z1, ring_matrix(Z_pid, BigInt[2;;]); name="mul2")
        id_Z2 = identity_presented_hom(Z2)
        f_tensor_id = tensor_linear_map(f_mul2, id_Z2)
        @test is_zero_tensor_linear_map(f_tensor_id)
    end

    # -----------------------------------------------------------------------
    # F. Canonical Isomorphisms & Coherence
    # -----------------------------------------------------------------------
    @testset "F. Canonical Isomorphisms & Coherence" begin
        A = coordinate_vector_space(KQ, 2; name="A")
        B = coordinate_vector_space(KQ, 3; name="B")
        C = coordinate_vector_space(KQ, 2; name="C")
        D = coordinate_vector_space(KQ, 2; name="D")

        @test tensor_commutativity_iso(A, B).verified
        @test tensor_associativity_iso(A, B, C).verified
        @test tensor_left_unit_iso(A).verified
        @test tensor_right_unit_iso(A).verified
        @test tensor_left_distributivity_iso(A, B, C).verified
        @test tensor_right_distributivity_iso(A, B, C).verified

        # Coherence diagrams
        @test verify_pentagon_coherence(A, B, C, D).verified
        @test verify_triangle_coherence(A, B).verified
        @test verify_hexagon_coherence(A, B, C).verified

        # Presented PID canonical isomorphisms
        Z6, Z4, Z2 = zmod(6), zmod(4), zmod(2)
        @test tensor_commutativity_iso(Z6, Z4).verified
        @test tensor_associativity_iso(Z6, Z4, Z2).verified
        @test tensor_left_unit_iso(Z6).verified
        @test tensor_right_unit_iso(Z6).verified
        @test tensor_left_distributivity_iso(Z6, Z4, Z2).verified
    end

    # -----------------------------------------------------------------------
    # G. Multilinearity & Iterated Tensor Products
    # -----------------------------------------------------------------------
    @testset "G. Multilinearity & Iterated Tensor Products" begin
        V1 = coordinate_vector_space(KQ, 2; name="V1")
        V2 = coordinate_vector_space(KQ, 3; name="V2")
        V3 = coordinate_vector_space(KQ, 2; name="V3")
        P = coordinate_vector_space(KQ, 2; name="P")
        BP = canonical_basis(P)

        T_L = iterated_tensor_product([V1, V2, V3]; parenthesization=:left_associated)
        T_R = iterated_tensor_product([V1, V2, V3]; parenthesization=:right_associated)
        @test T_L.num_generators == 12
        @test reassociate_iterated_tensor(T_L, T_R).verified

        ml = multilinear_map_from_generator_values([V1, V2, V3], P,
            (i, j, k) -> reconstruct_vector(BP, Any[Rational{BigInt}(i + j), Rational{BigInt}(k)]))
        ml_bar = extend_multilinear_map(T_L, ml)
        e1 = canonical_basis(V1).vectors[1]
        f2 = canonical_basis(V2).vectors[2]
        g2 = canonical_basis(V3).vectors[2]
        @test vector_eq(P, ml_bar(pure_multitensor(T_L, [e1, f2, g2])), ml(e1, f2, g2)) == :EQUAL

        # 4-factor iterated tensor product
        T4 = iterated_tensor_product([V1, V1, V1, V1])
        @test T4.num_generators == 16
    end

    # -----------------------------------------------------------------------
    # H. Form & Spectral Integration
    # -----------------------------------------------------------------------
    @testset "H. Form & Spectral Integration" begin
        V = coordinate_vector_space(KQ, 2; name="V")
        W = coordinate_vector_space(KQ, 2; name="W")
        T = vector_space_tensor_product(V, W)

        I2 = Any[1//1 0//1; 0//1 1//1]
        B_V = bilinear_form(V, I2; name="B_V")
        B_W = bilinear_form(W, I2; name="B_W")
        B_T = tensor_bilinear_form(B_V, B_W; tensor_space=T)
        @test size(B_T.gram) == (4, 4)

        h_V = as_sesquilinear(B_V)
        h_W = as_sesquilinear(B_W)
        BV, BW = canonical_basis(V), canonical_basis(W)
        H1 = linear_map_from_matrix(V, V, BV, BV, Any[1//1 0//1; 0//1 -1//1]; name="H1")
        H2 = linear_map_from_matrix(W, W, BW, BW, Any[0//1 2//1; 2//1 0//1]; name="H2")

        adj_chk = verify_tensor_adjoint(H1, H2, h_V, h_W; tensor_space=T)
        @test adj_chk.verified

        H = composite_sum_operator(H1, H2; tensor_space=T, name="H")
        h_T = tensor_sesquilinear_form(h_V, h_W; tensor_space=T)
        ips = qualify_inner_product_space(h_T)
        @test ips.status == :VERIFIED_INNER_PRODUCT
        spec = compute_form_operator_spectrum(H, h_T)
        @test spec.operator_properties.is_self_adjoint
        @test spec.used_positive_definite_gram
        evals = sort([Int(e[1]) for e in spec.spectrum.exact_rational_eigenvalues])
        @test evals == [-3, -1, 1, 3]
    end

    # -----------------------------------------------------------------------
    # I. Formal Mathematics (KernelChecked)
    # -----------------------------------------------------------------------
    @testset "I. Formal Mathematics (KernelChecked)" begin
        th = TheorySnapshot()
        th, T_car   = algebraic_carrier(th, "RMN_t5a", "R×M×N")
        th, P_car   = algebraic_carrier(th, "P_t5a", "P")
        th, Q_car   = algebraic_carrier(th, "Q_t5a", "Q")
        th, b_left  = unary_operation(th, T_car, P_car, "bl_t5a", "b(r·x,y)")
        th, b_right = unary_operation(th, T_car, P_car, "br_t5a", "b(x,r·y)")
        th, r_b     = unary_operation(th, T_car, P_car, "rb_t5a", "r·b(x,y)")
        th, L_op    = unary_operation(th, P_car, Q_car, "L_t5a", "L")

        f_left = forall_in(T_car.symbol) do t, ct
            element_equality_formula(P_car.symbol,
                apply_term(b_left.op_sym, t; context=ct),
                apply_term(r_b.op_sym, t; context=ct); formation_context=ct)
        end
        f_right = forall_in(T_car.symbol) do t, ct
            element_equality_formula(P_car.symbol,
                apply_term(b_right.op_sym, t; context=ct),
                apply_term(r_b.op_sym, t; context=ct); formation_context=ct)
        end
        th, ev_left  = declare_axiom(th, "phase5a.test.b_left_lin", "b left R-linear", f_left)
        th, ev_right = declare_axiom(th, "phase5a.test.b_right_lin", "b right R-linear", f_right)

        # F3: KernelChecked bilinear balance
        th, thm_bal = prove_bilinear_balance(th, T_car, P_car, b_left, b_right, r_b,
            ev_left, ev_right)
        @test thm_bal isa Theorem

        # F5: KernelChecked post-composition preserves balance
        th, thm_post = prove_postcompose_preserves_balance(th, T_car, P_car, Q_car,
            b_left, b_right, L_op, thm_bal)
        @test thm_post isa Theorem

        # F8: KernelChecked swap involution on pure tensors
        th, MN_car  = algebraic_carrier(th, "MN_t5a", "M×N")
        th, TMN_car = algebraic_carrier(th, "TMN_t5a", "M⊗N")
        th, TNM_car = algebraic_carrier(th, "TNM_t5a", "N⊗M")
        th, tau_MN  = unary_operation(th, MN_car, TMN_car, "tau_MN_t5a", "τ_MN")
        th, tau_sw  = unary_operation(th, MN_car, TNM_car, "tau_sw_t5a", "τ_swap")
        th, c_MN    = unary_operation(th, TMN_car, TNM_car, "c_MN_t5a", "c_MN")
        th, c_NM    = unary_operation(th, TNM_car, TMN_car, "c_NM_t5a", "c_NM")

        f_cMN = forall_in(MN_car.symbol) do p, cp
            element_equality_formula(TNM_car.symbol,
                apply_term(c_MN.op_sym, apply_term(tau_MN.op_sym, p; context=cp); context=cp),
                apply_term(tau_sw.op_sym, p; context=cp); formation_context=cp)
        end
        f_cNM = forall_in(MN_car.symbol) do p, cp
            element_equality_formula(TMN_car.symbol,
                apply_term(c_NM.op_sym, apply_term(tau_sw.op_sym, p; context=cp); context=cp),
                apply_term(tau_MN.op_sym, p; context=cp); formation_context=cp)
        end
        th, ev_cMN = declare_axiom(th, "phase5a.test.cMN_def", "c_MN def", f_cMN)
        th, ev_cNM = declare_axiom(th, "phase5a.test.cNM_def", "c_NM def", f_cNM)

        th, thm_swap = prove_tensor_swap_involution(th, MN_car, TMN_car, TNM_car,
            tau_MN, tau_sw, c_MN, c_NM, ev_cMN, ev_cNM)
        @test thm_swap isa Theorem
    end

    # -----------------------------------------------------------------------
    # J. Adversarial & Resource Budget Tests
    # -----------------------------------------------------------------------
    @testset "J. Adversarial & Resource Budget Tests" begin
        V1 = coordinate_vector_space(KQ, 2; name="V1_adv")
        V2 = coordinate_vector_space(KQ, 2; name="V2_adv")
        T1 = vector_space_tensor_product(V1, V2)
        T2 = vector_space_tensor_product(V2, V1)

        # Cross-tensor element contamination must fail
        t1 = zero_tensor(T1)
        t2 = zero_tensor(T2)
        @test_throws ArgumentError tensor_add(t1, t2)
        @test_throws ArgumentError tensor_eq(t1, t2)

        # Unverified callback rejected by extend_bilinear_map
        cb = construct_bilinear_map(V1, V2, V1, (x, y) -> vector_zero(V1))
        @test_throws ArgumentError extend_bilinear_map(T1, cb)

        # Budget enforcement BEFORE allocation
        tiny = default_tensor_budget(max_generators=3, max_factors=2)
        @test_throws TensorBudgetExceededError vector_space_tensor_product(V1, V2; budget=tiny)
        @test_throws TensorBudgetExceededError iterated_tensor_product([V1, V2, V1]; budget=tiny)
    end

end
