using Test
using SetSemantics
using Algebra

qvec(xs...) = Any[Rational{BigInt}(x) for x in xs]

@testset "Algebra Phase 4B: Vector Spaces, Bases, Dimension, Subspaces, Quotients & Linear Maps" begin
    Q = RationalDomain()
    F3 = FiniteFieldPrimeDomain(3)

    # -----------------------------------------------------------------------
    # 1. Vector Space Contracts, Zero Space & Negative Representation Tests
    # -----------------------------------------------------------------------
    @testset "1. Vector Space Contracts & Zero Space" begin
        # Non-field rings strictly rejected
        Z_ring = effective_scalar_ring(IntegerDomain())
        Z_mod = free_left_module(Z_ring, 2)
        @test_throws ArgumentError effective_vector_space(Z_mod)

        Z4_ring = zmod_scalar_ring(4)
        Z4_mod = free_left_module(Z4_ring, 1)
        @test_throws ArgumentError effective_vector_space(Z4_mod)

        M2F2 = matrix_ring_2x2_f2()
        M2_mod = free_left_module(M2F2, 1)
        @test_throws ArgumentError effective_vector_space(M2_mod)

        # Zero vector space V = {0}
        V0 = zero_vector_space(Q)
        @test vector_space_dimension(V0).dimension == 0
        @test vector_space_dimension(V0).status == :KNOWN_FINITE
        B0 = canonical_basis(V0)
        @test length(B0) == 0
        @test B0.verified
        @test vector_iszero(V0, linear_combination(V0, Rational{BigInt}[], Any[]))
        @test basis_coordinates(B0, vector_zero(V0)).status == :UNIQUE_COORDINATES

        # Unfaithful & missing representations rejected for relation solving
        V2 = coordinate_vector_space(Q, 2; name="Q2_unfaithful_test")
        V2_unfaithful = effective_vector_space(
            V2.underlying_module;
            representation = unfaithful_linear_representation(v -> Rational{BigInt}[v[1]]),
            name = "Q2_unfaithful"
        )
        e2 = qvec(0, 1)
        rel_unf = solve_linear_relations(V2_unfaithful, Any[e2])
        @test rel_unf.status == :UNFAITHFUL_REPRESENTATION
        @test !rel_unf.verified

        V2_missing = effective_vector_space(
            V2.underlying_module;
            representation = missing_linear_representation(),
            name = "Q2_missing"
        )
        rel_miss = solve_linear_relations(V2_missing, Any[e2])
        @test rel_miss.status == :MISSING_REPRESENTATION
        @test !rel_miss.verified

        # Cross-space & cross-field rejection
        V3 = coordinate_vector_space(Q, 3)
        V3_F3 = coordinate_vector_space(F3, 3)
        @test_throws ArgumentError effective_linear_map(V3, V3_F3, v -> v; qualification=:algebraic_derivation)
        @test_throws ArgumentError vector_add(V3, qvec(1, 0), qvec(1, 0, 0))
    end

    # -----------------------------------------------------------------------
    # 2. Linear Combinations, Generating Map & Relations(S) on Q^3
    # -----------------------------------------------------------------------
    @testset "2. Linear Combinations, Relations & Basis Extraction/Extension" begin
        V3 = coordinate_vector_space(Q, 3; name="Q3")
        v1 = qvec(1, 0, 1)
        v2 = qvec(0, 1, 1)
        v3 = qvec(1, 1, 2)

        # Generating map Φ_S : Q^3 -> Q^3
        Phi = generating_map(V3, Any[v1, v2, v3])
        @test vector_eq(V3, evaluate_hom(Phi, qvec(1, 1, -1)), vector_zero(V3)) == :EQUAL

        # Relations(v1, v2, v3)
        rel = solve_linear_relations(V3, Any[v1, v2, v3])
        @test rel.status == :DEPENDENT
        @test rel.is_independent === false
        @test rel.rank == 2
        @test rel.nullity == 1
        @test rel.verified
        @test vector_iszero(V3, linear_combination(V3, rel.relation_basis[1], Any[v1, v2, v3]))

        # Empty family is linearly independent; zero vector is dependent
        @test solve_linear_relations(V3, Any[]).status == :INDEPENDENT
        @test solve_linear_relations(V3, Any[vector_zero(V3)]).status == :DEPENDENT
        @test solve_linear_relations(V3, Any[v1, v1]).status == :DEPENDENT

        # Basis extraction
        ex = extract_basis(V3, Any[v1, v2, v3])
        @test ex.verified
        @test length(ex.basis) == 2
        @test ex.selected_indices == [1, 2]

        # Basis extension preserving u = (1, 1, 0)
        u = qvec(1, 1, 0)
        B_std = canonical_basis(V3)
        ext = extend_basis(V3, Any[u], B_std.vectors)
        @test ext.verified
        @test length(ext.basis) == 3
        @test vector_eq(V3, ext.basis.vectors[1], u) == :EQUAL
        @test verify_vector_space_basis(ext.basis).verified

        # Reject dependent independent_vecs in extend_basis
        @test_throws ArgumentError extend_basis(V3, Any[v1, v2, v3], B_std.vectors)

        # Steinitz exchange & dimension invariance
        stx = steinitz_exchange_step(V3, B_std, u)
        @test stx.verified
        @test length(stx.new_basis) == 3
        dinv = verify_dimension_invariance(B_std, stx.new_basis)
        @test dinv.verified && dinv.equal_dimension && dinv.dim1 == 3

        # GEN4D EffectiveLinearSpace bridge
        els = to_effective_linear_space(V3)
        @test els.dimension == 3
        @test els.verified
    end

    # -----------------------------------------------------------------------
    # 3. Subspaces, Sum, Intersection, Grassmann, Complements & Quotients
    # -----------------------------------------------------------------------
    @testset "3. Subspaces, Grassmann Formula & Quotient Spaces" begin
        V4 = coordinate_vector_space(Q, 4; name="Q4")
        e1 = qvec(1, 0, 0, 0)
        e2 = qvec(0, 1, 0, 0)
        e3 = qvec(0, 0, 1, 0)
        e4 = qvec(0, 0, 0, 1)

        # Same dimension does NOT imply equal subspaces
        S1 = span_subspace(V4, Any[e1]; name="span(e1)")
        S2 = span_subspace(V4, Any[e2]; name="span(e2)")
        @test subspace_dimension(S1) == subspace_dimension(S2) == 1
        @test !subspaces_equal(S1, S2).equal

        # Core Grassmann experiment in Q^4
        U = span_subspace(V4, Any[vector_add(V4, e1, e3), vector_add(V4, e2, e3)]; name="U")
        W = span_subspace(V4, Any[qvec(1, 1, 2, 0), e4]; name="W")
        gr = verify_grassmann_formula(U, W)
        @test gr.verified
        @test gr.dim_U == 2
        @test gr.dim_W == 2
        @test gr.dim_intersection == 1
        @test gr.dim_sum == 3
        @test subspace_contains(gr.intersection_space, qvec(1, 1, 2, 0)).in_subspace === true

        # Complement & direct sum
        comp = complement_subspace(V4, U)
        @test comp.verified
        @test comp.depends_on_choice === true
        @test comp.is_orthogonal_complement === false
        @test subspace_dimension(comp.complement) == 2

        # Quotient space V4 / U
        Qu = quotient_vector_space(V4, U)
        @test Qu.verified
        @test quotient_dimension(Qu) == 2
        q_a = quotient_coset(Qu, e1)
        q_b = quotient_coset(Qu, vector_neg(V4, e3))
        @test quotient_eq(Qu, q_a, q_b) == :EQUAL   # e1 - (-e3) = e1 + e3 ∈ U
        @test quotient_eq(Qu, q_a, quotient_coset(Qu, e4)) == :NOT_EQUAL
    end

    # -----------------------------------------------------------------------
    # 4. Non-Square Linear Map, Rank-Nullity, 1st Isomorphism & Linear Equations
    # -----------------------------------------------------------------------
    @testset "4. Non-Square Linear Map T: Q^4 -> Q^3, Rank-Nullity & Equations" begin
        V4 = coordinate_vector_space(Q, 4; name="Q4")
        V3 = coordinate_vector_space(Q, 3; name="Q3")
        A = Rational{BigInt}[
            1 2 0 1;
            0 1 1 1;
            1 3 1 2
        ]
        T = linear_map_from_matrix(V4, V3, canonical_basis(V4), canonical_basis(V3), A; name="T_4x3")

        rn = verify_rank_nullity_and_first_isomorphism(T)
        @test rn.verified
        @test rn.rank == 2
        @test rn.nullity == 2
        @test rn.dim_quotient == 2
        @test rn.isomorphism_verified
        @test rn.rank_nullity_holds

        # Consistent equation T(v) = (1, 1, 2)
        sol_ok = solve_linear_map_equation(T, qvec(1, 1, 2))
        @test sol_ok.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test sol_ok.verified
        @test vector_eq(V3, T(sol_ok.particular), qvec(1, 1, 2)) == :EQUAL
        @test subspace_dimension(sol_ok.kernel) == 2

        # Inconsistent equation T(v) = (1, 1, 3)
        sol_no = solve_linear_map_equation(T, qvec(1, 1, 3))
        @test sol_no.status == :NO_SOLUTION
        @test sol_no.verified
        @test sol_no.inconsistency_cert !== nothing

        # Quotient induction refuses U ⊄ ker(T)
        U_bad = span_subspace(V4, Any[qvec(1, 0, 0, 0)])
        Q_bad = quotient_vector_space(V4, U_bad)
        @test_throws ArgumentError induce_quotient_linear_map(Q_bad, T)

        # Unverified nonlinear callback refused
        V1 = coordinate_vector_space(Q, 1; name="Q1")
        T_nl = effective_linear_map(V1, V1, v -> Any[v[1]^2]; name="sq", qualification=:unverified_callback)
        @test_throws ArgumentError linear_map_matrix(T_nl)
    end

    # -----------------------------------------------------------------------
    # 5. Non-Square Basis Change, Operator Similarity, Invariant Subspaces & Projections
    # -----------------------------------------------------------------------
    @testset "5. Basis Changes, Similarity, Invariant Subspaces & Projections" begin
        # Non-square basis change: Q^(-1) A P = [2 1; 1 1; 3 0]
        V2 = coordinate_vector_space(Q, 2; name="Q2")
        V3 = coordinate_vector_space(Q, 3; name="Q3")
        A = Rational{BigInt}[1 2; 0 1; 3 0]
        B_old = canonical_basis(V2)
        C_old = canonical_basis(V3)
        T = linear_map_from_matrix(V2, V3, B_old, C_old, A; name="T_3x2")

        B_new = extract_basis(V2, Any[qvec(1, 1), qvec(0, 1)]; scope=:full_space).basis
        C_new = extract_basis(V3, Any[qvec(1, 0, 0), qvec(1, 1, 0), qvec(0, 0, 1)]; scope=:full_space).basis
        bc = transform_linear_map_matrix(T, B_old, B_new, C_old, C_new)
        @test bc.verified
        @test bc.A_new == Rational{BigInt}[2 1; 1 1; 3 0]

        # Operator similarity: P^(-1) [2 1; 0 3] P = [3 1; 0 2]
        A_op = Rational{BigInt}[2 1; 0 3]
        T_op = linear_map_from_matrix(V2, V2, B_old, B_old, A_op; name="T_sim")
        sim = operator_similarity_transform(T_op, B_old, B_new)
        @test sim.verified
        @test sim.A_new == Rational{BigInt}[3 1; 0 2]

        # Defective Jordan block J = [1 1; 0 1]: U = span(e1) is invariant, block upper-triangular, NOT block diagonal
        J_mat = Rational{BigInt}[1 1; 0 1]
        J_op = linear_map_from_matrix(V2, V2, B_old, B_old, J_mat; name="Jordan2")
        U_e1 = span_subspace(V2, Any[qvec(1, 0)]; name="span(e1)")
        inv_res = check_operator_invariant_subspace(J_op, U_e1)
        @test inv_res.is_invariant
        @test inv_res.is_block_upper_triangular
        @test !inv_res.is_block_diagonal
        @test inv_res.verified

        # Non-invariant subspace rejected
        U_e2 = span_subspace(V2, Any[qvec(0, 1)]; name="span(e2)")
        @test !check_operator_invariant_subspace(J_op, U_e2).is_invariant

        # Projection operator & idempotent decomposition
        proj = projection_operator(V2, U_e1, U_e2; name="P_e1")
        @test proj.verified
        @test proj.is_idempotent
        @test !proj.is_orthogonal_projection
        dec = decompose_idempotent_operator(proj.operator)
        @test dec.verified
    end

    # -----------------------------------------------------------------------
    # 6. Non-Standard Spaces: Polynomials, Matrices, Extensions, NC Algebras
    # -----------------------------------------------------------------------
    @testset "6. Non-Standard Vector Spaces & Spectral Bridge" begin
        # Infinite-dimensional Q[x]: local finite-support basis extraction preserves polynomial objects
        V_poly_inf = polynomial_vector_space(Q)
        @test vector_space_dimension(V_poly_inf).status == :INFINITE_DIMENSIONAL
        PR = V_poly_inf.metadata[:poly_ring]
        x = generator(PR)
        p1 = poly_one(PR) + x
        p2 = x + x^2
        p3 = poly_one(PR) + poly_const(PR, Rational{BigInt}(2)) * x + x^2
        ex_p = extract_basis(V_poly_inf, Any[p1, p2, p3])
        @test ex_p.verified
        @test length(ex_p.basis) == 2
        @test ex_p.basis.vectors[1] isa UnivariatePolynomial

        # P_2(Q) with formal derivative D(p) = p'
        P2 = polynomial_vector_space(Q; maximum_degree=2)
        D_op = effective_linear_map(P2, P2, p -> poly_derivative(p); name="D", qualification=:algebraic_derivation)
        D_mat = linear_map_matrix(D_op).matrix
        @test D_mat == Rational{BigInt}[0 1 0; 0 0 2; 0 0 0]
        @test subspace_dimension(kernel_space(D_op)) == 1
        @test subspace_dimension(image_space(D_op)) == 2
        D3 = compose_linear_maps(D_op, compose_linear_maps(D_op, D_op))
        @test linear_maps_equal(D3, zero_linear_map(P2, P2))

        # Matrix space M_2(Q) with trace map tr : M_2(Q) -> Q
        M2 = matrix_vector_space(Q, 2, 2)
        V1 = coordinate_vector_space(Q, 1)
        tr_map = effective_linear_map(M2, V1, A -> Any[A[1, 1] + A[2, 2]]; name="tr", qualification=:algebraic_derivation)
        @test subspace_dimension(kernel_space(tr_map)) == 3
        @test subspace_dimension(image_space(tr_map)) == 1

        # Field extension L = Q(sqrt(2)) as Q-vector space (dim 2) vs L-vector space (dim 1)
        PR_q = univariate_polynomial_ring(Q, :α)
        α_poly = generator(PR_q)
        L = algebraic_extension(Q, α_poly^2 - poly_const(PR_q, Rational{BigInt}(2)); name="Q(sqrt2)", generator_name=:α)
        V_L_over_Q = extension_vector_space(L)
        @test vector_space_dimension(V_L_over_Q).dimension == 2
        DL = effective_coefficient_domain(L)
        V_L_over_L = coordinate_vector_space(DL, 1; name="L_over_L")
        @test vector_space_dimension(V_L_over_L).dimension == 1

        α = extension_generator(L)
        one_L = ext_one(L)
        B_C = extract_basis(V_L_over_Q, Any[one_L + α, one_L - α]; scope=:full_space).basis
        cr_3a = basis_coordinates(B_C, ext_const(L, Rational{BigInt}(3)) + α)
        @test cr_3a.status == :UNIQUE_COORDINATES && cr_3a.verified
        @test cr_3a.coordinates == Rational{BigInt}[2, 1]

        a_elt = one_L + α
        T_a = effective_linear_map(V_L_over_Q, V_L_over_Q, v -> a_elt * v; name="T_(1+α)", qualification=:algebraic_derivation)
        @test linear_map_matrix(T_a).matrix == Rational{BigInt}[1 2; 1 1]
        @test linear_map_matrix(T_a).matrix == multiplication_matrix(a_elt).matrix

        # Noncommutative Clifford algebra: A^2=I, B^2=I, AB+BA=0
        gA = nc_generator("A"; algebra_id="cliff2")
        gB = nc_generator("B"; algebra_id="cliff2")
        I_cl = gnc_one(Q)
        A_cl = gnc_gen(Q, gA)
        B_cl = gnc_gen(Q, gB)
        AB_cl = A_cl * B_cl
        ord_cl = DegLexOrder([gA, gB])
        pres = presented_nc_algebra("p4b.cliff2", "Clifford2", Q, [gA, gB], [
            nc_relation_eq("r1", "A^2=1", A_cl^2, I_cl),
            nc_relation_eq("r2", "B^2=1", B_cl^2, I_cl),
            nc_relation_eq("r3", "BA=-AB", B_cl * A_cl, -AB_cl),
        ])
        sys_cl = build_rewrite_system(pres, ord_cl)
        cert_cl = check_confluence(sys_cl)
        V_cl = nc_algebra_vector_space(sys_cl; cert=cert_cl)
        cl_sub = span_subspace(V_cl, Any[I_cl, A_cl, B_cl, AB_cl]; name="Cl2")
        @test subspace_dimension(cl_sub) == 4
        # Redundancy detection: A+B and 2A+2B
        rel_cl = solve_linear_relations(V_cl, Any[A_cl + B_cl, Rational{BigInt}(2) * A_cl + Rational{BigInt}(2) * B_cl])
        @test rel_cl.status == :DEPENDENT && rel_cl.rank == 1

        # Spectral bridge + eigenvector reconstruction in original space
        V2 = coordinate_vector_space(Q, 2; name="Q2_spec")
        T_diag = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), Rational{BigInt}[2 1; 0 3]; name="T_spec")
        sp = operator_spectrum(T_diag)
        @test sp.eigenvectors_verified
        @test haskey(sp.reconstructed_eigenvectors, Rational{BigInt}(2))
        @test haskey(sp.reconstructed_eigenvectors, Rational{BigInt}(3))
    end

    # -----------------------------------------------------------------------
    # 7. Symbolic Generic Rank & Approximate Numerical Rank
    # -----------------------------------------------------------------------
    @testset "7. Symbolic Generic Rank & Approximate Numerical Rank" begin
        PR_t = univariate_polynomial_ring(Q, :t)
        RFF = fraction_field(PR_t)
        RF = RationalFunctionDomain(RFF)
        t = rational_function(RFF, generator(PR_t), poly_one(PR_t))
        A_sym = [coeff_one(RF) coeff_zero(RF); coeff_zero(RF) t]
        sgr = symbolic_generic_rank(A_sym, RF)
        @test sgr.status == :GENERIC_RANK_OVER_FUNCTION_FIELD
        @test sgr.generic_rank == 2
        @test sgr.valid_for_all_specializations === false

        A_num = [1.0 1.0; 0.0 1e-15]
        anr = approximate_numerical_rank(A_num; rtol=1e-12)
        @test anr.status == :APPROXIMATE_NUMERICAL
        @test anr.is_exact_mathematical_proof === false
        @test anr.numerical_rank == 1
    end

    # -----------------------------------------------------------------------
    # 8. Formal KernelChecked Theorems (Phase 4B)
    # -----------------------------------------------------------------------
    @testset "8. Formal KernelChecked Vector Space Theorems" begin
        t = TheorySnapshot()
        t, V = algebraic_carrier(t, "p4b.V", "V")
        t, z_op = unary_operation(t, V, V, "p4b.z_V", "z_V")
        t, P_op = unary_operation(t, V, V, "p4b.P", "P_op")
        idemp_f = idempotent_map_formula(V.symbol, P_op.op_sym)
        t, idemp_ax = declare_axiom(t, "p4b.P_idemp", "P^2 = P", idemp_f)

        t, thm_ikz = prove_idempotent_image_kernel_zero(t, V, P_op.op_map, P_op.op_resp_ref, z_op, idemp_ax)
        @test verification_class(thm_ikz) == KernelChecked
        @test thm_ikz.statement == idempotent_image_kernel_zero_formula(V.symbol, P_op.op_sym, z_op.op_sym)

        # V2: Subspace intersection closed under addition
        t2 = TheorySnapshot()
        t2, V2c = algebraic_carrier(t2, "p4b.V2", "V2")
        t2, add_op = binary_operation(t2, V2c, "p4b.add", "add_V")

        t2, U_car = algebraic_carrier(t2, "p4b.U", "U")
        t2, W_car = algebraic_carrier(t2, "p4b.W", "W")
        t2, u_cl = declare_axiom(t2, "p4b.u_cl", "U add closed", binary_op_predicate_closed_formula(add_op, U_car.symbol))
        t2, w_cl = declare_axiom(t2, "p4b.w_cl", "W add closed", binary_op_predicate_closed_formula(add_op, W_car.symbol))

        t2, thm_inter = prove_subspace_intersection_add_closed(
            t2, add_op, U_car.symbol, W_car.symbol, u_cl, w_cl
        )
        @test verification_class(thm_inter) == KernelChecked
    end
end
