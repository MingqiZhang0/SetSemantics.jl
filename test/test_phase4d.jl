using Test
using Algebra
using SetSemantics

@testset "Phase 4D — Dual Spaces, Bilinear/Sesquilinear/Quadratic Forms, Orthogonality, Adjoints & Formal Proofs" begin
    # Shared helper: coordinate vector space over a CoefficientDomain
    function make_coord_vs(d::CoefficientDomain, n::Int, name::String)
        return n == 0 ? zero_vector_space(d; name=name) : coordinate_vector_space(d, n; name=name)
    end

    Q = RationalDomain()
    F5 = FiniteFieldPrimeDomain(5)
    F2 = FiniteFieldPrimeDomain(2)

    # =========================================================================
    # Group A: Dual Spaces, Dual Bases, Dual Maps, Double Dual & Naturality
    # =========================================================================
    @testset "A. Dual Spaces, Dual Maps & Double Dual" begin
        # 0-dimensional space
        V0 = make_coord_vs(Q, 0, "Q^0")
        V0s = construct_dual_space(V0)
        @test V0s.verified
        @test length(dual_basis(V0s)) == 0
        @test V0s.space.space_id != V0.space_id
        J0 = construct_double_dual_natural_map(V0; Vstar=V0s)
        @test J0.is_isomorphism && J0.verified

        # 3-dimensional space with non-standard basis
        V3 = make_coord_vs(Q, 3, "Q^3")
        b1 = Rational{BigInt}[1, 1, 0]
        b2 = Rational{BigInt}[0, 1, 1]
        b3 = Rational{BigInt}[1, 0, 1]
        B_nonstd = extract_basis(V3, Any[b1, b2, b3]; scope=:full_space).basis
        V3s = construct_dual_space(V3; basis=B_nonstd)
        @test V3s.verified
        @test V3s.space.space_id != V3.space_id
        @test verify_dual_basis(V3s).passed

        # Functional evaluation, coordinates, reconstruction, linearity
        φ = construct_linear_functional(V3s, Rational{BigInt}[2, -1, 3]; name="φ")
        @test verify_linear_functional(V3s, φ).passed
        @test functional_coordinates(V3s, φ) == Any[2//1, -1//1, 3//1]
        @test evaluate_functional(φ, b1) == 2//1
        @test evaluate_functional(φ, b2) == -1//1
        @test evaluate_functional(φ, b3) == 3//1
        φ_rec = reconstruct_functional(V3s, functional_coordinates(V3s, φ))
        @test V3s.space.underlying_module.eq_decider(φ, φ_rec) == :EQUAL

        # Dual map (rectangular 2×3) and composition reversal (S ∘ T)* = T* ∘ S*
        V2 = make_coord_vs(Q, 2, "Q^2")
        V2s = construct_dual_space(V2)
        A_T = Rational{BigInt}[1 2 -1; 0 3 1]
        T = linear_map_from_matrix(V3, V2, B_nonstd, canonical_basis(V2), A_T; name="T")
        T_star = construct_dual_map(T, V3s, V2s)
        @test T_star.verified
        @test size(T_star.matrix) == (3, 2)
        @test verify_dual_map(T_star).passed

        V1 = make_coord_vs(Q, 1, "Q^1")
        V1s = construct_dual_space(V1)
        S = linear_map_from_matrix(V2, V1, canonical_basis(V2), canonical_basis(V1), Rational{BigInt}[4 -2]; name="S")
        rev = verify_dual_composition_reversal(S, T, V3s, V2s, V1s)
        @test rev.passed

        # Double dual & naturality T** ∘ J_V = J_W ∘ T
        J3 = construct_double_dual_natural_map(V3; Vstar=V3s)
        J2 = construct_double_dual_natural_map(V2; Vstar=V2s)
        @test J3.is_isomorphism && J2.is_isomorphism
        nat = verify_double_dual_naturality(T, J3, J2)
        @test nat.passed

        # Identity mismatch rejection
        V3_other = make_coord_vs(Q, 3, "Q^3_other")
        @test_throws ArgumentError construct_dual_space(V3_other; basis=B_nonstd)
    end

    # =========================================================================
    # Group B: Annihilators & PID Module Duality
    # =========================================================================
    @testset "B. Annihilators & PID Module Duality" begin
        V3 = make_coord_vs(Q, 3, "Q^3")
        V3s = construct_dual_space(V3)
        J3 = construct_double_dual_natural_map(V3; Vstar=V3s)

        # Zero subspace -> full dual
        U0 = span_subspace(V3, Any[]; name="0")
        ann0 = construct_annihilator(U0, V3s)
        @test ann0.verified && ann0.dim_annihilator == 3

        # Full space -> zero annihilator
        Ufull = span_subspace(V3, V3s.primal_basis.vectors; name="V3")
        ann_full = construct_annihilator(Ufull, V3s)
        @test ann_full.verified && ann_full.dim_annihilator == 0

        # 2D subspace -> 1D annihilator + double annihilator J_V(U) = (U^0)^0
        U2 = span_subspace(V3, Any[Rational{BigInt}[1, 2, 0], Rational{BigInt}[0, 1, -1]]; name="U2")
        ann2 = construct_annihilator(U2, V3s)
        @test ann2.verified && ann2.dim_annihilator == 1
        dann = verify_double_annihilator(U2, J3)
        @test dann.passed

        # PID Module Duality over Z: M = Z ⊕ Z/6Z, pure torsion Z/6Z, free Z^2
        Z = integer_effective_pid()
        # M = Z^2 / im([0; 6]) ≅ Z ⊕ Z/6Z
        A_mixed = ring_matrix(Z, BigInt[0; 6;;])
        M_mixed = finitely_presented_module(A_mixed; name="Z⊕Z/6Z")
        bid_mixed = pid_biduality_analysis(M_mixed)
        @test bid_mixed.dual.verified
        @test bid_mixed.dual.dual_rank == 1
        @test bid_mixed.double_dual.dual_rank == 1
        @test bid_mixed.torsion_in_kernel
        @test !bid_mixed.is_reflexive

        # Pure torsion M = Z/6Z => M* = 0, not reflexive
        A_tor = ring_matrix(Z, BigInt[6;;])
        M_tor = finitely_presented_module(A_tor; name="Z/6Z")
        bid_tor = pid_biduality_analysis(M_tor)
        @test bid_tor.dual.verified && bid_tor.dual.dual_rank == 0
        @test !bid_tor.is_reflexive

        # Free module M = Z^2 => M* ≅ Z^2, reflexive
        A_free = ring_matrix(Z, Matrix{BigInt}(undef, 2, 0))
        M_free = finitely_presented_module(A_free; name="Z^2")
        bid_free = pid_biduality_analysis(M_free)
        @test bid_free.dual.verified && bid_free.dual.dual_rank == 2
        @test bid_free.is_reflexive
    end

    # =========================================================================
    # Group C: Bilinear Forms, Radicals, Congruence & Induced Dual Maps
    # =========================================================================
    @testset "C. Bilinear Forms & Pairings" begin
        V2 = make_coord_vs(Q, 2, "Q^2")
        V3 = make_coord_vs(Q, 3, "Q^3")
        # Rectangular pairing V2 × V3 -> Q (left-nondegenerate, NOT right-nondegenerate)
        G_rect = Rational{BigInt}[1 0 1; 0 1 1]
        P_rect = bilinear_pairing(V2, V3, G_rect; name="B_rect")
        rads = compute_radicals(P_rect)
        @test rads.verified
        @test rads.rank == 2
        @test rads.is_left_nondegenerate
        @test !rads.is_right_nondegenerate
        @test !rads.is_nondegenerate
        @test rads.right_radical_dim == 1

        # Congruence basis change G' = P^T G P (NOT P^{-1} G P)
        B_sym = bilinear_form(V2, Rational{BigInt}[2 1; 1 2]; name="B_sym")
        B_new_basis = extract_basis(V2, Any[Rational{BigInt}[1, 1], Rational{BigInt}[0, 1]]; scope=:full_space).basis
        chg = change_basis_bilinear(B_sym, B_new_basis)
        @test chg.verified && chg.transformation_kind == :congruence
        # P = [1 0; 1 1], P^T G P = [6 3; 3 2]
        @test chg.transformed.gram[1, 1] == 6//1
        @test chg.transformed.gram[1, 2] == 3//1
        @test chg.transformed.gram[2, 2] == 2//1

        # Form-to-dual induced maps
        V2s = construct_dual_space(V2)
        L_res = left_induced_dual_map(B_sym, V2s)
        R_res = right_induced_dual_map(B_sym, V2s)
        @test L_res.verified && L_res.is_isomorphism
        @test R_res.verified && R_res.is_isomorphism

        # Alternating form over F2: symmetric AND alternating AND nondegenerate
        V2_F2 = make_coord_vs(F2, 2, "F2^2")
        B_alt_F2 = bilinear_form(V2_F2, [0 1; 1 0]; name="ω_F2")
        props_F2 = inspect_bilinear_properties(B_alt_F2)
        @test props_F2.is_symmetric && props_F2.is_alternating && props_F2.is_nondegenerate
        # Identity matrix over F2 is symmetric & skew-symmetric, but NOT alternating!
        B_id_F2 = bilinear_form(V2_F2, [1 0; 0 1]; name="I_F2")
        props_id_F2 = inspect_bilinear_properties(B_id_F2)
        @test props_id_F2.is_symmetric && !props_id_F2.is_alternating
    end

    # =========================================================================
    # Group D: Coefficient Involutions & Sesquilinear Forms
    # =========================================================================
    @testset "D. Involutions & Sesquilinear Forms" begin
        # Valid identity involution on F5
        σ_id = identity_involution(F5)
        @test σ_id.status == :VERIFIED_IDENTITY && σ_id.is_identity

        # Rejected illegal involution on F5 (σ(a) = 2a fails σ(1) = 1)
        σ_bad = coefficient_involution(F5, a -> coeff_mul(F5, coeff_coerce(F5, 2), a); name="bad", elements=[0, 1, 2, 3, 4])
        @test σ_bad.status == :REJECTED

        # Non-trivial Frobenius involution on F_25 = F_5[x]/(x^2 - 2)
        P_F5 = univariate_polynomial_ring(F5, :t)
        f_irr = univariate_poly(P_F5, [3, 0, 1])  # t^2 - 2 = t^2 + 3 over F_5 (2 is non-square mod 5)
        ext_F25 = algebraic_extension(F5, f_irr; name="F25")
        F25 = AlgebraicExtensionDomain(ext_F25)
        f25_elts = [ext_element(ext_F25, [a, b]) for a in 0:4 for b in 0:4]
        pow5(x) = begin
            x2 = coeff_mul(F25, x, x)
            x4 = coeff_mul(F25, x2, x2)
            coeff_mul(F25, x4, x)
        end
        σ_frob = coefficient_involution(F25, pow5; name="Frob_5", elements=f25_elts)
        @test σ_frob.status == :VERIFIED_EXHAUSTIVE && !σ_frob.is_identity

        # Hermitian form over F25 with conjugate-linear first slot
        V2_F25 = make_coord_vs(F25, 2, "F25^2")
        ω = ext_element(ext_F25, [0, 1])
        G_herm = [ext_one(ext_F25) ω; σ_frob(ω) ext_one(ext_F25)]
        h_F25 = sesquilinear_form(V2_F25, G_herm, σ_frob; name="h_F25")
        props_h = inspect_sesquilinear_properties(h_F25)
        @test props_h.is_hermitian && props_h.is_nondegenerate && props_h.verified
        # Check conjugate-linearity in 1st slot, linearity in 2nd slot
        e1 = V2_F25.representation.basis_elements[1]
        e2 = V2_F25.representation.basis_elements[2]
        @test coeff_equal(F25, h_F25(vector_scale(V2_F25, ω, e1), e2),
                               coeff_mul(F25, σ_frob(ω), h_F25(e1, e2)))
        @test coeff_equal(F25, h_F25(e1, vector_scale(V2_F25, ω, e2)),
                               coeff_mul(F25, ω, h_F25(e1, e2)))
        # Finite field Hermitian form MUST NOT qualify as a positive-definite inner product
        @test qualify_inner_product_space(h_F25).status == :UNSUPPORTED_DOMAIN
    end

    # =========================================================================
    # Group E: Quadratic Forms, Polarization, Char-2 Guard & Isotropy
    # =========================================================================
    @testset "E. Quadratic Forms & Isotropy" begin
        # Q^2: polarization & recovery
        V2 = make_coord_vs(Q, 2, "Q^2")
        q_Q = quadratic_form(V2, Rational{BigInt}[2 2; 0 2]; name="q_Q")
        rec = recover_symmetric_bilinear(q_Q)
        @test rec.status == :VERIFIED && rec.verified
        @test rec.form.gram[1, 2] == 1//1 && rec.form.gram[2, 1] == 1//1

        # Diagonalization over Q
        diag_res = diagonalize_symmetric_form(rec.form)
        @test diag_res.status == :VERIFIED && diag_res.verified

        # F5^2: q(x, y) = x^2 + y^2 is nondegenerate yet isotropic with witness (1, 2)
        V2_F5 = make_coord_vs(F5, 2, "F5^2")
        B_F5 = bilinear_form(V2_F5, [1 0; 0 1]; name="I_F5")
        @test inspect_bilinear_properties(B_F5).is_nondegenerate
        q_F5 = quadratic_form_from_bilinear(B_F5)
        @test is_isotropic_vector(q_F5, Any[BigInt(1), BigInt(2)]).is_isotropic
        iso_search = find_isotropic_vector_finite(q_F5, [0, 1, 2, 3, 4])
        @test iso_search.status == :ISOTROPIC && iso_search.witness !== nothing

        # F2^2: characteristic 2 guard refuses division by 2
        V2_F2 = make_coord_vs(F2, 2, "F2^2")
        q_F2 = quadratic_form(V2_F2, [0 1; 0 0]; name="q_F2")
        @test recover_symmetric_bilinear(q_F2).status == :UNSUPPORTED_CHAR_2
    end

    # =========================================================================
    # Group F: Inner Products, Orthogonality, Gram-Schmidt & Projections
    # =========================================================================
    @testset "F. Inner Products, Orthogonality & Projections" begin
        V2 = make_coord_vs(Q, 2, "Q^2")
        # Positive-definite form G = [2 1; 1 2]
        B_pd = bilinear_form(V2, Rational{BigInt}[2 1; 1 2]; name="G_pd")
        ips_pd = qualify_inner_product_space(B_pd)
        @test ips_pd.status == :VERIFIED_INNER_PRODUCT

        # Indefinite form G = [1 0; 0 -1] rejected as inner product
        B_ind = bilinear_form(V2, Rational{BigInt}[1 0; 0 -1]; name="G_ind")
        @test qualify_inner_product_space(B_ind).status == :REJECTED_NOT_POSITIVE_DEFINITE

        # Isotropic subspace U = span{(1,1)} under G_ind: U = U^perp, V != U ⊕ U^perp, projection refused
        U_iso = span_subspace(V2, Any[Rational{BigInt}[1, 1]]; name="U_iso")
        oc_iso = orthogonal_complement(B_ind, U_iso)
        @test oc_iso.verified && oc_iso.dimension == 1 && !oc_iso.is_orthogonal_direct_sum
        @test orthogonal_projection(B_ind, U_iso).status == :DEGENERATE_RESTRICTION

        # Gram-Schmidt over Q^2 with G_pd
        gs = gram_schmidt_orthogonalize(B_pd, Any[Rational{BigInt}[1, 0], Rational{BigInt}[1, 1]])
        @test gs.status == :VERIFIED && gs.verified && length(gs.orthogonal_vectors) == 2

        # Orthonormalize over Q^2 with standard inner product on (1, 1): √2 ∉ Q -> refused cleanly
        B_std = bilinear_form(V2, Rational{BigInt}[1 0; 0 1]; name="std")
        on_res = orthonormalize(B_std, Any[Rational{BigInt}[1, 1]])
        @test on_res.status == :UNSUPPORTED_NO_SQRT

        # Orthogonal projection onto U = span{(1, 0)} under G_pd
        U1 = span_subspace(V2, Any[Rational{BigInt}[1, 0]]; name="U1")
        proj_res = orthogonal_projection(B_pd, U1)
        @test proj_res.status == :VERIFIED && proj_res.verified
        @test proj_res.idempotent && proj_res.self_adjoint && proj_res.image_equals_U && proj_res.kernel_equals_Uperp
    end

    # =========================================================================
    # Group G: Adjoints, Degenerate Adjoints, Operator Properties & Spectrum
    # =========================================================================
    @testset "G. Adjoints, Operator Properties & GEN4D Spectrum" begin
        V2 = make_coord_vs(Q, 2, "Q^2")
        V3 = make_coord_vs(Q, 3, "Q^3")

        # Rectangular isometric embedding Q^2 -> Q^3: T†T = I_2, NOT unitary
        B2 = bilinear_form(V2, Rational{BigInt}[1 0; 0 1]; name="I2")
        B3 = bilinear_form(V3, Rational{BigInt}[1 0 0; 0 1 0; 0 0 1]; name="I3")
        T_emb = linear_map_from_matrix(V2, V3, canonical_basis(V2), canonical_basis(V3), Rational{BigInt}[1 0; 0 1; 0 0]; name="ι")
        props_emb = inspect_operator_adjoint_properties(T_emb, B2, B3)
        @test props_emb.is_isometry && !props_emb.is_unitary

        # Degenerate form G_V = diag(1, 0): non-unique vs. no adjoint
        B_deg = bilinear_form(V2, Rational{BigInt}[1 0; 0 0]; name="G_deg")
        T_ok = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), Rational{BigInt}[1 0; 0 0]; name="T_ok")
        @test compute_adjoint(T_ok, B_deg, B2).status == :NON_UNIQUE_ADJOINT
        T_no = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), Rational{BigInt}[0 1; 0 0]; name="T_no")
        @test compute_adjoint(T_no, B_deg, B2).status == :NO_ADJOINT

        # Non-orthogonal basis quantum operator: H = [2 3; 3 -2], P = [1 1; 0 1]
        # A = P^{-1} H P = [-1 4; 3 1] is NOT symmetric (A^T != A), but IS G-self-adjoint for G = P^T P = [1 1; 1 2]
        A_nonorth = Rational{BigInt}[-1 4; 3 1]
        G_nonorth = Rational{BigInt}[1 1; 1 2]
        B_nonorth = bilinear_form(V2, G_nonorth; name="G_nonorth")
        T_H = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), A_nonorth; name="H_nonorth")
        spec_H = compute_form_operator_spectrum(T_H, B_nonorth)
        @test spec_H.operator_properties.is_self_adjoint
        @test spec_H.used_positive_definite_gram
        evals_H = sort(real.(spec_H.spectrum.numeric_eigenvalues))
        @test isapprox(evals_H[1], -sqrt(13.0); atol=1e-9)
        @test isapprox(evals_H[2],  sqrt(13.0); atol=1e-9)

        # Indefinite G-self-adjoint counterexample: A = [0 1; -1 0], G = diag(1, -1) -> eigenvalues ±i
        B_ind = bilinear_form(V2, Rational{BigInt}[1 0; 0 -1]; name="G_ind")
        T_ind = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), Rational{BigInt}[0 1; -1 0]; name="A_ind")
        spec_ind = compute_form_operator_spectrum(T_ind, B_ind)
        @test spec_ind.operator_properties.is_self_adjoint
        @test !spec_ind.used_positive_definite_gram
        @test any(λ -> abs(imag(λ)) > 0.5, spec_ind.spectrum.numeric_eigenvalues)
    end

    # =========================================================================
    # Group H: Formal KernelChecked Theorems (F5, F8, F10)
    # =========================================================================
    @testset "H. Formal KernelChecked Proofs" begin
        # F5: Dual pullback composition reversal (S ∘ T)* φ = T*(S* φ)
        th = TheorySnapshot()
        th, U_car = algebraic_carrier(th, "p4d_U", "U")
        th, V_car = algebraic_carrier(th, "p4d_V", "V")
        th, W_car = algebraic_carrier(th, "p4d_W", "W")
        th, K_car = algebraic_carrier(th, "p4d_K", "K")
        th, T_op = unary_operation(th, U_car, V_car, "p4d_T", "T")
        th, S_op = unary_operation(th, V_car, W_car, "p4d_S", "S")
        th, phi_op = unary_operation(th, W_car, K_car, "p4d_phi", "phi")
        th, ST_op = unary_operation(th, U_car, W_car, "p4d_ST", "ST")
        th, Sstar_op = unary_operation(th, V_car, K_car, "p4d_Sstar", "S*phi")
        th, TSstar_op = unary_operation(th, U_car, K_car, "p4d_TSstar", "T*S*phi")
        th, STstar_op = unary_operation(th, U_car, K_car, "p4d_STstar", "(ST)*phi")

        comp_f(D_sym, C_sym, h_sym, g_sym, f_sym) = forall_in(D_sym) do x, c
            element_equality_formula(C_sym, apply_term(h_sym, x; context=c),
                       apply_term(g_sym, apply_term(f_sym, x; context=c); context=c); formation_context=c)
        end
        th, st_ax = declare_axiom(th, "ax.st", "ST def", comp_f(U_car.symbol, W_car.symbol, ST_op.op_sym, S_op.op_sym, T_op.op_sym))
        th, ss_ax = declare_axiom(th, "ax.ss", "S* def", comp_f(V_car.symbol, K_car.symbol, Sstar_op.op_sym, phi_op.op_sym, S_op.op_sym))
        th, ts_ax = declare_axiom(th, "ax.ts", "T*S* def", comp_f(U_car.symbol, K_car.symbol, TSstar_op.op_sym, Sstar_op.op_sym, T_op.op_sym))
        th, sts_ax = declare_axiom(th, "ax.sts", "(ST)* def", comp_f(U_car.symbol, K_car.symbol, STstar_op.op_sym, phi_op.op_sym, ST_op.op_sym))

        th, t_tot_ax = declare_axiom(th, "ax.t_tot", "T total",
            forall_in(U_car.symbol) do u, c
                membership_formula(apply_term(T_op.op_sym, u; context=c), V_car.symbol)
            end)
        th, thm_f5 = prove_dual_pullback_composition(
            th, U_car, V_car, W_car, K_car,
            T_op, S_op, phi_op, ST_op,
            Sstar_op, TSstar_op, STstar_op,
            t_tot_ax, st_ax, ss_ax, ts_ax, sts_ax
        )
        @test thm_f5 isa Theorem
        @test thm_f5.statement == dual_pullback_composition_formula(U_car.symbol, K_car.symbol, STstar_op.op_sym, TSstar_op.op_sym)

        # F10: Adjoint uniqueness under nondegeneracy
        th2 = TheorySnapshot()
        th2, W2 = algebraic_carrier(th2, "p4d_W2", "W2")
        th2, V2c = algebraic_carrier(th2, "p4d_V2c", "V2c")
        th2, K2 = algebraic_carrier(th2, "p4d_K2", "K2")
        th2, A1_op = unary_operation(th2, W2, V2c, "p4d_A1", "A1")
        th2, A2_op = unary_operation(th2, W2, V2c, "p4d_A2", "A2")
        th2, lhs_op = unary_operation(th2, W2, K2, "p4d_lhs", "lhs")
        th2, r1_op = unary_operation(th2, W2, K2, "p4d_r1", "r1")
        th2, r2_op = unary_operation(th2, W2, K2, "p4d_r2", "r2")
        f_adj1 = forall_in(W2.symbol) do w, c
            element_equality_formula(K2.symbol, apply_term(lhs_op.op_sym, w; context=c), apply_term(r1_op.op_sym, w; context=c); formation_context=c)
        end
        f_adj2 = forall_in(W2.symbol) do w, c
            element_equality_formula(K2.symbol, apply_term(lhs_op.op_sym, w; context=c), apply_term(r2_op.op_sym, w; context=c); formation_context=c)
        end
        f_nd = forall_in(W2.symbol) do w, c
            implies_formula(
                element_equality_formula(K2.symbol, apply_term(r1_op.op_sym, w; context=c), apply_term(r2_op.op_sym, w; context=c); formation_context=c),
                element_equality_formula(V2c.symbol, apply_term(A1_op.op_sym, w; context=c), apply_term(A2_op.op_sym, w; context=c); formation_context=c)
            )
        end
        th2, ax1 = declare_axiom(th2, "ax.adj1", "adj1", f_adj1)
        th2, ax2 = declare_axiom(th2, "ax.adj2", "adj2", f_adj2)
        th2, ax3 = declare_axiom(th2, "ax.nd", "nondeg", f_nd)
        th2, thm_f10 = prove_adjoint_uniqueness(
            th2, W2, V2c, K2, A1_op.op_sym, A2_op.op_sym, lhs_op.op_sym, r1_op.op_sym, r2_op.op_sym,
            ax1, ax2, ax3
        )
        @test thm_f10 isa Theorem
        @test thm_f10.statement == adjoint_uniqueness_formula(W2.symbol, V2c.symbol, A1_op.op_sym, A2_op.op_sym)
    end

    # =========================================================================
    # Group I: Tampering & Negative Tests
    # =========================================================================
    @testset "I. Tampering & Negative Tests" begin
        V2 = make_coord_vs(Q, 2, "Q^2")
        V2_other = make_coord_vs(Q, 2, "Q^2_other")
        V2s = construct_dual_space(V2)
        V2s_other = construct_dual_space(V2_other)

        # Functional from wrong dual space rejected
        φ_other = construct_linear_functional(V2s_other, Rational{BigInt}[1, 0])
        @test !verify_linear_functional(V2s, φ_other).passed

        # Unverified callback rejected by construct_dual_map and compute_adjoint
        T_unv = effective_linear_map(V2, V2, v -> v; name="unv", qualification=:unverified_callback)
        @test_throws ArgumentError construct_dual_map(T_unv, V2s, V2s)
        B_id = bilinear_form(V2, Rational{BigInt}[1 0; 0 1]; name="I")
        @test_throws ArgumentError compute_adjoint(T_unv, B_id)

        # Budget exceeded on finite isotropic search
        V2_F5 = make_coord_vs(F5, 2, "F5^2")
        q_F5 = quadratic_form(V2_F5, [1 0; 0 1])
        @test find_isotropic_vector_finite(q_F5, [0, 1, 2, 3, 4]; max_checks=5).status == :BUDGET_EXCEEDED
    end
end
