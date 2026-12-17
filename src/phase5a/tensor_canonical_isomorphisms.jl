# Algebra Phase 5A — Canonical Tensor Isomorphisms & Coherence Verification
#
# Mathematical contracts:
# - Commutativity (symmetry): c_{M,N} : M ⊗ N ≅ N ⊗ M,  c(x ⊗ y) = y ⊗ x
# - Associativity:            α_{L,M,N} : (L ⊗ M) ⊗ N ≅ L ⊗ (M ⊗ N), α((x⊗y)⊗z) = x⊗(y⊗z)
# - Left & right unitors:     λ_M : R ⊗ M ≅ M,  ρ_M : M ⊗ R ≅ M
# - Left & right distributivity over finite direct sums:
#     M ⊗ (N ⊕ P) ≅ (M ⊗ N) ⊕ (M ⊗ P)
#     (M ⊕ N) ⊗ P ≅ (M ⊗ P) ⊕ (N ⊗ P)
# - Every isomorphism explicitly preserves distinct domain/codomain identities,
#   constructs both forward and inverse maps, verifies relation descent (for PID modules),
#   and independently verifies both round-trip compositions equal identity.
# - Concrete coherence verification: Pentagon, Triangle, and Hexagon instances.

"""
    TensorCanonicalIsomorphism

An explicitly constructed, bidirectionally verified canonical isomorphism
`forward : domain → codomain` with `inverse : codomain → domain`.
"""
struct TensorCanonicalIsomorphism
    kind::Symbol
    name::String
    domain::Any
    codomain::Any
    forward::Any
    inverse::Any
    verified::Bool
end

Base.show(io::IO, iso::TensorCanonicalIsomorphism) =
    print(io, "TensorCanonicalIsomorphism($(iso.name), kind=$(iso.kind), verified=$(iso.verified))")

# ---------------------------------------------------------------------------
# Helper: Direct sum and unit objects
# ---------------------------------------------------------------------------

function _p5a_direct_sum(V::EffectiveVectorSpace, W::EffectiveVectorSpace; name=nothing)
    _assert_same_scalar_field(V, W, "_p5a_direct_sum")
    m, n = _p5a_dim(V), _p5a_dim(W)
    nm = name === nothing ? "($(V.name) ⊕ $(W.name))" : name
    d = V.scalar_field.coeff_domain
    return (m + n == 0) ? zero_vector_space(d; name=nm) :
                          coordinate_vector_space(d, m + n; name=nm)
end

function _p5a_direct_sum(M::FinitelyPresentedModule{E}, N::FinitelyPresentedModule{E}; name=nothing) where {E}
    _assert_same_pid(M.ring, N.ring, "_p5a_direct_sum")
    D = _pid_block_diag(M.relation_matrix, N.relation_matrix)
    nm = name === nothing ? "($(M.name) ⊕ $(N.name))" : name
    return finitely_presented_module(D; name=nm)
end

function _p5a_unit_object(V::EffectiveVectorSpace)
    d = V.scalar_field.coeff_domain
    return coordinate_vector_space(d, 1; name="$(coeff_domain_name(d))")
end

function _p5a_unit_object(M::FinitelyPresentedModule{E}) where {E}
    R = M.ring
    Z = ring_matrix(R, Matrix{E}(undef, 1, 0))
    return finitely_presented_module(Z; name=R.contract.name)
end

# ---------------------------------------------------------------------------
# 1. Commutativity Isomorphism: c_{M,N} : M ⊗ N ≅ N ⊗ M
# ---------------------------------------------------------------------------

function _swap_perm_matrix_vs(d::CoefficientDomain, m::Int, n::Int)::Matrix{Any}
    mn = m * n
    P = fill(coeff_zero(d), mn, mn)
    one_d = coeff_one(d)
    for i in 1:m, j in 1:n
        src = tensor_pair_index(i, j, n)
        dst = tensor_pair_index(j, i, m)
        P[dst, src] = one_d
    end
    return P
end

function _swap_perm_matrix_pid(R::EffectiveEuclideanDomain{E}, m::Int, n::Int)::RingMatrix{E} where {E}
    mn = m * n
    entries = fill(pid_zero(R), mn, mn)
    one_R = pid_one(R)
    for i in 1:m, j in 1:n
        src = tensor_pair_index(i, j, n)
        dst = tensor_pair_index(j, i, m)
        entries[dst, src] = one_R
    end
    return ring_matrix(R, entries)
end

function tensor_commutativity_iso(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace;
        T_MN::Union{Nothing, EffectiveTensorProduct} = nothing,
        T_NM::Union{Nothing, EffectiveTensorProduct} = nothing)::TensorCanonicalIsomorphism
    TMN = T_MN === nothing ? vector_space_tensor_product(V, W) : T_MN
    TNM = T_NM === nothing ? vector_space_tensor_product(W, V) : T_NM
    d = V.scalar_field.coeff_domain
    m, n = length(TMN.left_basis), length(TMN.right_basis)
    P_fwd = _swap_perm_matrix_vs(d, m, n)
    P_inv = _swap_perm_matrix_vs(d, n, m)
    fwd = linear_map_from_matrix(TMN.space, TNM.space, TMN.tensor_basis, TNM.tensor_basis, P_fwd; name="c_$(V.name),$(W.name)")
    inv = linear_map_from_matrix(TNM.space, TMN.space, TNM.tensor_basis, TMN.tensor_basis, P_inv; name="c_$(W.name),$(V.name)")
    ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(TMN.space)) &&
         _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(TNM.space))
    return TensorCanonicalIsomorphism(:commutativity, "c_{$(V.name),$(W.name)}", TMN, TNM, fwd, inv, ok)
end

function tensor_commutativity_iso(
        M::FinitelyPresentedModule{E},
        N::FinitelyPresentedModule{E};
        T_MN::Union{Nothing, EffectiveTensorProduct} = nothing,
        T_NM::Union{Nothing, EffectiveTensorProduct} = nothing)::TensorCanonicalIsomorphism where {E}
    TMN = T_MN === nothing ? presented_module_tensor_product(M, N) : T_MN
    TNM = T_NM === nothing ? presented_module_tensor_product(N, M) : T_NM
    R = M.ring
    m, n = M.num_generators, N.num_generators
    P_fwd = _swap_perm_matrix_pid(R, m, n)
    P_inv = _swap_perm_matrix_pid(R, n, m)
    fwd = presented_module_hom(TMN.space, TNM.space, P_fwd; name="c_$(M.name),$(N.name)")
    inv = presented_module_hom(TNM.space, TMN.space, P_inv; name="c_$(N.name),$(M.name)")
    I_mn = ring_identity_matrix(R, m * n)
    ok = ring_mat_eq(ring_mat_mul_pid(P_inv, P_fwd), I_mn) &&
         ring_mat_eq(ring_mat_mul_pid(P_fwd, P_inv), I_mn)
    return TensorCanonicalIsomorphism(:commutativity, "c_{$(M.name),$(N.name)}", TMN, TNM, fwd, inv, ok)
end

# ---------------------------------------------------------------------------
# 2. Associativity Isomorphism: α_{L,M,N} : (L ⊗ M) ⊗ N ≅ L ⊗ (M ⊗ N)
# ---------------------------------------------------------------------------

function tensor_associativity_iso(
        L::EffectiveVectorSpace,
        M::EffectiveVectorSpace,
        N::EffectiveVectorSpace;
        T_LM_N::Union{Nothing, EffectiveTensorProduct} = nothing,
        T_L_MN::Union{Nothing, EffectiveTensorProduct} = nothing)::TensorCanonicalIsomorphism
    TLM = vector_space_tensor_product(L, M)
    TMN = vector_space_tensor_product(M, N)
    dom = T_LM_N === nothing ? vector_space_tensor_product(TLM.space, N) : T_LM_N
    cod = T_L_MN === nothing ? vector_space_tensor_product(L, TMN.space) : T_L_MN
    d = L.scalar_field.coeff_domain
    dimT = dom.presentation.num_generators
    I_mat = fill(coeff_zero(d), dimT, dimT)
    for idx in 1:dimT; I_mat[idx, idx] = coeff_one(d); end
    fwd = linear_map_from_matrix(dom.space, cod.space, dom.tensor_basis, cod.tensor_basis, I_mat; name="α_$(L.name),$(M.name),$(N.name)")
    inv = linear_map_from_matrix(cod.space, dom.space, cod.tensor_basis, dom.tensor_basis, I_mat; name="α⁻¹_$(L.name),$(M.name),$(N.name)")
    ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(dom.space)) &&
         _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(cod.space))
    return TensorCanonicalIsomorphism(:associativity, "α_{$(L.name),$(M.name),$(N.name)}", dom, cod, fwd, inv, ok)
end

function tensor_associativity_iso(
        L::FinitelyPresentedModule{E},
        M::FinitelyPresentedModule{E},
        N::FinitelyPresentedModule{E};
        T_LM_N::Union{Nothing, EffectiveTensorProduct} = nothing,
        T_L_MN::Union{Nothing, EffectiveTensorProduct} = nothing)::TensorCanonicalIsomorphism where {E}
    TLM = presented_module_tensor_product(L, M)
    TMN = presented_module_tensor_product(M, N)
    dom = T_LM_N === nothing ? presented_module_tensor_product(TLM.space, N) : T_LM_N
    cod = T_L_MN === nothing ? presented_module_tensor_product(L, TMN.space) : T_L_MN
    R = L.ring
    dimT = dom.presentation.num_generators
    I_mat = ring_identity_matrix(R, dimT)
    fwd = presented_module_hom(dom.space, cod.space, I_mat; name="α_$(L.name),$(M.name),$(N.name)")
    inv = presented_module_hom(cod.space, dom.space, I_mat; name="α⁻¹_$(L.name),$(M.name),$(N.name)")
    ok = ring_mat_eq(ring_mat_mul_pid(inv.matrix_lift, fwd.matrix_lift), I_mat) &&
         ring_mat_eq(ring_mat_mul_pid(fwd.matrix_lift, inv.matrix_lift), I_mat)
    return TensorCanonicalIsomorphism(:associativity, "α_{$(L.name),$(M.name),$(N.name)}", dom, cod, fwd, inv, ok)
end

# ---------------------------------------------------------------------------
# 3. Left & Right Unit Isomorphisms: λ_M : R ⊗ M ≅ M,  ρ_M : M ⊗ R ≅ M
# ---------------------------------------------------------------------------

function tensor_left_unit_iso(V::EffectiveVectorSpace)::TensorCanonicalIsomorphism
    K1 = _p5a_unit_object(V)
    T = vector_space_tensor_product(K1, V)
    d = V.scalar_field.coeff_domain
    n = _p5a_dim(V)
    I_mat = fill(coeff_zero(d), n, n)
    for i in 1:n; I_mat[i, i] = coeff_one(d); end
    BV = _p4d_default_basis(V)
    fwd = linear_map_from_matrix(T.space, V, T.tensor_basis, BV, I_mat; name="λ_$(V.name)")
    inv = linear_map_from_matrix(V, T.space, BV, T.tensor_basis, I_mat; name="λ⁻¹_$(V.name)")
    ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(T.space)) &&
         _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(V))
    return TensorCanonicalIsomorphism(:left_unit, "λ_{$(V.name)}", T, V, fwd, inv, ok)
end

function tensor_right_unit_iso(V::EffectiveVectorSpace)::TensorCanonicalIsomorphism
    K1 = _p5a_unit_object(V)
    T = vector_space_tensor_product(V, K1)
    d = V.scalar_field.coeff_domain
    n = _p5a_dim(V)
    I_mat = fill(coeff_zero(d), n, n)
    for i in 1:n; I_mat[i, i] = coeff_one(d); end
    BV = _p4d_default_basis(V)
    fwd = linear_map_from_matrix(T.space, V, T.tensor_basis, BV, I_mat; name="ρ_$(V.name)")
    inv = linear_map_from_matrix(V, T.space, BV, T.tensor_basis, I_mat; name="ρ⁻¹_$(V.name)")
    ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(T.space)) &&
         _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(V))
    return TensorCanonicalIsomorphism(:right_unit, "ρ_{$(V.name)}", T, V, fwd, inv, ok)
end

function tensor_left_unit_iso(M::FinitelyPresentedModule{E})::TensorCanonicalIsomorphism where {E}
    R1 = _p5a_unit_object(M)
    T = presented_module_tensor_product(R1, M)
    I_m = ring_identity_matrix(M.ring, M.num_generators)
    fwd = presented_module_hom(T.space, M, I_m; name="λ_$(M.name)")
    inv = presented_module_hom(M, T.space, I_m; name="λ⁻¹_$(M.name)")
    ok = ring_mat_eq(ring_mat_mul_pid(inv.matrix_lift, fwd.matrix_lift), I_m) &&
         ring_mat_eq(ring_mat_mul_pid(fwd.matrix_lift, inv.matrix_lift), I_m)
    return TensorCanonicalIsomorphism(:left_unit, "λ_{$(M.name)}", T, M, fwd, inv, ok)
end

function tensor_right_unit_iso(M::FinitelyPresentedModule{E})::TensorCanonicalIsomorphism where {E}
    R1 = _p5a_unit_object(M)
    T = presented_module_tensor_product(M, R1)
    I_m = ring_identity_matrix(M.ring, M.num_generators)
    fwd = presented_module_hom(T.space, M, I_m; name="ρ_$(M.name)")
    inv = presented_module_hom(M, T.space, I_m; name="ρ⁻¹_$(M.name)")
    ok = ring_mat_eq(ring_mat_mul_pid(inv.matrix_lift, fwd.matrix_lift), I_m) &&
         ring_mat_eq(ring_mat_mul_pid(fwd.matrix_lift, inv.matrix_lift), I_m)
    return TensorCanonicalIsomorphism(:right_unit, "ρ_{$(M.name)}", T, M, fwd, inv, ok)
end

# ---------------------------------------------------------------------------
# 4. Distributivity Over Finite Direct Sums
# ---------------------------------------------------------------------------

function tensor_left_distributivity_iso(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        U::EffectiveVectorSpace)::TensorCanonicalIsomorphism
    WU = _p5a_direct_sum(W, U)
    T_dom = vector_space_tensor_product(V, WU)
    T_VW = vector_space_tensor_product(V, W)
    T_VU = vector_space_tensor_product(V, U)
    cod = _p5a_direct_sum(T_VW.space, T_VU.space)

    d = V.scalar_field.coeff_domain
    m, n, p = _p5a_dim(V), _p5a_dim(W), _p5a_dim(U)
    tot = m * (n + p)
    P_fwd = fill(coeff_zero(d), tot, tot)
    P_inv = fill(coeff_zero(d), tot, tot)
    one_d = coeff_one(d)
    for i in 1:m
        for j in 1:n
            src = tensor_pair_index(i, j, n + p)
            dst = tensor_pair_index(i, j, n)
            P_fwd[dst, src] = one_d
            P_inv[src, dst] = one_d
        end
        for k in 1:p
            src = tensor_pair_index(i, n + k, n + p)
            dst = m * n + tensor_pair_index(i, k, p)
            P_fwd[dst, src] = one_d
            P_inv[src, dst] = one_d
        end
    end
    B_cod = canonical_basis(cod)
    fwd = linear_map_from_matrix(T_dom.space, cod, T_dom.tensor_basis, B_cod, P_fwd; name="δ_L")
    inv = linear_map_from_matrix(cod, T_dom.space, B_cod, T_dom.tensor_basis, P_inv; name="δ_L⁻¹")
    ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(T_dom.space)) &&
         _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(cod))
    return TensorCanonicalIsomorphism(:left_distributivity, "δ_L($(V.name),$(W.name),$(U.name))", T_dom, cod, fwd, inv, ok)
end

function tensor_left_distributivity_iso(
        M::FinitelyPresentedModule{E},
        N::FinitelyPresentedModule{E},
        P::FinitelyPresentedModule{E})::TensorCanonicalIsomorphism where {E}
    R = M.ring
    NP = _p5a_direct_sum(N, P)
    T_dom = presented_module_tensor_product(M, NP)
    T_MN = presented_module_tensor_product(M, N)
    T_MP = presented_module_tensor_product(M, P)
    cod = _p5a_direct_sum(T_MN.space, T_MP.space)

    m, n, p = M.num_generators, N.num_generators, P.num_generators
    tot = m * (n + p)
    fwd_e = fill(pid_zero(R), tot, tot)
    inv_e = fill(pid_zero(R), tot, tot)
    one_R = pid_one(R)
    for i in 1:m
        for j in 1:n
            src = tensor_pair_index(i, j, n + p)
            dst = tensor_pair_index(i, j, n)
            fwd_e[dst, src] = one_R
            inv_e[src, dst] = one_R
        end
        for k in 1:p
            src = tensor_pair_index(i, n + k, n + p)
            dst = m * n + tensor_pair_index(i, k, p)
            fwd_e[dst, src] = one_R
            inv_e[src, dst] = one_R
        end
    end
    P_fwd = ring_matrix(R, fwd_e)
    P_inv = ring_matrix(R, inv_e)
    fwd = presented_module_hom(T_dom.space, cod, P_fwd; name="δ_L")
    inv = presented_module_hom(cod, T_dom.space, P_inv; name="δ_L⁻¹")
    I_tot = ring_identity_matrix(R, tot)
    ok = ring_mat_eq(ring_mat_mul_pid(P_inv, P_fwd), I_tot) &&
         ring_mat_eq(ring_mat_mul_pid(P_fwd, P_inv), I_tot)
    return TensorCanonicalIsomorphism(:left_distributivity, "δ_L($(M.name),$(N.name),$(P.name))", T_dom, cod, fwd, inv, ok)
end

function tensor_right_distributivity_iso(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        U::EffectiveVectorSpace)::TensorCanonicalIsomorphism
    VW = _p5a_direct_sum(V, W)
    T_dom = vector_space_tensor_product(VW, U)
    T_VU = vector_space_tensor_product(V, U)
    T_WU = vector_space_tensor_product(W, U)
    cod = _p5a_direct_sum(T_VU.space, T_WU.space)
    d = V.scalar_field.coeff_domain
    tot = T_dom.presentation.num_generators
    I_mat = fill(coeff_zero(d), tot, tot)
    for idx in 1:tot; I_mat[idx, idx] = coeff_one(d); end
    B_cod = canonical_basis(cod)
    fwd = linear_map_from_matrix(T_dom.space, cod, T_dom.tensor_basis, B_cod, I_mat; name="δ_R")
    inv = linear_map_from_matrix(cod, T_dom.space, B_cod, T_dom.tensor_basis, I_mat; name="δ_R⁻¹")
    ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(T_dom.space)) &&
         _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(cod))
    return TensorCanonicalIsomorphism(:right_distributivity, "δ_R($(V.name),$(W.name),$(U.name))", T_dom, cod, fwd, inv, ok)
end

# ---------------------------------------------------------------------------
# 5. Concrete Coherence Verification (Pentagon, Triangle, Hexagon)
# ---------------------------------------------------------------------------

function verify_pentagon_coherence(
        A::EffectiveVectorSpace,
        B::EffectiveVectorSpace,
        C::EffectiveVectorSpace,
        D::EffectiveVectorSpace)::TensorVerificationResult
    AB = vector_space_tensor_product(A, B)
    BC = vector_space_tensor_product(B, C)
    CD = vector_space_tensor_product(C, D)
    AB_C = vector_space_tensor_product(AB.space, C)
    A_BC = vector_space_tensor_product(A, BC.space)
    BC_D = vector_space_tensor_product(BC.space, D)
    B_CD = vector_space_tensor_product(B, CD.space)

    S0 = vector_space_tensor_product(AB_C.space, D)
    S1 = vector_space_tensor_product(A_BC.space, D)
    S2 = vector_space_tensor_product(A, BC_D.space)
    S3 = vector_space_tensor_product(A, B_CD.space)
    S4 = vector_space_tensor_product(AB.space, CD.space)

    α_ABC = tensor_associativity_iso(A, B, C; T_LM_N=AB_C, T_L_MN=A_BC).forward
    α_BCD = tensor_associativity_iso(B, C, D; T_LM_N=BC_D, T_L_MN=B_CD).forward
    α_A_BC_D = tensor_associativity_iso(A, BC.space, D; T_LM_N=S1, T_L_MN=S2).forward
    α_AB_C_D = tensor_associativity_iso(AB.space, C, D; T_LM_N=S0, T_L_MN=S4).forward
    α_A_B_CD = tensor_associativity_iso(A, B, CD.space; T_LM_N=S4, T_L_MN=S3).forward

    step1 = tensor_linear_map(α_ABC, identity_linear_map(D); domain_tensor=S0, codomain_tensor=S1).linear_map
    step3 = tensor_linear_map(identity_linear_map(A), α_BCD; domain_tensor=S2, codomain_tensor=S3).linear_map

    path_long = compose_linear_maps(step3, compose_linear_maps(α_A_BC_D, step1))
    path_short = compose_linear_maps(α_A_B_CD, α_AB_C_D)

    eq_ok = _p5a_lm_eq(path_long, path_short)
    checks = Dict(:pentagon_commutes => eq_ok)
    return TensorVerificationResult(eq_ok, eq_ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
        eq_ok ? "Pentagon coherence diagram commutes on ($(A.name), $(B.name), $(C.name), $(D.name))." :
                "Pentagon coherence failed.", nothing)
end

function verify_triangle_coherence(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace)::TensorVerificationResult
    K1 = _p5a_unit_object(V)
    VK = vector_space_tensor_product(V, K1)
    KW = vector_space_tensor_product(K1, W)
    S_dom = vector_space_tensor_product(VK.space, W)
    S_mid = vector_space_tensor_product(V, KW.space)
    S_cod = vector_space_tensor_product(V, W)

    α = tensor_associativity_iso(V, K1, W; T_LM_N=S_dom, T_L_MN=S_mid).forward
    d = V.scalar_field.coeff_domain
    nW = _p5a_dim(W)
    nV = _p5a_dim(V)
    IW = fill(coeff_zero(d), nW, nW); for i in 1:nW; IW[i, i] = coeff_one(d); end
    IV = fill(coeff_zero(d), nV, nV); for i in 1:nV; IV[i, i] = coeff_one(d); end
    λ_W_map = linear_map_from_matrix(KW.space, W, KW.tensor_basis, _p4d_default_basis(W), IW)
    ρ_V_map = linear_map_from_matrix(VK.space, V, VK.tensor_basis, _p4d_default_basis(V), IV)

    id_V_λ_W = tensor_linear_map(identity_linear_map(V), λ_W_map; domain_tensor=S_mid, codomain_tensor=S_cod).linear_map
    ρ_V_id_W = tensor_linear_map(ρ_V_map, identity_linear_map(W); domain_tensor=S_dom, codomain_tensor=S_cod).linear_map

    lhs = compose_linear_maps(id_V_λ_W, α)
    eq_ok = _p5a_lm_eq(lhs, ρ_V_id_W)
    checks = Dict(:triangle_commutes => eq_ok)
    return TensorVerificationResult(eq_ok, eq_ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
        eq_ok ? "Triangle coherence diagram commutes on ($(V.name), $(W.name))." :
                "Triangle coherence failed.", nothing)
end

function verify_hexagon_coherence(
        A::EffectiveVectorSpace,
        B::EffectiveVectorSpace,
        C::EffectiveVectorSpace)::TensorVerificationResult
    AB = vector_space_tensor_product(A, B)
    BA = vector_space_tensor_product(B, A)
    BC = vector_space_tensor_product(B, C)
    AC = vector_space_tensor_product(A, C)
    CA = vector_space_tensor_product(C, A)

    AB_C = vector_space_tensor_product(AB.space, C)
    A_BC = vector_space_tensor_product(A, BC.space)
    BC_A = vector_space_tensor_product(BC.space, A)
    B_CA = vector_space_tensor_product(B, CA.space)
    BA_C = vector_space_tensor_product(BA.space, C)
    B_AC = vector_space_tensor_product(B, AC.space)

    α_ABC = tensor_associativity_iso(A, B, C; T_LM_N=AB_C, T_L_MN=A_BC).forward
    c_A_BC = tensor_commutativity_iso(A, BC.space; T_MN=A_BC, T_NM=BC_A).forward
    α_BCA = tensor_associativity_iso(B, C, A; T_LM_N=BC_A, T_L_MN=B_CA).forward

    c_AB = tensor_commutativity_iso(A, B; T_MN=AB, T_NM=BA).forward
    c_AC = tensor_commutativity_iso(A, C; T_MN=AC, T_NM=CA).forward
    α_BAC = tensor_associativity_iso(B, A, C; T_LM_N=BA_C, T_L_MN=B_AC).forward

    c_AB_idC = tensor_linear_map(c_AB, identity_linear_map(C); domain_tensor=AB_C, codomain_tensor=BA_C).linear_map
    idB_c_AC = tensor_linear_map(identity_linear_map(B), c_AC; domain_tensor=B_AC, codomain_tensor=B_CA).linear_map

    path1 = compose_linear_maps(α_BCA, compose_linear_maps(c_A_BC, α_ABC))
    path2 = compose_linear_maps(idB_c_AC, compose_linear_maps(α_BAC, c_AB_idC))

    eq_ok = _p5a_lm_eq(path1, path2)
    checks = Dict(:hexagon_commutes => eq_ok)
    return TensorVerificationResult(eq_ok, eq_ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
        eq_ok ? "Hexagon coherence diagram commutes on ($(A.name), $(B.name), $(C.name))." :
                "Hexagon coherence failed.", nothing)
end
