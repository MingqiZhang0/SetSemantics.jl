# Algebra Phase 5A — Tensor Forms, Adjoints & Composite Operator Spectral Bridge
#
# Mathematical contracts:
# - Consumes Phase 4D `BilinearPairing`, `SesquilinearForm`, `CoefficientInvolution`,
#   `InnerProductSpace`, `compute_adjoint`, and GEN4D `compute_spectrum` directly.
# - Given bilinear forms B_V on V and B_W on W, constructs B_T on V ⊗ W satisfying
#     B_T(v ⊗ w, v' ⊗ w') = B_V(v, v') * B_W(w, w')
#   as a genuine Phase 4D `BilinearPairing` on `T.space` with Gram matrix G_V ⊗ G_W.
# - Given sesquilinear forms h_V on V and h_W on W sharing the SAME verified
#   involution σ (conjugate-linear in first slot, linear in second), constructs
#     h_T(v ⊗ w, v' ⊗ w') = h_V(v, v') * h_W(w, w')
#   as a genuine Phase 4D `SesquilinearForm` on `T.space`.
#   Refuses mismatched involutions and NEVER auto-upgrades to positive-definite inner product.
# - Verifies (A ⊗ B)† = A† ⊗ B† via Phase 4D `compute_adjoint`.
# - Constructs composite sum operators H = H_1 ⊗ I_W + I_V ⊗ H_2 as genuine
#   Phase 4B `EffectiveLinearMap`s consumable by Phase 4D and GEN4D.

"""
    tensor_bilinear_form(B_V::BilinearPairing, B_W::BilinearPairing;
        tensor_space=nothing, name=nothing) -> BilinearPairing

Constructs the tensor product bilinear form `B_T : (V ⊗ W) × (V ⊗ W) → K`
satisfying `B_T(v ⊗ w, v' ⊗ w') = B_V(v, v') B_W(w, w')` as a genuine Phase 4D
`BilinearPairing` on `T.space`.
"""
function tensor_bilinear_form(
        B_V::BilinearPairing,
        B_W::BilinearPairing;
        tensor_space::Union{Nothing, EffectiveTensorProduct} = nothing,
        name::Union{Nothing, String} = nothing)::BilinearPairing
    (B_V.is_same_space && B_W.is_same_space) ||
        throw(ArgumentError("tensor_bilinear_form requires same-space bilinear forms on V and W."))
    _assert_same_scalar_field(B_V.left_space, B_W.left_space, "tensor_bilinear_form")

    T = tensor_space === nothing ?
        vector_space_tensor_product(B_V.left_space, B_W.left_space;
            left_basis=B_V.left_basis, right_basis=B_W.left_basis) : tensor_space
    T.kind == :vector_space || throw(ArgumentError("tensor_space must be a :vector_space tensor product."))
    T.left_id == B_V.left_space.space_id || throw(ArgumentError("tensor_space left space != B_V space."))
    T.right_id == B_W.left_space.space_id || throw(ArgumentError("tensor_space right space != B_W space."))

    # Align B_V and B_W to T's own left/right bases if needed
    BV_aligned = (B_V.left_basis.basis_id == T.left_basis.basis_id) ? B_V : change_basis_bilinear(B_V, T.left_basis, T.left_basis)
    BW_aligned = (B_W.left_basis.basis_id == T.right_basis.basis_id) ? B_W : change_basis_bilinear(B_W, T.right_basis, T.right_basis)

    d = B_V.field
    G_T = _coeff_kron_mat(d, BV_aligned.gram, BW_aligned.gram)
    nm = name === nothing ? "($(B_V.name)⊗$(B_W.name))" : name
    return bilinear_form(T.space, G_T; basis=T.tensor_basis, name=nm)
end

"""
    tensor_sesquilinear_form(h_V::SesquilinearForm, h_W::SesquilinearForm;
        tensor_space=nothing, name=nothing) -> SesquilinearForm

Constructs `h_T(v ⊗ w, v' ⊗ w') = h_V(v, v') h_W(w, w')` as a genuine Phase 4D
`SesquilinearForm` on `T.space`. Strictly requires identical verified involutions `σ`.
"""
function tensor_sesquilinear_form(
        h_V::SesquilinearForm,
        h_W::SesquilinearForm;
        tensor_space::Union{Nothing, EffectiveTensorProduct} = nothing,
        name::Union{Nothing, String} = nothing)::SesquilinearForm
    (h_V.is_same_space && h_W.is_same_space) ||
        throw(ArgumentError("tensor_sesquilinear_form requires same-space sesquilinear forms on V and W."))
    _assert_same_scalar_field(h_V.left_space, h_W.left_space, "tensor_sesquilinear_form")
    h_V.involution.involution_id == h_W.involution.involution_id ||
        throw(ArgumentError("Cannot tensor sesquilinear forms with different involutions: $(h_V.involution.name) vs $(h_W.involution.name)."))

    T = tensor_space === nothing ?
        vector_space_tensor_product(h_V.left_space, h_W.left_space;
            left_basis=h_V.left_basis, right_basis=h_W.left_basis) : tensor_space
    T.kind == :vector_space || throw(ArgumentError("tensor_space must be a :vector_space tensor product."))
    T.left_id == h_V.left_space.space_id || throw(ArgumentError("tensor_space left space != h_V space."))
    T.right_id == h_W.left_space.space_id || throw(ArgumentError("tensor_space right space != h_W space."))

    hV_al = (h_V.left_basis.basis_id == T.left_basis.basis_id) ? h_V : change_basis_sesquilinear(h_V, T.left_basis, T.left_basis)
    hW_al = (h_W.left_basis.basis_id == T.right_basis.basis_id) ? h_W : change_basis_sesquilinear(h_W, T.right_basis, T.right_basis)

    d = h_V.field
    G_T = _coeff_kron_mat(d, hV_al.gram, hW_al.gram)
    nm = name === nothing ? "($(h_V.name)⊗$(h_W.name))" : name
    return sesquilinear_form(T.space, G_T, h_V.involution; basis=T.tensor_basis, name=nm)
end

"""
    verify_tensor_adjoint(A::EffectiveLinearMap, B::EffectiveLinearMap,
        h_V::SesquilinearForm, h_W::SesquilinearForm; tensor_space=nothing) -> NamedTuple

Independently computes `(A ⊗ B)†` via Phase 4D `compute_adjoint` on `h_V ⊗ h_W`,
computes `A† ⊗ B†`, and verifies `(A ⊗ B)† == A† ⊗ B†`.
"""
function verify_tensor_adjoint(
        A::EffectiveLinearMap,
        B::EffectiveLinearMap,
        h_V::SesquilinearForm,
        h_W::SesquilinearForm;
        tensor_space::Union{Nothing, EffectiveTensorProduct} = nothing)
    T = tensor_space === nothing ?
        vector_space_tensor_product(h_V.left_space, h_W.left_space;
            left_basis=h_V.left_basis, right_basis=h_W.left_basis) : tensor_space
    h_T = tensor_sesquilinear_form(h_V, h_W; tensor_space=T)

    adj_A = compute_adjoint(A, h_V, h_V)
    adj_B = compute_adjoint(B, h_W, h_W)
    AB = tensor_linear_map(A, B; domain_tensor=T, codomain_tensor=T).linear_map
    adj_AB = compute_adjoint(AB, h_T, h_T)

    if adj_A.status != :UNIQUE_ADJOINT || adj_B.status != :UNIQUE_ADJOINT || adj_AB.status != :UNIQUE_ADJOINT
        return (verified = false, status = :NON_UNIQUE_OR_MISSING_ADJOINT,
                adj_AB = adj_AB, adj_A_tensor_adj_B = nothing)
    end
    adjA_adjB = tensor_linear_map(adj_A.adjoint_map, adj_B.adjoint_map;
        domain_tensor=T, codomain_tensor=T).linear_map
    ok = _p5a_lm_eq(adj_AB.adjoint_map, adjA_adjB)
    return (verified = ok, status = ok ? :VERIFIED : :FAILED,
            adj_AB = adj_AB, adj_A_tensor_adj_B = adjA_adjB, tensor_form = h_T)
end

"""
    composite_sum_operator(H1::EffectiveLinearMap, H2::EffectiveLinearMap;
        tensor_space=nothing, name=nothing) -> EffectiveLinearMap

Constructs `H = H_1 ⊗ I_W + I_V ⊗ H_2` as a genuine Phase 4B `EffectiveLinearMap`
on `T.space = V ⊗ W`, directly consumable by Phase 4D (`compute_adjoint`,
`inspect_operator_adjoint_properties`, `compute_form_operator_spectrum`) and GEN4D.
"""
function composite_sum_operator(
        H1::EffectiveLinearMap,
        H2::EffectiveLinearMap;
        tensor_space::Union{Nothing, EffectiveTensorProduct} = nothing,
        name::Union{Nothing, String} = nothing)::EffectiveLinearMap
    H1.domain.space_id == H1.codomain.space_id || throw(ArgumentError("H1 must be an endomorphism."))
    H2.domain.space_id == H2.codomain.space_id || throw(ArgumentError("H2 must be an endomorphism."))
    _assert_same_scalar_field(H1.domain, H2.domain, "composite_sum_operator")

    T = tensor_space === nothing ? vector_space_tensor_product(H1.domain, H2.domain) : tensor_space
    I_V = identity_linear_map(H1.domain)
    I_W = identity_linear_map(H2.domain)

    term1 = tensor_linear_map(H1, I_W; domain_tensor=T, codomain_tensor=T).linear_map
    term2 = tensor_linear_map(I_V, H2; domain_tensor=T, codomain_tensor=T).linear_map
    nm = name === nothing ? "($(H1.name)⊗I + I⊗$(H2.name))" : name
    return add_linear_maps(term1, term2; name=nm)
end
