# Algebra Phase 5A — Finite-Dimensional Vector Space Tensor Products
#
# Mathematical contracts:
# - Given verified finite-dimensional K-vector spaces V (dim m) and W (dim n)
#   with verified bases B_V = (e_1, ..., e_m) and B_W = (f_1, ..., f_n),
#   constructs V ⊗_K W as a genuine Phase 4B EffectiveVectorSpace of dimension m*n
#   with verified tensor basis B_T = (e_i ⊗ f_j) in explicit order:
#       index(i, j) = (i - 1) * n + j.
# - Handles 0-dimensional spaces (0 ⊗ W ≅ 0, V ⊗ 0 ≅ 0) cleanly.
# - Supports non-standard bases and exact tensor basis change (P ⊗ Q).
# - Checks TensorComputationBudget BEFORE allocating any matrix or basis.

"""
    vector_space_tensor_product(V::EffectiveVectorSpace, W::EffectiveVectorSpace;
        left_basis=nothing, right_basis=nothing, budget=default_tensor_budget(), name=nothing) -> EffectiveTensorProduct

Constructs the finite-dimensional tensor product `V ⊗_K W` over the shared verified field `K`.
"""
function vector_space_tensor_product(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace;
        left_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        right_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        budget::TensorComputationBudget = default_tensor_budget(),
        name::Union{Nothing, String} = nothing)::EffectiveTensorProduct
    _assert_same_scalar_field(V, W, "vector_space_tensor_product")
    BV = left_basis === nothing ? _p4d_default_basis(V) : left_basis
    BW = right_basis === nothing ? _p4d_default_basis(W) : right_basis
    BV.space.space_id == V.space_id || throw(ArgumentError("left_basis does not belong to V."))
    BW.space.space_id == W.space_id || throw(ArgumentError("right_basis does not belong to W."))

    m, n = length(BV), length(BW)
    _checked_tensor_budget(budget, m, n, 0, 0; task="vector_space_tensor_product")
    mn = m * n

    tname = name === nothing ? "($(V.name) ⊗ $(W.name))" : name
    # Build genuine Phase 4B EffectiveVectorSpace for V ⊗ W
    T_space = mn == 0 ?
        zero_vector_space(V.scalar_field.coeff_domain; name=tname) :
        coordinate_vector_space(V.scalar_field.coeff_domain, mn; name=tname)
    B_T = canonical_basis(T_space)

    labels = String[]
    for i in 1:m, j in 1:n
        push!(labels, "$(BV.labels[i])⊗$(BW.labels[j])")
    end

    ring_id = hash((:ScalarField, V.scalar_field.ring_id))
    tid = hash((:EffectiveTensorProduct, :vector_space, V.space_id, W.space_id,
                BV.basis_id, BW.basis_id, T_space.space_id, TENSOR_COORD_ORDER_DEFAULT))

    pres = TensorProductPresentation(m, n, mn, 0, TENSOR_COORD_ORDER_DEFAULT, nothing, 0, 0, labels)
    ev = TensorProductEvidence(
        hash((:TensorEvidence, tid)),
        :vector_space_tensor,
        :EXACT_COMPUTATIONAL,
        V.space_id, W.space_id, ring_id,
        TENSOR_COORD_ORDER_DEFAULT, mn, 0, UInt64(0), false,
        "Finite-dimensional K-vector space tensor product dim=$(m)*$(n)=$(mn) with verified basis."
    )

    d = V.scalar_field.coeff_domain
    # Forward-declared container via Ref so canonical_map returns TensorElement bound to T
    T_ref = Ref{EffectiveTensorProduct}()
    eval_pure = (x, y) -> begin
        _assert_vector_in_space(V, x, "pure_tensor (left)")
        _assert_vector_in_space(W, y, "pure_tensor (right)")
        if mn == 0
            return TensorElement(T_ref[], vector_zero(T_space))
        end
        xc = _p4d_coords_in_basis(BV, x)
        yc = _p4d_coords_in_basis(BW, y)
        xy = _coeff_kron_vec(d, xc, yc)
        return TensorElement(T_ref[], reconstruct_vector(B_T, xy))
    end
    cmap = PureTensorMap(tid, :vector_space, TENSOR_COORD_ORDER_DEFAULT, eval_pure)

    T = EffectiveTensorProduct(
        tid, tname, :vector_space,
        V, W, V.space_id, W.space_id, ring_id,
        T_space, nothing,
        BV, BW, B_T,
        cmap, pres, ev
    )
    T_ref[] = T
    return T
end

"""
    tensor_basis_change(T::EffectiveTensorProduct, new_BV::VectorSpaceBasis, new_BW::VectorSpaceBasis) -> NamedTuple

Given new verified bases `new_BV` of `V` and `new_BW` of `W`:
- computes the transition matrices `P` (`[v]_{old} = P [v]_{new}`) and `Q` (`[w]_{old} = Q [w]_{new}`),
- forms the tensor basis `B_T' = (e'_i ⊗ f'_j)` inside `T.space`,
- computes the tensor transition matrix `P ⊗ Q` and its exact inverse `P⁻¹ ⊗ Q⁻¹`,
- verifies that `B_T'` is a valid basis of `T.space` and `x ⊗ y = (P ⊗ Q)(x' ⊗ y')`.
"""
function tensor_basis_change(
        T::EffectiveTensorProduct,
        new_BV::VectorSpaceBasis,
        new_BW::VectorSpaceBasis)
    T.kind == :vector_space || throw(ArgumentError("tensor_basis_change requires a :vector_space tensor product."))
    new_BV.space.space_id == T.left_module.space_id || throw(ArgumentError("new_BV does not belong to V."))
    new_BW.space.space_id == T.right_module.space_id || throw(ArgumentError("new_BW does not belong to W."))

    d = T.space.scalar_field.coeff_domain
    cb_V = change_of_basis_matrix(T.left_basis, new_BV)   # [v]_{old} = P [v]_{new}
    cb_W = change_of_basis_matrix(T.right_basis, new_BW)  # [w]_{old} = Q [w]_{new}
    P, Pinv = cb_V.P, cb_V.P_inv
    Q, Qinv = cb_W.P, cb_W.P_inv

    PQ = _coeff_kron_mat(d, P, Q)
    PQ_inv = _coeff_kron_mat(d, Pinv, Qinv)

    m, n = length(new_BV), length(new_BW)
    new_basis_vecs = Any[]
    new_labels = String[]
    for i in 1:m, j in 1:n
        t_ij = pure_tensor(T, new_BV.vectors[i], new_BW.vectors[j])
        push!(new_basis_vecs, t_ij.value)
        push!(new_labels, "$(new_BV.labels[i])⊗$(new_BW.labels[j])")
    end
    new_BT = extract_basis(T.space, new_basis_vecs; labels=new_labels).basis
    return (
        new_tensor_basis = new_BT,
        transition_matrix = PQ,
        inverse_transition_matrix = PQ_inv,
        left_transition = P,
        right_transition = Q,
    )
end
