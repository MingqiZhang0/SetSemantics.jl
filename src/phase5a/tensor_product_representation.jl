# Algebra Phase 5A — Tensor Product Objects, Pure Tensors & General Tensor Elements
#
# Mathematical contracts:
# - A tensor product M ⊗_R N is a genuine mathematical object carrying:
#     left/right module identities, base ring identity, effective carrier/space/module,
#     canonical bilinear map τ : M × N → M ⊗_R N, generator/basis/relation data,
#     explicit coordinate ordering (:row_major_left_outer), and verifiable evidence.
# - Two tensor products of the same dimension can have distinct mathematical identities.
# - General tensor elements are finite sums Σ_k x_k ⊗ y_k represented in the tensor
#   product's effective coordinates (or quotient representatives for presented modules).
# - Decomposability (pure tensor test) via coefficient matrix rank is strictly restricted
#   to finite-dimensional vector spaces over fields; it is refused on non-field PID modules.

"""
    PureTensorMap

Canonical bilinear map `τ : M × N → M ⊗_R N`, `τ(x, y) = x ⊗ y`.
"""
struct PureTensorMap
    tensor_id::UInt64
    kind::Symbol                # :vector_space, :presented_pid
    coord_order::Symbol
    eval_fn::Function           # (x, y) -> TensorElement
end

(τ::PureTensorMap)(x, y) = τ.eval_fn(x, y)

"""
    TensorProductPresentation

Records the generator-and-relation presentation of a tensor product:
- For vector spaces: free generators `(e_i ⊗ f_j)` with 0 relations.
- For finitely presented PID modules `M = R^m / im(A)`, `N = R^n / im(B)`:
  `M ⊗_R N ≅ R^{mn} / im(D)` where `D = [A ⊗ I_n   I_m ⊗ B]`.
"""
struct TensorProductPresentation
    num_left_generators::Int
    num_right_generators::Int
    num_generators::Int
    num_relations::Int
    coord_order::Symbol
    relation_matrix::Any        # nothing for vector spaces; RingMatrix{E} for presented modules
    left_relation_cols::Int     # a * n
    right_relation_cols::Int    # m * b
    generator_labels::Vector{String}
end

"""
    EffectiveTensorProduct

The core Phase 5A mathematical object representing `M ⊗_R N`.
"""
struct EffectiveTensorProduct
    tensor_id::UInt64
    name::String
    kind::Symbol                           # :vector_space, :presented_pid
    left_module::Any                       # EffectiveVectorSpace or FinitelyPresentedModule
    right_module::Any                      # EffectiveVectorSpace or FinitelyPresentedModule
    left_id::UInt64
    right_id::UInt64
    ring_id::UInt64
    # Underlying JMC object:
    # - :vector_space  -> EffectiveVectorSpace (consumable by Phase 4A-4B, 4D, GEN4D)
    # - :presented_pid -> FinitelyPresentedModule{E} (consumable by Phase 4C)
    space::Any
    # Optional decomposition (for :presented_pid)
    decomposition::Any                     # PIDModuleDecomposition{E} or nothing
    # Bases (for :vector_space)
    left_basis::Any                        # VectorSpaceBasis or nothing
    right_basis::Any                       # VectorSpaceBasis or nothing
    tensor_basis::Any                      # VectorSpaceBasis or nothing
    canonical_map::PureTensorMap
    presentation::TensorProductPresentation
    evidence::TensorProductEvidence
end

const TensorProduct = EffectiveTensorProduct

Base.show(io::IO, T::EffectiveTensorProduct) =
    print(io, "EffectiveTensorProduct($(T.name), kind=$(T.kind), gens=$(T.presentation.num_generators), rels=$(T.presentation.num_relations))")

"""
    TensorElement

An element of an `EffectiveTensorProduct` `T = M ⊗_R N`, bound to `T.tensor_id`.
- For `:vector_space`: `value` is a vector in `T.space` (`EffectiveVectorSpace`).
- For `:presented_pid`: `value` is a representative `Vector{E}` in `R^{mn}` for `T.space` (`FinitelyPresentedModule{E}`).
"""
struct TensorElement
    tensor::EffectiveTensorProduct
    value::Any
end

Base.show(io::IO, t::TensorElement) =
    print(io, "TensorElement($(t.tensor.name): $(t.value))")

function _assert_same_tensor(T::EffectiveTensorProduct, t::TensorElement, ctx::String)
    t.tensor.tensor_id == T.tensor_id ||
        throw(ArgumentError("$(ctx): TensorElement belongs to $(t.tensor.name) (id=$(t.tensor.tensor_id)), expected $(T.name) (id=$(T.tensor_id))."))
end

# ---------------------------------------------------------------------------
# 1. Pure Tensors & Tensor Element Arithmetic
# ---------------------------------------------------------------------------

"""
    pure_tensor(T::EffectiveTensorProduct, x, y) -> TensorElement

Computes the pure tensor `x ⊗ y = τ(x, y) ∈ T`.
"""
pure_tensor(T::EffectiveTensorProduct, x, y)::TensorElement = T.canonical_map(x, y)

"""
    zero_tensor(T::EffectiveTensorProduct) -> TensorElement
"""
function zero_tensor(T::EffectiveTensorProduct)::TensorElement
    if T.kind == :vector_space
        return TensorElement(T, vector_zero(T.space))
    elseif T.kind == :presented_pid
        R = T.space.ring
        return TensorElement(T, fill(pid_zero(R), T.presentation.num_generators))
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

"""
    tensor_add(t1::TensorElement, t2::TensorElement) -> TensorElement
"""
function tensor_add(t1::TensorElement, t2::TensorElement)::TensorElement
    T = t1.tensor
    _assert_same_tensor(T, t2, "tensor_add")
    if T.kind == :vector_space
        return TensorElement(T, vector_add(T.space, t1.value, t2.value))
    elseif T.kind == :presented_pid
        R = T.space.ring
        return TensorElement(T, [pid_add(R, t1.value[i], t2.value[i]) for i in eachindex(t1.value)])
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

"""
    tensor_neg(t::TensorElement) -> TensorElement
"""
function tensor_neg(t::TensorElement)::TensorElement
    T = t.tensor
    if T.kind == :vector_space
        return TensorElement(T, vector_neg(T.space, t.value))
    elseif T.kind == :presented_pid
        R = T.space.ring
        return TensorElement(T, [pid_neg(R, x) for x in t.value])
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

"""
    tensor_sub(t1::TensorElement, t2::TensorElement) -> TensorElement
"""
tensor_sub(t1::TensorElement, t2::TensorElement)::TensorElement = tensor_add(t1, tensor_neg(t2))

"""
    tensor_scale(r, t::TensorElement) -> TensorElement
"""
function tensor_scale(r, t::TensorElement)::TensorElement
    T = t.tensor
    if T.kind == :vector_space
        rc = coeff_coerce(T.space.scalar_field.coeff_domain, r)
        return TensorElement(T, vector_scale(T.space, rc, t.value))
    elseif T.kind == :presented_pid
        R = T.space.ring
        rc = pid_coerce(R, r)
        return TensorElement(T, [pid_mul(R, rc, x) for x in t.value])
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

"""
    tensor_eq(t1::TensorElement, t2::TensorElement) -> Bool

Decides mathematical equality of two tensor elements in `T`:
- For `:vector_space`: exact vector equality in `T.space`.
- For `:presented_pid`: quotient-module equality `[t1.value] == [t2.value]` in `R^{mn}/im(D)`
  via Phase 4C `presented_mod_equal`.
"""
function tensor_eq(t1::TensorElement, t2::TensorElement)::Bool
    T = t1.tensor
    _assert_same_tensor(T, t2, "tensor_eq")
    if T.kind == :vector_space
        return _p5a_vec_eq(T.space, t1.value, t2.value)
    elseif T.kind == :presented_pid
        return presented_mod_equal(T.decomposition, t1.value, t2.value)
    end
    return false
end

"""
    tensor_iszero(t::TensorElement) -> Bool
"""
tensor_iszero(t::TensorElement)::Bool = tensor_eq(t, zero_tensor(t.tensor))

"""
    tensor_coordinates(t::TensorElement) -> Vector

Returns exact coordinates of `t`:
- For `:vector_space`: coordinates in `T.tensor_basis` (`index(i, j) = (i - 1) * n + j`).
- For `:presented_pid`: defensive copy of the representative vector in `R^{mn}`.
"""
function tensor_coordinates(t::TensorElement)
    T = t.tensor
    if T.kind == :vector_space
        return copy(_p4d_coords_in_basis(T.tensor_basis, t.value))
    elseif T.kind == :presented_pid
        return copy(t.value)
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

"""
    reconstruct_tensor(T::EffectiveTensorProduct, coords::AbstractVector) -> TensorElement
"""
function reconstruct_tensor(T::EffectiveTensorProduct, coords::AbstractVector)::TensorElement
    length(coords) == T.presentation.num_generators ||
        throw(DimensionMismatch("Expected $(T.presentation.num_generators) tensor coordinates, got $(length(coords))."))
    if T.kind == :vector_space
        return TensorElement(T, reconstruct_vector(T.tensor_basis, collect(Any, coords)))
    elseif T.kind == :presented_pid
        R = T.space.ring
        return TensorElement(T, [pid_coerce(R, c) for c in coords])
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

"""
    tensor_from_pure_sum(T::EffectiveTensorProduct, pairs::AbstractVector) -> TensorElement

Constructs `Σ_k x_k ⊗ y_k` from a vector of `(x_k, y_k)` pairs.
"""
function tensor_from_pure_sum(T::EffectiveTensorProduct, pairs::AbstractVector)::TensorElement
    acc = zero_tensor(T)
    for (x, y) in pairs
        acc = tensor_add(acc, pure_tensor(T, x, y))
    end
    return acc
end

# ---------------------------------------------------------------------------
# 2. Coefficient Matrix & Pure-Tensor Decomposability (Vector Spaces Only)
# ---------------------------------------------------------------------------

"""
    tensor_coefficient_matrix(t::TensorElement) -> Matrix

Reshapes the coordinates of `t ∈ M ⊗ N` into an `m × n` matrix `C` where
`C[i, j]` is the coefficient of `e_i ⊗ f_j` (strictly using `index(i, j) = (i - 1) * n + j`).
"""
function tensor_coefficient_matrix(t::TensorElement)
    T = t.tensor
    m = T.presentation.num_left_generators
    n = T.presentation.num_right_generators
    c = tensor_coordinates(t)
    M_mat = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        M_mat[i, j] = c[tensor_pair_index(i, j, n)]
    end
    return M_mat
end

"""
    check_pure_tensor_decomposable(t::TensorElement) -> NamedTuple

For a 2-factor finite-dimensional vector space tensor product `V ⊗_K W`:
determines whether `t` is a pure (decomposable) tensor `x ⊗ y` by computing
the exact rank of its `m × n` coefficient matrix over `K` using GEN4C.
- Zero tensor (rank 0): decomposable (`0 ⊗ 0`).
- Rank 1: decomposable (`x ⊗ y`), with explicit witness factors `(x, y)` verified to satisfy `x ⊗ y == t`.
- Rank >= 2: NOT decomposable as a single pure tensor.
Strictly refuses to apply field matrix rank to non-field PID modules.
"""
function check_pure_tensor_decomposable(t::TensorElement)
    T = t.tensor
    if T.kind != :vector_space
        return (status = :UNSUPPORTED, is_pure = nothing, rank = nothing,
                factors = nothing, reason = "Field coefficient-matrix rank criterion is only valid for vector spaces over fields, not general $(T.kind) modules.")
    end
    d = T.space.scalar_field.coeff_domain
    m = T.presentation.num_left_generators
    n = T.presentation.num_right_generators
    if tensor_iszero(t)
        return (status = :VERIFIED, is_pure = true, rank = 0,
                factors = (vector_zero(T.left_module), vector_zero(T.right_module)),
                reason = "Zero tensor is trivially pure (0 ⊗ 0).")
    end
    C = tensor_coefficient_matrix(t)
    # Compute exact rank via GEN4C linear solver on C (or column independence)
    # Use exact RREF via solve_exact_linear_system(C, zeros) -> rank = n - nullity
    rhs_zero = Any[coeff_zero(d) for _ in 1:m]
    sys = ExactLinearSystem(d, C, rhs_zero, [scalar_unknown("c$(j)", d) for j in 1:n], ScalarConstraint[], Dict{Symbol, Any}())
    sol = solve_exact_linear_system(sys)
    rk = sol.solution_space.rank
    if rk == 1
        # Find first non-zero entry (i0, j0) to extract exact factors
        i0, j0 = 0, 0
        for i in 1:m, j in 1:n
            if !coeff_iszero(d, C[i, j])
                i0, j0 = i, j
                break
            end
        end
        piv_inv = coeff_inv(d, C[i0, j0])
        x_coords = Any[C[i, j0] for i in 1:m]
        y_coords = Any[coeff_mul(d, piv_inv, C[i0, j]) for j in 1:n]
        x_vec = reconstruct_vector(T.left_basis, x_coords)
        y_vec = reconstruct_vector(T.right_basis, y_coords)
        # Independently verify x_vec ⊗ y_vec == t
        reconstructed = pure_tensor(T, x_vec, y_vec)
        tensor_eq(reconstructed, t) || throw(ErrorException("Internal error: rank-1 factor reconstruction failed."))
        return (status = :VERIFIED, is_pure = true, rank = 1,
                factors = (x_vec, y_vec),
                reason = "Coefficient matrix has exact rank 1; decomposed as x ⊗ y and verified.")
    else
        return (status = :VERIFIED, is_pure = false, rank = rk,
                factors = nothing,
                reason = "Coefficient matrix has exact rank $(rk) > 1; cannot be expressed as a single pure tensor.")
    end
end
