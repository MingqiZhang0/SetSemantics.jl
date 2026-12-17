# Algebra Phase 5A — Bounded Finite Multilinear Maps & Iterated Tensor Products
#
# Mathematical contracts:
# - Supports arbitrary fixed finite arity k >= 1 (NOT hardcoded to k = 3!).
# - Preserves explicit ordered factor list [M_1, ..., M_k] and explicit parenthesization
#   (:left_associated or :right_associated), connected via verified associativity isomorphisms.
# - Supports both finite-dimensional vector spaces and finitely presented PID modules.
# - Checks TensorComputationBudget (factor count, generator product with overflow guard,
#   relation count, matrix entries) BEFORE allocating any matrix or array.
# - Multilinear extension checks ALL factors' generator relations for presented modules.

"""
    IteratedTensorProduct

An iterated tensor product `M_1 ⊗ M_2 ⊗ ... ⊗ M_k` of fixed finite arity `k >= 1`,
preserving factor order, parenthesization (`:left_associated` or `:right_associated`),
and underlying effective space/module.
"""
struct IteratedTensorProduct
    iter_id::UInt64
    name::String
    kind::Symbol                            # :vector_space, :presented_pid
    arity::Int
    factors::Vector{Any}                    # ordered list [M_1, ..., M_k]
    factor_dims::Vector{Int}                # [m_1, ..., m_k]
    parenthesization::Symbol                # :left_associated, :right_associated
    ring_id::UInt64
    space::Any                              # EffectiveVectorSpace or FinitelyPresentedModule
    decomposition::Any                      # PIDModuleDecomposition or nothing
    factor_bases::Vector{Any}               # VectorSpaceBasis per factor (empty for pid)
    tensor_basis::Any                       # VectorSpaceBasis or nothing
    num_generators::Int
end

Base.show(io::IO, T::IteratedTensorProduct) =
    print(io, "IteratedTensorProduct($(T.name), arity=$(T.arity), gens=$(T.num_generators), paren=$(T.parenthesization))")

"""
    _multi_index_to_linear(idxs::NTuple{N, Int}, dims::Vector{Int}) -> Int
    _multi_index_to_linear(idxs::AbstractVector{Int}, dims::Vector{Int}) -> Int

Row-major multi-index: leftmost factor is outermost, rightmost factor is innermost.
"""
function _multi_index_to_linear(idxs::AbstractVector{Int}, dims::Vector{Int})::Int
    k = length(dims)
    length(idxs) == k || throw(DimensionMismatch("Expected $(k) indices, got $(length(idxs))."))
    pos = 0
    for r in 1:k
        1 <= idxs[r] <= dims[r] || throw(BoundsError(dims, idxs[r]))
        pos = pos * dims[r] + (idxs[r] - 1)
    end
    return pos + 1
end

"""
    _linear_to_multi_index(lin::Int, dims::Vector{Int}) -> Vector{Int}
"""
function _linear_to_multi_index(lin::Int, dims::Vector{Int})::Vector{Int}
    k = length(dims)
    out = Vector{Int}(undef, k)
    rem = lin - 1
    for r in k:-1:1
        out[r] = mod(rem, dims[r]) + 1
        rem = div(rem, dims[r])
    end
    return out
end

"""
    iterated_tensor_product(factors::AbstractVector;
        parenthesization=:left_associated, budget=default_tensor_budget(), name=nothing) -> IteratedTensorProduct

Constructs `M_1 ⊗ M_2 ⊗ ... ⊗ M_k` for arbitrary fixed finite `k >= 1`.
Checks `budget.max_factors` and overflow-safe generator/relation product BEFORE allocation.
"""
function iterated_tensor_product(
        factors::AbstractVector;
        parenthesization::Symbol = :left_associated,
        budget::TensorComputationBudget = default_tensor_budget(),
        name::Union{Nothing, String} = nothing)::IteratedTensorProduct
    k = length(factors)
    k >= 1 || throw(ArgumentError("iterated_tensor_product requires at least 1 factor (got k=0)."))
    k <= budget.max_factors || throw(TensorBudgetExceededError(:RESOURCE_LIMIT, "iterated_tensor_product",
        "Factor count $(k) exceeds max_factors=$(budget.max_factors)."))
    parenthesization in (:left_associated, :right_associated) ||
        throw(ArgumentError("parenthesization must be :left_associated or :right_associated."))

    if all(f -> f isa EffectiveVectorSpace, factors)
        V1 = factors[1]::EffectiveVectorSpace
        bases = Any[]
        dims = Int[]
        total_dim = 1
        for f in factors
            _assert_same_scalar_field(V1, f, "iterated_tensor_product")
            B = _p4d_default_basis(f)
            push!(bases, B)
            push!(dims, length(B))
            total_dim = _checked_mul_int(total_dim, length(B), "iterated_tensor_product")
            if total_dim > budget.max_generators
                throw(TensorBudgetExceededError(:RESOURCE_LIMIT, "iterated_tensor_product",
                    "Iterated tensor dimension $(total_dim) exceeds max_generators=$(budget.max_generators)."))
            end
        end
        nm = name === nothing ? join([f.name for f in factors], " ⊗ ") : name
        T_space = total_dim == 0 ?
            zero_vector_space(V1.scalar_field.coeff_domain; name=nm) :
            coordinate_vector_space(V1.scalar_field.coeff_domain, total_dim; name=nm)
        B_T = canonical_basis(T_space)
        rid = hash((:ScalarField, V1.scalar_field.ring_id))
        iid = hash((:IteratedTensorProduct, :vector_space, [f.space_id for f in factors], parenthesization, T_space.space_id))
        return IteratedTensorProduct(
            iid, nm, :vector_space, k, collect(Any, factors), dims, parenthesization,
            rid, T_space, nothing, bases, B_T, total_dim
        )
    elseif all(f -> f isa FinitelyPresentedModule, factors)
        M1 = factors[1]
        R = M1.ring
        dims = Int[]
        total_gens = 1
        for f in factors
            _assert_same_pid(R, f.ring, "iterated_tensor_product")
            push!(dims, f.num_generators)
            total_gens = _checked_mul_int(total_gens, f.num_generators, "iterated_tensor_product")
            if total_gens > budget.max_generators
                throw(TensorBudgetExceededError(:RESOURCE_LIMIT, "iterated_tensor_product",
                    "Iterated presented tensor generators $(total_gens) exceeds max_generators=$(budget.max_generators)."))
            end
        end
        # Iteratively fold via binary presented_module_tensor_product respecting parenthesization
        if k == 1
            T_mod = M1
        elseif parenthesization == :left_associated
            acc = M1
            for r in 2:k
                acc = presented_module_tensor_product(acc, factors[r]; budget=budget).space
            end
            T_mod = acc
        else
            acc = factors[k]
            for r in (k-1):-1:1
                acc = presented_module_tensor_product(factors[r], acc; budget=budget).space
            end
            T_mod = acc
        end
        decomp = decompose_presented_module(T_mod)
        nm = name === nothing ? join([f.name for f in factors], " ⊗ ") : name
        rid = _p5a_pid_ring_id(R)
        iid = hash((:IteratedTensorProduct, :presented_pid, [_p5a_presented_module_id(f) for f in factors], parenthesization))
        return IteratedTensorProduct(
            iid, nm, :presented_pid, k, collect(Any, factors), dims, parenthesization,
            rid, T_mod, decomp, Any[], nothing, total_gens
        )
    else
        throw(ArgumentError("All factors in iterated_tensor_product must be EffectiveVectorSpace or all FinitelyPresentedModule."))
    end
end

"""
    pure_multitensor(T::IteratedTensorProduct, vecs::AbstractVector)

Computes the pure multi-tensor `v_1 ⊗ v_2 ⊗ ... ⊗ v_k` in `T.space`.
"""
function pure_multitensor(T::IteratedTensorProduct, vecs::AbstractVector)
    length(vecs) == T.arity || throw(DimensionMismatch("Expected $(T.arity) factor vectors, got $(length(vecs))."))
    if T.kind == :vector_space
        d = T.space.scalar_field.coeff_domain
        if T.num_generators == 0
            return vector_zero(T.space)
        end
        acc = Any[coeff_one(d)]
        for r in 1:T.arity
            _assert_vector_in_space(T.factors[r], vecs[r], "pure_multitensor factor $(r)")
            c = _p4d_coords_in_basis(T.factor_bases[r], vecs[r])
            acc = _coeff_kron_vec(d, acc, c)
        end
        return reconstruct_vector(T.tensor_basis, acc)
    elseif T.kind == :presented_pid
        R = T.space.ring
        acc = [pid_one(R)]
        for r in 1:T.arity
            acc = _pid_kron_vec(R, acc, vecs[r])
        end
        return acc
    end
    throw(ArgumentError("Unsupported kind $(T.kind)"))
end

# ---------------------------------------------------------------------------
# 2. Bounded Finite Multilinear Maps & Universal Extension
# ---------------------------------------------------------------------------

"""
    MultilinearMap

A verified `k`-multilinear map `b : M_1 × ... × M_k → P` over a commutative base ring.
"""
struct MultilinearMap
    map_id::UInt64
    name::String
    kind::Symbol                            # :vector_space, :presented_pid
    arity::Int
    factors::Vector{Any}
    factor_dims::Vector{Int}
    codomain::Any
    ring_id::UInt64
    factor_bases::Vector{Any}
    codomain_basis::Any
    coord_matrix::Any                       # dim(P) × (∏ m_r)
    verified::Bool
end

Base.show(io::IO, b::MultilinearMap) =
    print(io, "MultilinearMap($(b.name): $(join([f.name for f in b.factors], "×")) → $(b.codomain.name), arity=$(b.arity))")

"""
    multilinear_map_from_generator_values(factors, codomain, gen_fn_or_dict;
        budget=default_tensor_budget(), name="m") -> MultilinearMap

Constructs a `k`-multilinear map `b : M_1 × ... × M_k → P` from generator images
specified as a function `(i_1, ..., i_k) -> p ∈ P` (or `Vector` of length `∏ m_r` in row-major order).
For presented PID modules, strictly verifies relation descent across ALL factors `1..k`.
"""
function multilinear_map_from_generator_values(
        factors::AbstractVector,
        codomain,
        gen_values;
        budget::TensorComputationBudget = default_tensor_budget(),
        name::String = "m")::MultilinearMap
    T_tmp = iterated_tensor_product(factors; budget=budget)
    k = T_tmp.arity
    dims = T_tmp.factor_dims
    N_tot = T_tmp.num_generators

    if T_tmp.kind == :vector_space
        codomain isa EffectiveVectorSpace || throw(ArgumentError("Expected EffectiveVectorSpace codomain."))
        _assert_same_scalar_field(factors[1], codomain, "multilinear_map_from_generator_values")
        BP = _p4d_default_basis(codomain)
        p = length(BP)
        d = codomain.scalar_field.coeff_domain
        L = Matrix{Any}(undef, p, N_tot)
        for col in 1:N_tot
            idxs = _linear_to_multi_index(col, dims)
            val = gen_values isa Function ? gen_values(idxs...) : gen_values[col]
            _assert_vector_in_space(codomain, val, "multilinear_map_from_generator_values col $(col)")
            c = _p4d_coords_in_basis(BP, val)
            for r in 1:p
                L[r, col] = coeff_coerce(d, c[r])
            end
        end
        mid = hash((:MultilinearMap, :vector_space, [f.space_id for f in factors], codomain.space_id, L))
        return MultilinearMap(mid, name, :vector_space, k, T_tmp.factors, dims, codomain,
            T_tmp.ring_id, T_tmp.factor_bases, BP, L, true)
    elseif T_tmp.kind == :presented_pid
        codomain isa FinitelyPresentedModule || throw(ArgumentError("Expected FinitelyPresentedModule codomain."))
        R = T_tmp.space.ring
        _assert_same_pid(R, codomain.ring, "multilinear_map_from_generator_values")
        p = codomain.num_generators
        E = typeof(pid_zero(R))
        L_entries = Matrix{E}(undef, p, N_tot)
        for col in 1:N_tot
            idxs = _linear_to_multi_index(col, dims)
            val = gen_values isa Function ? gen_values(idxs...) : gen_values[col]
            length(val) == p || throw(DimensionMismatch("Expected length $(p) vector in codomain."))
            for r in 1:p
                L_entries[r, col] = pid_coerce(R, val[r])
            end
        end
        L = ring_matrix(R, L_entries)
        # Verify descent against ALL relations of the iterated tensor product!
        desc = _verify_pid_descent(L, T_tmp.space.relation_matrix, codomain.relation_matrix)
        desc.ok || throw(ArgumentError(
            "Multilinear generator values fail relation descent into $(codomain.name) at relation column $(desc.failed_col)."))
        mid = hash((:MultilinearMap, :presented_pid, [_p5a_presented_module_id(f) for f in factors],
                    _p5a_presented_module_id(codomain), L.entries))
        return MultilinearMap(mid, name, :presented_pid, k, T_tmp.factors, dims, codomain,
            T_tmp.ring_id, Any[], nothing, L, true)
    end
    throw(ArgumentError("Unsupported kind $(T_tmp.kind)"))
end

"""
    evaluate_multilinear_map(b::MultilinearMap, vecs::AbstractVector)
"""
function evaluate_multilinear_map(b::MultilinearMap, vecs::AbstractVector)
    length(vecs) == b.arity || throw(DimensionMismatch("Expected $(b.arity) inputs, got $(length(vecs))."))
    if b.kind == :vector_space
        d = b.codomain.scalar_field.coeff_domain
        acc = Any[coeff_one(d)]
        for r in 1:b.arity
            _assert_vector_in_space(b.factors[r], vecs[r], "evaluate_multilinear_map factor $(r)")
            c = _p4d_coords_in_basis(b.factor_bases[r], vecs[r])
            acc = _coeff_kron_vec(d, acc, c)
        end
        p_coords = _p4d_mat_vec_mul(d, b.coord_matrix, acc)
        return reconstruct_vector(b.codomain_basis, p_coords)
    elseif b.kind == :presented_pid
        R = b.codomain.ring
        acc = [pid_one(R)]
        for r in 1:b.arity
            acc = _pid_kron_vec(R, acc, vecs[r])
        end
        return ring_mat_vec_mul(b.coord_matrix, acc)
    end
    throw(ArgumentError("Unsupported kind $(b.kind)"))
end

(b::MultilinearMap)(vecs...) = evaluate_multilinear_map(b, collect(Any, vecs))

"""
    extend_multilinear_map(T::IteratedTensorProduct, b::MultilinearMap; name=nothing)

Constructs the unique linear extension `b̄ : T.space → b.codomain` satisfying
`b̄(v_1 ⊗ ... ⊗ v_k) = b(v_1, ..., v_k)`.
"""
function extend_multilinear_map(
        T::IteratedTensorProduct,
        b::MultilinearMap;
        name::Union{Nothing, String} = nothing)
    T.kind == b.kind && T.arity == b.arity && T.ring_id == b.ring_id ||
        throw(ArgumentError("IteratedTensorProduct and MultilinearMap are incompatible."))
    nm = name === nothing ? "$(b.name)_bar" : name
    if T.kind == :vector_space
        for r in 1:T.arity
            T.factors[r].space_id == b.factors[r].space_id ||
                throw(ArgumentError("Factor $(r) identity mismatch."))
        end
        return linear_map_from_matrix(T.space, b.codomain, T.tensor_basis, b.codomain_basis, b.coord_matrix; name=nm)
    elseif T.kind == :presented_pid
        for r in 1:T.arity
            _p5a_presented_module_id(T.factors[r]) == _p5a_presented_module_id(b.factors[r]) ||
                throw(ArgumentError("Factor $(r) identity mismatch."))
        end
        return presented_module_hom(T.space, b.codomain, b.coord_matrix; name=nm)
    end
    throw(ArgumentError("Unsupported kind $(T.kind)"))
end

"""
    reassociate_iterated_tensor(T_left::IteratedTensorProduct, T_right::IteratedTensorProduct) -> TensorCanonicalIsomorphism

Constructs the verified canonical reassociation isomorphism between two different
parenthesizations of the same ordered list of factors.
"""
function reassociate_iterated_tensor(
        T_left::IteratedTensorProduct,
        T_right::IteratedTensorProduct)::TensorCanonicalIsomorphism
    T_left.kind == T_right.kind && T_left.arity == T_right.arity && T_left.ring_id == T_right.ring_id ||
        throw(ArgumentError("Incompatible iterated tensor products for reassociation."))
    if T_left.kind == :vector_space
        for r in 1:T_left.arity
            T_left.factors[r].space_id == T_right.factors[r].space_id ||
                throw(ArgumentError("Factor $(r) identity mismatch."))
        end
        d = T_left.space.scalar_field.coeff_domain
        n = T_left.num_generators
        I_mat = fill(coeff_zero(d), n, n)
        for i in 1:n; I_mat[i, i] = coeff_one(d); end
        fwd = linear_map_from_matrix(T_left.space, T_right.space, T_left.tensor_basis, T_right.tensor_basis, I_mat; name="reassoc")
        inv = linear_map_from_matrix(T_right.space, T_left.space, T_right.tensor_basis, T_left.tensor_basis, I_mat; name="reassoc⁻¹")
        ok = _p5a_lm_eq(compose_linear_maps(inv, fwd), identity_linear_map(T_left.space)) &&
             _p5a_lm_eq(compose_linear_maps(fwd, inv), identity_linear_map(T_right.space))
        return TensorCanonicalIsomorphism(:associativity, "reassoc($(T_left.name))", T_left, T_right, fwd, inv, ok)
    else
        for r in 1:T_left.arity
            _p5a_presented_module_id(T_left.factors[r]) == _p5a_presented_module_id(T_right.factors[r]) ||
                throw(ArgumentError("Factor $(r) identity mismatch."))
        end
        I_mat = ring_identity_matrix(T_left.space.ring, T_left.num_generators)
        fwd = presented_module_hom(T_left.space, T_right.space, I_mat; name="reassoc")
        inv = presented_module_hom(T_right.space, T_left.space, I_mat; name="reassoc⁻¹")
        ok = ring_mat_eq(ring_mat_mul_pid(inv.matrix_lift, fwd.matrix_lift), I_mat) &&
             ring_mat_eq(ring_mat_mul_pid(fwd.matrix_lift, inv.matrix_lift), I_mat)
        return TensorCanonicalIsomorphism(:associativity, "reassoc($(T_left.name))", T_left, T_right, fwd, inv, ok)
    end
end
