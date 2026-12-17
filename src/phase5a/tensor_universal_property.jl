# Algebra Phase 5A — Tensor Universal Property, Descent & Uniqueness
#
# Mathematical contracts:
# - Given T = M ⊗_R N with canonical bilinear map τ : M × N → T and a verified
#   bilinear map b : M × N → P:
#   constructs the UNIQUE R-linear extension b̄ : T → P such that b̄ ∘ τ = b.
# - For vector spaces: b̄ is a genuine Phase 4B `EffectiveLinearMap` on `T.space → P`.
# - For finitely presented PID modules: b̄ carries a matrix lift `L : R^{mn} → R^p`
#   and a verified relation-descent witness `Y` satisfying `L * D = C * Y`.
# - Semantic equality of two tensor linear maps `u, v : T → P` compares their
#   action on all tensor generators in the quotient semantics of `P`, NEVER raw
#   matrix lift equality (different lifts can represent the same homomorphism).
# - Reverse construction: `tensor_linear_map_to_bilinear(T, L)` forms `b_L = L ∘ τ`,
#   establishing the round-trip bijection Hom_R(M ⊗_R N, P) ≅ Bil_R(M, N; P).

"""
    TensorLinearMap

An `R`-linear map `L : T → P` out of a tensor product `T = M ⊗_R N`.
- For `:vector_space`: wraps a genuine Phase 4B `EffectiveLinearMap` (`linear_map`).
- For `:presented_pid`: wraps a lift `RingMatrix{E}` (`matrix_lift`) + descent witness `Y`
  (`L * D = C * Y`) into `codomain::FinitelyPresentedModule{E}`.
"""
struct TensorLinearMap
    map_id::UInt64
    name::String
    kind::Symbol                            # :vector_space, :presented_pid
    domain_tensor::EffectiveTensorProduct
    codomain::Any                           # EffectiveVectorSpace or FinitelyPresentedModule
    codomain_id::UInt64
    ring_id::UInt64
    linear_map::Any                         # EffectiveLinearMap or nothing
    matrix_lift::Any                        # Matrix{Any} (vs) or RingMatrix{E} (pid)
    descent_witness::Any                    # RingMatrix{E} (pid) or nothing
    source_bilinear::Union{Nothing, BilinearModuleMap}
    verified::Bool
end

Base.show(io::IO, f::TensorLinearMap) =
    print(io, "TensorLinearMap($(f.name): $(f.domain_tensor.name) → $(f.codomain.name), kind=$(f.kind))")

"""
    evaluate_tensor_linear_map(L::TensorLinearMap, t::TensorElement)

Evaluates `L(t) ∈ P`.
"""
function evaluate_tensor_linear_map(L::TensorLinearMap, t::TensorElement)
    _assert_same_tensor(L.domain_tensor, t, "evaluate_tensor_linear_map")
    if L.kind == :vector_space
        return L.linear_map(t.value)
    elseif L.kind == :presented_pid
        return ring_mat_vec_mul(L.matrix_lift, t.value)
    end
    throw(ArgumentError("Unsupported TensorLinearMap kind: $(L.kind)"))
end

(L::TensorLinearMap)(t::TensorElement) = evaluate_tensor_linear_map(L, t)

# ---------------------------------------------------------------------------
# 1. Universal Extension: Bil_R(M, N; P) -> Hom_R(M ⊗_R N, P)
# ---------------------------------------------------------------------------

"""
    extend_bilinear_map(T::EffectiveTensorProduct, b::BilinearModuleMap; name=nothing) -> TensorLinearMap

Constructs the unique `R`-linear extension `b̄ : T → P` of a verified bilinear map
`b : M × N → P` satisfying `b̄(x ⊗ y) = b(x, y)`.
Rejects unverified callbacks, mismatched factors, or failed relation descent.
"""
function extend_bilinear_map(
        T::EffectiveTensorProduct,
        b::BilinearModuleMap;
        name::Union{Nothing, String} = nothing)::TensorLinearMap
    # Must be verified (never accept unverified callbacks)
    v_b = verify_bilinear_map(b)
    v_b.verified || throw(ArgumentError("Cannot extend unverified or invalid bilinear map: $(v_b.reason)"))

    T.kind == b.kind || throw(ArgumentError("Kind mismatch: tensor is $(T.kind), bilinear map is $(b.kind)."))
    T.left_id == b.left_id || throw(ArgumentError("Left module identity mismatch between tensor $(T.name) and bilinear map $(b.name)."))
    T.right_id == b.right_id || throw(ArgumentError("Right module identity mismatch between tensor $(T.name) and bilinear map $(b.name)."))
    T.ring_id == b.ring_id || throw(ArgumentError("Base ring identity mismatch between tensor $(T.name) and bilinear map $(b.name)."))

    nm = name === nothing ? "$(b.name)_bar" : name

    if T.kind == :vector_space
        # Evaluate b on T's own left/right bases so even if b was defined on different bases,
        # the extension is strictly aligned with T.tensor_basis!
        m, n = length(T.left_basis), length(T.right_basis)
        images = Any[]
        for i in 1:m, j in 1:n
            push!(images, evaluate_bilinear_map(b, T.left_basis.vectors[i], T.right_basis.vectors[j]))
        end
        lm = linear_map_from_basis_images(T.space, b.codomain, T.tensor_basis, images; name=nm)
        mat = linear_map_matrix(lm; domain_basis=T.tensor_basis).matrix
        mid = hash((:TensorLinearMap, :vector_space, T.tensor_id, b.codomain_id, mat))
        return TensorLinearMap(
            mid, nm, :vector_space, T, b.codomain, b.codomain_id, T.ring_id,
            lm, mat, nothing, b, true
        )
    elseif T.kind == :presented_pid
        L = copy(b.coord_matrix)
        D = T.space.relation_matrix
        C = b.codomain.relation_matrix
        desc = _verify_pid_descent(L, D, C)
        desc.ok || throw(ArgumentError("Bilinear map $(b.name) fails relation descent on $(T.name) at column $(desc.failed_col)."))
        mid = hash((:TensorLinearMap, :presented_pid, T.tensor_id, b.codomain_id, L.entries))
        return TensorLinearMap(
            mid, nm, :presented_pid, T, b.codomain, b.codomain_id, T.ring_id,
            nothing, L, desc.witness_Y, b, true
        )
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

const induce_tensor_linear_map = extend_bilinear_map

"""
    tensor_linear_map_from_lift(T::EffectiveTensorProduct, P::FinitelyPresentedModule{E},
        L::RingMatrix{E}; name="L") -> TensorLinearMap

Constructs a `TensorLinearMap` `T → P` directly from a matrix lift `L : R^{mn} → R^p`,
verifying relation descent `L * D = C * Y`.
"""
function tensor_linear_map_from_lift(
        T::EffectiveTensorProduct,
        P::FinitelyPresentedModule{E},
        L::RingMatrix{E};
        name::String = "L")::TensorLinearMap where {E}
    T.kind == :presented_pid || throw(ArgumentError("tensor_linear_map_from_lift requires a :presented_pid tensor product."))
    _assert_same_pid(T.space.ring, P.ring, "tensor_linear_map_from_lift")
    L.nrows == P.num_generators && L.ncols == T.presentation.num_generators ||
        throw(DimensionMismatch("Lift size $(L.nrows)×$(L.ncols) != $(P.num_generators)×$(T.presentation.num_generators)."))
    desc = _verify_pid_descent(L, T.space.relation_matrix, P.relation_matrix)
    desc.ok || throw(ArgumentError("Matrix lift fails relation descent into $(P.name) at column $(desc.failed_col)."))
    pid_P = _p5a_presented_module_id(P)
    mid = hash((:TensorLinearMap, :presented_pid, T.tensor_id, pid_P, L.entries))
    return TensorLinearMap(
        mid, name, :presented_pid, T, P, pid_P, T.ring_id,
        nothing, copy(L), desc.witness_Y, nothing, true
    )
end

# ---------------------------------------------------------------------------
# 2. Reverse Construction: Hom_R(M ⊗_R N, P) -> Bil_R(M, N; P)
# ---------------------------------------------------------------------------

"""
    tensor_linear_map_to_bilinear(T::EffectiveTensorProduct, L::TensorLinearMap; name=nothing) -> BilinearModuleMap

Constructs the bilinear map `b_L = L ∘ τ : M × N → P` from a `TensorLinearMap` `L : T → P`.
"""
function tensor_linear_map_to_bilinear(
        T::EffectiveTensorProduct,
        L::TensorLinearMap;
        name::Union{Nothing, String} = nothing)::BilinearModuleMap
    L.domain_tensor.tensor_id == T.tensor_id ||
        throw(ArgumentError("TensorLinearMap domain does not match T."))
    nm = name === nothing ? "$(L.name)∘τ" : name
    if T.kind == :vector_space
        m, n = length(T.left_basis), length(T.right_basis)
        gen_vals = Matrix{Any}(undef, m, n)
        for i in 1:m, j in 1:n
            t_ij = pure_tensor(T, T.left_basis.vectors[i], T.right_basis.vectors[j])
            gen_vals[i, j] = evaluate_tensor_linear_map(L, t_ij)
        end
        return bilinear_map_from_generator_values(T.left_module, T.right_module, L.codomain, gen_vals;
            left_basis=T.left_basis, right_basis=T.right_basis, name=nm)
    elseif T.kind == :presented_pid
        R = T.space.ring
        m, n = T.left_module.num_generators, T.right_module.num_generators
        gen_vals = Matrix{Vector{typeof(pid_zero(R))}}(undef, m, n)
        for i in 1:m, j in 1:n
            e_i = [idx == i ? pid_one(R) : pid_zero(R) for idx in 1:m]
            f_j = [idx == j ? pid_one(R) : pid_zero(R) for idx in 1:n]
            t_ij = pure_tensor(T, e_i, f_j)
            gen_vals[i, j] = evaluate_tensor_linear_map(L, t_ij)
        end
        return bilinear_map_from_generator_values(T.left_module, T.right_module, L.codomain, gen_vals; name=nm)
    end
    throw(ArgumentError("Unsupported tensor kind: $(T.kind)"))
end

# ---------------------------------------------------------------------------
# 3. Independent Verification & Semantic Equality (Uniqueness)
# ---------------------------------------------------------------------------

"""
    compare_tensor_linear_maps(u::TensorLinearMap, v::TensorLinearMap) -> Bool

Decides semantic equality `u == v` as `R`-module homomorphisms `T → P` by
comparing `u(e_i ⊗ f_j) == v(e_i ⊗ f_j)` in `P` for all tensor generators.
For presented modules, uses quotient-module equality `presented_mod_equal`
(so two different matrix lifts representing the same homomorphism compare equal!).
"""
function compare_tensor_linear_maps(u::TensorLinearMap, v::TensorLinearMap)::Bool
    u.domain_tensor.tensor_id == v.domain_tensor.tensor_id || return false
    u.codomain_id == v.codomain_id || return false
    T = u.domain_tensor
    if T.kind == :vector_space
        m, n = length(T.left_basis), length(T.right_basis)
        for i in 1:m, j in 1:n
            t_ij = pure_tensor(T, T.left_basis.vectors[i], T.right_basis.vectors[j])
            if !_p5a_vec_eq(u.codomain, evaluate_tensor_linear_map(u, t_ij), evaluate_tensor_linear_map(v, t_ij))
                return false
            end
        end
        return true
    elseif T.kind == :presented_pid
        R = T.space.ring
        decomp_P = decompose_presented_module(u.codomain)
        m, n = T.left_module.num_generators, T.right_module.num_generators
        for i in 1:m, j in 1:n
            e_i = [idx == i ? pid_one(R) : pid_zero(R) for idx in 1:m]
            f_j = [idx == j ? pid_one(R) : pid_zero(R) for idx in 1:n]
            t_ij = pure_tensor(T, e_i, f_j)
            if !presented_mod_equal(decomp_P, evaluate_tensor_linear_map(u, t_ij), evaluate_tensor_linear_map(v, t_ij))
                return false
            end
        end
        return true
    end
    return false
end

"""
    verify_tensor_factorization(T::EffectiveTensorProduct, b::BilinearModuleMap, b_bar::TensorLinearMap) -> TensorVerificationResult

Independently verifies that `b_bar ∘ τ = b` on all generators and that `b_bar`
satisfies relation descent (for presented modules).
"""
function verify_tensor_factorization(
        T::EffectiveTensorProduct,
        b::BilinearModuleMap,
        b_bar::TensorLinearMap)::TensorVerificationResult
    checks = Dict{Symbol, Bool}()
    checks[:domain_match] = (b_bar.domain_tensor.tensor_id == T.tensor_id)
    checks[:codomain_match] = (b_bar.codomain_id == b.codomain_id)
    checks[:ring_match] = (b_bar.ring_id == T.ring_id == b.ring_id)

    if !all(values(checks))
        return TensorVerificationResult(false, :FAILED, :EXACT_COMPUTATIONAL, checks,
            "Endpoint or ring mismatch in tensor factorization.", nothing)
    end

    if T.kind == :vector_space
        m, n = length(T.left_basis), length(T.right_basis)
        gen_ok = true
        for i in 1:m, j in 1:n
            lhs = evaluate_tensor_linear_map(b_bar, pure_tensor(T, T.left_basis.vectors[i], T.right_basis.vectors[j]))
            rhs = evaluate_bilinear_map(b, T.left_basis.vectors[i], T.right_basis.vectors[j])
            if !_p5a_vec_eq(b.codomain, lhs, rhs)
                gen_ok = false
                break
            end
        end
        checks[:generator_factorization] = gen_ok
        ok = all(values(checks))
        return TensorVerificationResult(ok, ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
            ok ? "Verified b̄ ∘ τ = b on all tensor basis generators." : "Factorization failed on basis generators.", nothing)
    elseif T.kind == :presented_pid
        R = T.space.ring
        decomp_P = decompose_presented_module(b.codomain)
        m, n = T.left_module.num_generators, T.right_module.num_generators
        gen_ok = true
        for i in 1:m, j in 1:n
            e_i = [idx == i ? pid_one(R) : pid_zero(R) for idx in 1:m]
            f_j = [idx == j ? pid_one(R) : pid_zero(R) for idx in 1:n]
            lhs = evaluate_tensor_linear_map(b_bar, pure_tensor(T, e_i, f_j))
            rhs = evaluate_bilinear_map(b, e_i, f_j)
            if !presented_mod_equal(decomp_P, lhs, rhs)
                gen_ok = false
                break
            end
        end
        checks[:generator_factorization] = gen_ok
        LD = ring_mat_mul_pid(b_bar.matrix_lift, T.space.relation_matrix)
        desc_ok = (b_bar.descent_witness !== nothing) &&
                  ring_mat_eq(LD, ring_mat_mul_pid(b.codomain.relation_matrix, b_bar.descent_witness))
        checks[:relation_descent] = desc_ok
        ok = all(values(checks))
        return TensorVerificationResult(ok, ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
            ok ? "Verified b̄ ∘ τ = b and relation descent LD = CY." : "Presented factorization or descent failed.", nothing)
    end
    return TensorVerificationResult(false, :UNSUPPORTED, :UNVERIFIED, checks, "Unsupported kind.", nothing)
end

const verify_tensor_universal_extension = verify_tensor_factorization

"""
    verify_tensor_extension_uniqueness(T::EffectiveTensorProduct, u::TensorLinearMap, v::TensorLinearMap) -> TensorVerificationResult

Verifies that if `u, v : T → P` agree on all pure tensor generators `e_i ⊗ f_j`,
then `u == v` as `R`-module homomorphisms.
"""
function verify_tensor_extension_uniqueness(
        T::EffectiveTensorProduct,
        u::TensorLinearMap,
        v::TensorLinearMap)::TensorVerificationResult
    checks = Dict{Symbol, Bool}()
    checks[:u_domain] = (u.domain_tensor.tensor_id == T.tensor_id)
    checks[:v_domain] = (v.domain_tensor.tensor_id == T.tensor_id)
    checks[:same_codomain] = (u.codomain_id == v.codomain_id)
    checks[:semantic_equal] = compare_tensor_linear_maps(u, v)
    ok = all(values(checks))
    return TensorVerificationResult(ok, ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
        ok ? "Verified uniqueness: u and v agree on all tensor generators and are semantically equal." :
             "Uniqueness check failed: u and v differ.", nothing)
end
