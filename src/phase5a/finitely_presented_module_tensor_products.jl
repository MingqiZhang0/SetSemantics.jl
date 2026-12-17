# Algebra Phase 5A — Finitely Presented PID Module Tensor Products
#
# Mathematical contracts:
# - Given two finitely presented modules over a shared EffectiveEuclideanDomain R:
#       M = R^m / im(A),   A ∈ Mat_{m × a}(R)
#       N = R^n / im(B),   B ∈ Mat_{n × b}(R)
#   constructs the tensor product presentation:
#       M ⊗_R N ≅ R^{mn} / im(D)
#   where D = [A ⊗ I_n   I_m ⊗ B] ∈ Mat_{mn × (an + mb)}(R)
#   in explicit coordinate order index(i, j) = (i - 1) * n + j.
# - The first an columns encode (Au) ⊗ f_j = 0; the last mb columns encode e_i ⊗ (Bv) = 0.
# - Calls Phase 4C `smith_normal_form(D)`, `finitely_presented_module(D)`, and
#   `decompose_presented_module` to obtain the exact invariant-factor decomposition
#   (free part + torsion part) while preserving the original presentation, canonical
#   bilinear map τ([x], [y]) = [x ⊗ y], and bidirectional coordinate transforms.
# - Independently verifiable via `verify_presented_tensor_product(T)`.

"""
    presented_module_tensor_product(M::FinitelyPresentedModule{E}, N::FinitelyPresentedModule{E};
        budget=default_tensor_budget(), name=nothing) -> EffectiveTensorProduct

Constructs `M ⊗_R N ≅ R^{mn} / im([A ⊗ I_n   I_m ⊗ B])` over the shared
`EffectiveEuclideanDomain{E}`, computes its Smith Normal Form and invariant-factor
decomposition via Phase 4C, and binds the canonical bilinear map `τ([x], [y]) = [x ⊗ y]`.
"""
function presented_module_tensor_product(
        M::FinitelyPresentedModule{E},
        N::FinitelyPresentedModule{E};
        budget::TensorComputationBudget = default_tensor_budget(),
        name::Union{Nothing, String} = nothing)::EffectiveTensorProduct where {E}
    _assert_same_pid(M.ring, N.ring, "presented_module_tensor_product")
    R = M.ring
    m, a = M.relation_matrix.nrows, M.relation_matrix.ncols
    n, b = N.relation_matrix.nrows, N.relation_matrix.ncols

    _checked_tensor_budget(budget, m, n, a, b; task="presented_module_tensor_product")
    mn = m * n

    I_n = ring_identity_matrix(R, n)
    I_m = ring_identity_matrix(R, m)
    D_left = _pid_kron_mat(M.relation_matrix, I_n)    # mn × (a*n)
    D_right = _pid_kron_mat(I_m, N.relation_matrix)   # mn × (m*b)
    D = _pid_hcat(D_left, D_right)                    # mn × (a*n + m*b)

    tname = name === nothing ? "($(M.name) ⊗ $(N.name))" : name
    T_mod = finitely_presented_module(D; name=tname)
    decomp = decompose_presented_module(T_mod)

    labels = String[]
    for i in 1:m, j in 1:n
        push!(labels, "e_$(i)⊗f_$(j)")
    end

    mid_M = _p5a_presented_module_id(M)
    mid_N = _p5a_presented_module_id(N)
    rid = _p5a_pid_ring_id(R)
    tid = hash((:EffectiveTensorProduct, :presented_pid, mid_M, mid_N, rid, D.entries, TENSOR_COORD_ORDER_DEFAULT))

    pres = TensorProductPresentation(m, n, mn, D.ncols, TENSOR_COORD_ORDER_DEFAULT, copy(D), a * n, m * b, labels)
    ev = TensorProductEvidence(
        hash((:TensorEvidence, tid)),
        :presented_pid_tensor,
        :EXACT_COMPUTATIONAL,
        mid_M, mid_N, rid,
        TENSOR_COORD_ORDER_DEFAULT, mn, D.ncols,
        hash(D.entries),
        T_mod.snf.status == :VERIFIED,
        "Finitely presented PID module tensor product R^$(mn)/im(D) via SNF."
    )

    T_ref = Ref{EffectiveTensorProduct}()
    eval_pure = (x, y) -> begin
        length(x) == m || throw(DimensionMismatch("Left representative length $(length(x)) != $(m)."))
        length(y) == n || throw(DimensionMismatch("Right representative length $(length(y)) != $(n)."))
        xy = _pid_kron_vec(R, x, y)
        return TensorElement(T_ref[], xy)
    end
    cmap = PureTensorMap(tid, :presented_pid, TENSOR_COORD_ORDER_DEFAULT, eval_pure)

    T = EffectiveTensorProduct(
        tid, tname, :presented_pid,
        M, N, mid_M, mid_N, rid,
        T_mod, decomp,
        nothing, nothing, nothing,
        cmap, pres, ev
    )
    T_ref[] = T
    return T
end

"""
    verify_presented_tensor_product(T::EffectiveTensorProduct) -> TensorVerificationResult

Independently re-verifies a `:presented_pid` tensor product:
1. Recomputes `D_expected = [A ⊗ I_n   I_m ⊗ B]` from `T.left_module` and `T.right_module`
   and checks `D_expected == T.space.relation_matrix == T.presentation.relation_matrix`.
2. Re-verifies the Smith Normal Form via Phase 4C `verify_smith_normal_form`.
3. Re-verifies the module decomposition via Phase 4C `verify_module_decomposition`.
4. Verifies representative independence of `τ([x], [y]) = [x ⊗ y]` by checking that
   `(A * u_k) ⊗ f_j ∈ im(D)` and `e_i ⊗ (B * v_l) ∈ im(D)` for all relation columns.
"""
function verify_presented_tensor_product(T::EffectiveTensorProduct)::TensorVerificationResult
    checks = Dict{Symbol, Bool}()
    if T.kind != :presented_pid
        return TensorVerificationResult(false, :UNSUPPORTED, :UNVERIFIED, checks,
            "verify_presented_tensor_product only applies to :presented_pid tensor products.", nothing)
    end
    M = T.left_module
    N = T.right_module
    R = M.ring
    m, n = M.num_generators, N.num_generators

    checks[:left_id] = (T.left_id == _p5a_presented_module_id(M))
    checks[:right_id] = (T.right_id == _p5a_presented_module_id(N))
    checks[:ring_id] = (T.ring_id == _p5a_pid_ring_id(R))

    I_n = ring_identity_matrix(R, n)
    I_m = ring_identity_matrix(R, m)
    D_exp = _pid_hcat(_pid_kron_mat(M.relation_matrix, I_n), _pid_kron_mat(I_m, N.relation_matrix))
    checks[:relation_matrix_matches] = ring_mat_eq(D_exp, T.space.relation_matrix) &&
                                       ring_mat_eq(D_exp, T.presentation.relation_matrix)
    checks[:evidence_hash_matches] = (T.evidence.relation_matrix_hash == hash(D_exp.entries))

    snf_v = verify_smith_normal_form(T.space.snf)
    checks[:snf_verified] = snf_v.verified

    decomp_v = verify_module_decomposition(T.decomposition)
    checks[:decomposition_verified] = decomp_v.verified

    # Representative independence check: every (Au_k) ⊗ f_j and e_i ⊗ (Bv_l) is 0 in T
    rep_ok = true
    zero_t = zero_tensor(T)
    for k in 1:M.relation_matrix.ncols
        col_A = [M.relation_matrix.entries[i, k] for i in 1:m]
        for j in 1:n
            f_j = [idx == j ? pid_one(R) : pid_zero(R) for idx in 1:n]
            if !tensor_eq(pure_tensor(T, col_A, f_j), zero_t)
                rep_ok = false
                break
            end
        end
        rep_ok || break
    end
    if rep_ok
        for l in 1:N.relation_matrix.ncols
            col_B = [N.relation_matrix.entries[j, l] for j in 1:n]
            for i in 1:m
                e_i = [idx == i ? pid_one(R) : pid_zero(R) for idx in 1:m]
                if !tensor_eq(pure_tensor(T, e_i, col_B), zero_t)
                    rep_ok = false
                    break
                end
            end
            rep_ok || break
        end
    end
    checks[:representative_independence] = rep_ok

    ok = all(values(checks))
    return TensorVerificationResult(ok, ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
        ok ? "Presented PID tensor product independently verified (D, SNF, decomposition, representative independence)." :
             "Presented PID tensor product verification failed.", nothing)
end

"""
    tensor_product(M, N; kwargs...) -> EffectiveTensorProduct

Unified entry point dispatching strictly by mathematical structure:
- `(EffectiveVectorSpace, EffectiveVectorSpace)` -> `vector_space_tensor_product`
- `(FinitelyPresentedModule, FinitelyPresentedModule)` -> `presented_module_tensor_product`
"""
tensor_product(V::EffectiveVectorSpace, W::EffectiveVectorSpace; kwargs...) =
    vector_space_tensor_product(V, W; kwargs...)
tensor_product(M::FinitelyPresentedModule{E}, N::FinitelyPresentedModule{E}; kwargs...) where {E} =
    presented_module_tensor_product(M, N; kwargs...)
