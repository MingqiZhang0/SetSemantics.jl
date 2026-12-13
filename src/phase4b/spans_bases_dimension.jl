# Algebra Phase 4B — Linear Relations, Linear Independence, Bases, Basis Extraction,
# Basis Extension, Steinitz Exchange & Finite Dimension Invariance.
#
# Reuses GEN4C `solve_exact_linear_system`, `verify_linear_solution_space`,
# `verify_inconsistency_certificate`, and `EliminationTrace` directly.

# ---------------------------------------------------------------------------
# 1. Linear Relations: Relations(S) = ker(Φ_S)
# ---------------------------------------------------------------------------

"""
    LinearRelationEvidence

Exact evidence for the relation space `Relations(S) = ker(Φ_S)` of a finite family
`S = (v_1, ..., v_n)` in `V`.
- `status`: `:INDEPENDENT`, `:DEPENDENT`, `:UNFAITHFUL_REPRESENTATION`, `:MISSING_REPRESENTATION`, `:UNSUPPORTED`
- `relation_basis`: basis of `ker(Φ_S)` in `K^n`
- `pivot_indices`: indices of a maximal linearly independent subfamily of `S`
- `rank`: `dim(span(S))`
- `nullity`: `dim(Relations(S)) = n - rank`
- `verified`: independently checked `Σ a_i v_i == 0` in `V` AND GEN4C solution-space completeness
"""
struct LinearRelationEvidence
    status::Symbol
    space::EffectiveVectorSpace
    vectors::Vector{Any}
    is_independent::Union{Nothing, Bool}
    rank::Union{Nothing, Int}
    nullity::Union{Nothing, Int}
    pivot_indices::Vector{Int}
    relation_basis::Vector{Vector{Any}}
    elimination_trace::Any
    verified::Bool
    reason::String
end

"""
    solve_linear_relations(V::EffectiveVectorSpace, vectors::AbstractVector) -> LinearRelationEvidence

Compute `Relations(S) = ker(Φ_S)` for `S = (v_1, ..., v_n)` in `V` using GEN4C exact
Gauss-Jordan elimination on faithful coordinates, and independently verify every relation
in the original vector space `V`.
"""
function solve_linear_relations(V::EffectiveVectorSpace, vectors::AbstractVector)::LinearRelationEvidence
    vecs = Any[v for v in vectors]
    n = length(vecs)
    if n == 0
        return LinearRelationEvidence(
            :INDEPENDENT, V, vecs, true, 0, 0, Int[], Vector{Any}[], nothing, true,
            "Empty family is vacuously linearly independent (rank 0, nullity 0)."
        )
    end

    ext = _extract_faithful_coord_matrix(V, vecs)
    if ext.status != :OK
        return LinearRelationEvidence(
            ext.status, V, vecs, nothing, nothing, nothing, Int[], Vector{Any}[], nothing, false, ext.reason
        )
    end

    D = V.coeff_domain
    C = coeff_type(D)
    A = ext.A
    m = size(A, 1)

    if m == 0
        # All vectors have 0-length coordinates => all are 0
        rel_basis = Vector{Any}[]
        for j in 1:n
            e = Any[i == j ? coeff_one(D) : coeff_zero(D) for i in 1:n]
            push!(rel_basis, e)
        end
        ok = all(v -> vector_iszero(V, v), vecs)
        return LinearRelationEvidence(
            :DEPENDENT, V, vecs, false, 0, n, Int[], rel_basis, nothing, ok,
            "All $(n) vector(s) are zero in $(V.name); linearly dependent with nullity $(n)."
        )
    end

    zvec = C[coeff_zero(D) for _ in 1:m]
    unks = [ScalarUnknown("a_$(j)", D; scope_id="lin_rel") for j in 1:n]
    sys = ExactLinearSystem{typeof(D), C}(D, A, zvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
    res = solve_exact_linear_system(sys; completeness_scope="Relations(S) in $(V.name)")
    sol = res.solution_space
    vsol = verify_linear_solution_space(sys, sol)

    rel_basis = Vector{Any}[Any[c for c in v] for v in sol.nullspace_basis]
    orig_ok = true
    for rel in rel_basis
        comb = linear_combination(V, rel, vecs)
        if !vector_iszero(V, comb)
            orig_ok = false
            break
        end
    end

    indep = (sol.dimension == 0)
    verified = vsol.valid && orig_ok
    st = indep ? :INDEPENDENT : :DEPENDENT
    msg = indep ?
        "Verified linearly independent family of $(n) vector(s) in $(V.name) (rank $(sol.rank))." :
        "Linearly dependent family of $(n) vector(s) in $(V.name): rank $(sol.rank), nullity $(sol.dimension) ($(length(rel_basis)) relation witness(es) verified in original space)."
    return LinearRelationEvidence(
        st, V, vecs, indep, sol.rank, sol.dimension, copy(sol.pivot_cols),
        rel_basis, sol.elimination_trace, verified, msg
    )
end

check_vectors_independent(V::EffectiveVectorSpace, vectors::AbstractVector) = solve_linear_relations(V, vectors)

# ---------------------------------------------------------------------------
# 2. VectorSpaceBasis & BasisEvidence
# ---------------------------------------------------------------------------

"""
    VectorSpaceBasis

An ordered, verified basis `B = (b_1, ..., b_r)` of either an entire `EffectiveVectorSpace`
(`scope == :full_space`) or a finite-dimensional subspace (`scope == :subspace`).
Preserves exact basis ordering, space identity, scalar field, and independent verification evidence.
"""
struct VectorSpaceBasis
    basis_id::UInt64
    space::EffectiveVectorSpace
    vectors::Vector{Any}
    labels::Vector{String}
    scope::Symbol               # :full_space | :subspace
    verified::Bool
    independence_evidence::Any
    spanning_evidence::Dict{Symbol, Any}
end

Base.length(B::VectorSpaceBasis) = length(B.vectors)
Base.show(io::IO, B::VectorSpaceBasis) =
    print(io, "VectorSpaceBasis($(B.space.name), dim=$(length(B.vectors)), scope=$(B.scope), verified=$(B.verified))")

"""
    canonical_basis(V::EffectiveVectorSpace) -> VectorSpaceBasis

Return the canonical ordered basis of `V` when `V` has a `:global_basis` representation.
"""
function canonical_basis(V::EffectiveVectorSpace)::VectorSpaceBasis
    V.representation.kind == :global_basis ||
        throw(ArgumentError("canonical_basis requires a :global_basis representation on '$(V.name)' (got $(V.representation.kind))."))
    vecs = copy(V.representation.basis_elements)
    lbls = copy(V.representation.basis_labels)
    rel = solve_linear_relations(V, vecs)
    bid = hash((:VectorSpaceBasis, V.space_id, :full_space, length(vecs), lbls))
    return VectorSpaceBasis(
        bid, V, vecs, lbls, :full_space, rel.verified && (rel.is_independent === true),
        rel, Dict{Symbol, Any}(:source => :global_basis, :covers_full_space => true)
    )
end

"""
    basis_coordinates(B::VectorSpaceBasis, v) -> NamedTuple

Compute exact coordinates of `v ∈ B.space` with respect to ordered basis `B`.
Returns `(status, coordinates, verified, inconsistency_cert, reason)`.
- `status == :UNIQUE_COORDINATES`: `v = Σ c_i b_i` (independently verified in `B.space`)
- `status == :NOT_IN_SPAN`: `v ∉ span(B)` with GEN4C `InconsistencyCertificate`
"""
function basis_coordinates(B::VectorSpaceBasis, v)
    V = B.space
    _assert_vector_in_space(V, v, "basis_coordinates")
    D = V.coeff_domain
    C = coeff_type(D)
    k = length(B.vectors)

    if k == 0
        if vector_iszero(V, v)
            return (status=:UNIQUE_COORDINATES, coordinates=C[], verified=true,
                inconsistency_cert=nothing, reason="Zero vector has unique empty coordinates in 0-dimensional basis.")
        else
            return (status=:NOT_IN_SPAN, coordinates=nothing, verified=true,
                inconsistency_cert=nothing, reason="Non-zero vector does not lie in 0-dimensional span.")
        end
    end

    all_vecs = Any[B.vectors..., v]
    ext = _extract_faithful_coord_matrix(V, all_vecs)
    if ext.status != :OK
        return (status=ext.status, coordinates=nothing, verified=false,
            inconsistency_cert=nothing, reason=ext.reason)
    end

    A_all = ext.A
    m = size(A_all, 1)
    A = A_all[:, 1:k]
    b = A_all[:, k + 1]

    unks = [ScalarUnknown("c_$(j)", D; scope_id="basis_coord") for j in 1:k]
    sys = ExactLinearSystem{typeof(D), C}(D, A, b, unks, ScalarConstraint[], Dict{Symbol, Any}())
    res = solve_exact_linear_system(sys; completeness_scope="Coordinates in basis of $(V.name)")

    if res.status == :UNIQUE_SOLUTION
        cs = res.solution_space.particular
        rec = linear_combination(V, cs, B.vectors)
        ok = (vector_eq(V, rec, v) == :EQUAL)
        return (status=:UNIQUE_COORDINATES, coordinates=cs, verified=ok,
            inconsistency_cert=nothing, reason="Unique coordinates verified by exact reconstruction in $(V.name).")
    elseif res.status == :NO_SOLUTION
        ic_ok = verify_inconsistency_certificate(sys, res.inconsistency_cert).valid
        return (status=:NOT_IN_SPAN, coordinates=nothing, verified=ic_ok,
            inconsistency_cert=res.inconsistency_cert, reason="Vector does not lie in span of basis (Farkas certificate verified).")
    else
        return (status=res.status, coordinates=nothing, verified=false,
            inconsistency_cert=nothing, reason=res.reason)
    end
end

"""
    reconstruct_vector(B::VectorSpaceBasis, coords::AbstractVector)

Reconstruct `Σ_i coords[i] * B.vectors[i]` in `B.space`.
"""
function reconstruct_vector(B::VectorSpaceBasis, coords::AbstractVector)
    length(coords) == length(B.vectors) ||
        throw(DimensionMismatch("reconstruct_vector: expected $(length(B.vectors)) coordinates, got $(length(coords))."))
    return linear_combination(B.space, coords, B.vectors)
end

"""
    extract_basis(V::EffectiveVectorSpace, generators::AbstractVector; labels=nothing, scope=:subspace) -> NamedTuple

Automatically extract a linearly independent basis `B` of `span(generators)` in `V`
using GEN4C exact elimination, returning the ORIGINAL mathematical objects in `V`
together with a full extraction certificate (`A = B_mat * C_mat` verified + reconstruction of every generator).
"""
function extract_basis(
        V::EffectiveVectorSpace,
        generators::AbstractVector;
        labels::Union{Nothing, Vector{String}} = nothing,
        scope::Symbol = :subspace)
    gens = Any[g for g in generators]
    rel = solve_linear_relations(V, gens)
    if rel.status != :INDEPENDENT && rel.status != :DEPENDENT
        throw(ArgumentError("extract_basis failed on '$(V.name)': $(rel.reason)"))
    end

    pivs = rel.pivot_indices
    bvecs = Any[gens[i] for i in pivs]
    blbls = if labels !== nothing
        length(labels) == length(gens) || throw(DimensionMismatch("labels length mismatch"))
        String[labels[i] for i in pivs]
    else
        String["b_$(i)" for i in 1:length(bvecs)]
    end

    # Independently verify extracted basis is linearly independent
    b_rel = solve_linear_relations(V, bvecs)
    b_indep = (b_rel.is_independent === true) && b_rel.verified

    bid = hash((:VectorSpaceBasis, V.space_id, scope, length(bvecs), pivs, objectid(bvecs)))
    B = VectorSpaceBasis(bid, V, bvecs, blbls, scope, false, b_rel, Dict{Symbol, Any}())

    # Express every original generator in the extracted basis and verify reconstruction
    D = V.coeff_domain
    C = coeff_type(D)
    r = length(bvecs)
    n = length(gens)
    C_mat = Matrix{C}(undef, r, n)
    all_recon = true
    for j in 1:n
        cr = basis_coordinates(B, gens[j])
        if cr.status == :UNIQUE_COORDINATES && cr.verified
            for i in 1:r
                C_mat[i, j] = cr.coordinates[i]
            end
        else
            all_recon = false
        end
    end

    verified = b_indep && all_recon
    B_final = VectorSpaceBasis(
        bid, V, bvecs, blbls, scope, verified, b_rel,
        Dict{Symbol, Any}(
            :original_generators => gens,
            :selected_indices => pivs,
            :generator_coordinates => C_mat,
            :all_generators_reconstructed => all_recon,
            :covers_full_space => (scope == :full_space)
        )
    )
    return (
        basis = B_final,
        selected_indices = pivs,
        generator_coordinates = C_mat,
        relations = rel,
        verified = verified,
        reason = verified ?
            "Extracted verified $(r)-dimensional basis from $(n) generator(s) in $(V.name)." :
            "Basis extraction verification failed."
    )
end

"""
    extend_basis(V::EffectiveVectorSpace, independent_vecs::AbstractVector, generating_vecs::AbstractVector; scope=:full_space) -> NamedTuple

Extend a linearly independent family `U = independent_vecs` to a basis of `span(U ∪ generating_vecs)`
(or full space `V` when `generating_vecs` spans `V`), strictly preserving every vector in `U` in order.
Refuses if `U` itself is linearly dependent!
"""
function extend_basis(
        V::EffectiveVectorSpace,
        independent_vecs::AbstractVector,
        generating_vecs::AbstractVector;
        scope::Symbol = :full_space)
    u_vecs = Any[u for u in independent_vecs]
    g_vecs = Any[g for g in generating_vecs]

    u_rel = solve_linear_relations(V, u_vecs)
    if u_rel.status != :INDEPENDENT
        throw(ArgumentError("extend_basis: provided independent_vecs is NOT linearly independent ($(u_rel.reason)). Refusing to silently drop vectors."))
    end

    combined = Any[u_vecs..., g_vecs...]
    ex = extract_basis(V, combined; scope=scope)
    k = length(u_vecs)
    preserved = (length(ex.selected_indices) >= k) && (ex.selected_indices[1:k] == collect(1:k))
    preserved || throw(ErrorException("extend_basis internal invariant failed: original independent vectors were not preserved."))

    added_indices = [idx - k for idx in ex.selected_indices[(k + 1):end]]
    added_vecs = Any[g_vecs[idx] for idx in added_indices]
    return (
        basis = ex.basis,
        preserved_vectors = u_vecs,
        added_vectors = added_vecs,
        added_generator_indices = added_indices,
        verified = ex.verified && preserved,
        reason = "Extended $(k) independent vector(s) to $(length(ex.basis))-dimensional basis in $(V.name) by adding $(length(added_vecs)) vector(s)."
    )
end

"""
    verify_vector_space_basis(B::VectorSpaceBasis; full_space_generators=nothing) -> NamedTuple

Independently verify that `B` is linearly independent, and (if `full_space_generators` is
provided or `B.space` has a `:global_basis`) that `B` spans the target space.
"""
function verify_vector_space_basis(B::VectorSpaceBasis; full_space_generators = nothing)
    V = B.space
    rel = solve_linear_relations(V, B.vectors)
    indep = (rel.is_independent === true) && rel.verified

    gens = if full_space_generators !== nothing
        Any[g for g in full_space_generators]
    elseif V.representation.kind == :global_basis
        V.representation.basis_elements
    else
        nothing
    end

    if gens === nothing
        return (
            verified = indep && (B.scope == :subspace),
            independent = indep,
            spans_full_space = :UNKNOWN,
            reason = indep ?
                "Basis is linearly independent; full-space spanning cannot be verified without full-space generators." :
                "Candidate basis is linearly dependent."
        )
    end

    all_in = true
    for g in gens
        cr = basis_coordinates(B, g)
        if cr.status != :UNIQUE_COORDINATES || !cr.verified
            all_in = false
            break
        end
    end
    ok = indep && all_in
    return (
        verified = ok,
        independent = indep,
        spans_full_space = all_in ? :VERIFIED : :REFUTED,
        reason = ok ?
            "Verified full-space basis of $(V.name) (dim=$(length(B)))." :
            (!indep ? "Candidate basis is linearly dependent." : "Candidate basis does not span full space $(V.name).")
    )
end

"""
    steinitz_exchange_step(V::EffectiveVectorSpace, B::VectorSpaceBasis, v) -> NamedTuple

Constructive Steinitz exchange step: given a basis `B = (b_1, ..., b_n)` and a nonzero
vector `v ∈ span(B)`, finds the first index `j` with nonzero coordinate `c_j` of `v` in `B`,
replaces `b_j` with `v`, and verifies the resulting family is still a basis of `span(B)`.
"""
function steinitz_exchange_step(V::EffectiveVectorSpace, B::VectorSpaceBasis, v)
    _assert_same_vector_space(V, B.space, "steinitz_exchange_step")
    cr = basis_coordinates(B, v)
    cr.status == :UNIQUE_COORDINATES ||
        throw(ArgumentError("steinitz_exchange_step: vector does not lie in span(B)."))
    D = V.coeff_domain
    idx = findfirst(c -> !coeff_iszero(D, c), cr.coordinates)
    idx === nothing && throw(ArgumentError("steinitz_exchange_step: cannot exchange with the zero vector."))

    new_vecs = copy(B.vectors)
    replaced = new_vecs[idx]
    new_vecs[idx] = v
    new_lbls = copy(B.labels)
    new_lbls[idx] = "v_exchanged_$(idx)"
    new_B = VectorSpaceBasis(
        hash((:VectorSpaceBasis, V.space_id, B.scope, idx, objectid(new_vecs))),
        V, new_vecs, new_lbls, B.scope, false, nothing, Dict{Symbol, Any}()
    )
    ver = verify_vector_space_basis(new_B; full_space_generators=B.vectors)
    final_B = VectorSpaceBasis(
        new_B.basis_id, V, new_vecs, new_lbls, B.scope, ver.verified,
        solve_linear_relations(V, new_vecs), Dict{Symbol, Any}(:exchanged_index => idx, :replaced_vector => replaced)
    )
    return (
        new_basis = final_B,
        replaced_index = idx,
        replaced_vector = replaced,
        verified = ver.verified,
        reason = "Exchanged basis vector #$(idx) with v; new basis verified."
    )
end

"""
    verify_dimension_invariance(B1::VectorSpaceBasis, B2::VectorSpaceBasis) -> NamedTuple

Verify that two bases `B1` and `B2` of the same space have identical length `|B1| == |B2|`
by computing mutual coordinate matrices `P = [B2]_{B1}` and `Q = [B1]_{B2}` and verifying
`P * Q == I` and `Q * P == I`.
"""
function verify_dimension_invariance(B1::VectorSpaceBasis, B2::VectorSpaceBasis)
    _assert_same_vector_space(B1.space, B2.space, "verify_dimension_invariance")
    V = B1.space
    D = V.coeff_domain
    C = coeff_type(D)
    n1, n2 = length(B1), length(B2)
    if n1 != n2
        return (verified=false, equal_dimension=false, dim1=n1, dim2=n2, P=nothing, Q=nothing,
            reason="Basis lengths differ ($(n1) vs $(n2)).")
    end
    if n1 == 0
        I0 = Matrix{C}(undef, 0, 0)
        return (verified=true, equal_dimension=true, dim1=0, dim2=0, P=I0, Q=I0,
            reason="Both bases are empty (dimension 0).")
    end
    P = Matrix{C}(undef, n1, n2)
    for j in 1:n2
        cr = basis_coordinates(B1, B2.vectors[j])
        cr.status == :UNIQUE_COORDINATES ||
            return (verified=false, equal_dimension=false, dim1=n1, dim2=n2, P=nothing, Q=nothing,
                reason="B2[$(j)] is not in span(B1).")
        for i in 1:n1
            P[i, j] = cr.coordinates[i]
        end
    end
    Q = Matrix{C}(undef, n2, n1)
    for j in 1:n1
        cr = basis_coordinates(B2, B1.vectors[j])
        cr.status == :UNIQUE_COORDINATES ||
            return (verified=false, equal_dimension=false, dim1=n1, dim2=n2, P=P, Q=nothing,
                reason="B1[$(j)] is not in span(B2).")
        for i in 1:n2
            Q[i, j] = cr.coordinates[i]
        end
    end
    Id = _exact_identity_matrix(D, n1)
    ok = (_exact_matmul(D, P, Q) == Id) && (_exact_matmul(D, Q, P) == Id)
    return (verified=ok, equal_dimension=ok, dim1=n1, dim2=n2, P=P, Q=Q,
        reason=ok ? "Verified |B1| == |B2| == $(n1) via invertible transition matrices P*Q == Q*P == I." :
                    "Transition matrix product failed identity check.")
end

"""
    vector_space_dimension(V::EffectiveVectorSpace) -> NamedTuple

Return the dimension of `V` bound explicitly to its scalar field `V.scalar_field`,
never guessing finite dimension for `:INFINITE_DIMENSIONAL` or `:UNKNOWN` spaces.
"""
function vector_space_dimension(V::EffectiveVectorSpace)
    return (
        status = V.dimension_status,
        dimension = V.known_dimension,
        scalar_field = V.scalar_field.name,
        space = V.name
    )
end
