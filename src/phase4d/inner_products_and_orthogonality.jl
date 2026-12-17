# Algebra Phase 4D — Inner Products, Orthogonality, Orthogonal Complements,
# Exact Gram-Schmidt Orthogonalization & Orthogonal Projections
#
# Mathematical contracts:
# - An InnerProductSpace is strictly distinguished from a general BilinearPairing
#   or SesquilinearForm: it requires verified Hermitian/symmetric structure AND
#   verified positive-definiteness over an ordered/positive-semantics domain
#   (exact Sylvester criterion over RationalDomain; numerical Cholesky with explicit
#   tolerance over Float64/ComplexF64). Finite fields and unordered domains are
#   strictly rejected for real inner products.
# - Orthogonal complements distinguish left vs. right orthogonal complements for
#   general forms. For symmetric/Hermitian nondegenerate forms, dim U + dim U^perp = dim V,
#   but V = U ⊕ U^perp is ONLY declared when U ∩ U^perp = {0} (nondegenerate restriction).
# - Exact Gram-Schmidt orthogonalization NEVER silently casts to Float64 or fabricates
#   square roots (e.g. √2 ∉ ℚ). Orthonormalization explicitly checks for square-root
#   support and returns :UNSUPPORTED_NO_SQRT when unavailable.
# - Orthogonal projection P_U = C (C† G C)^{-1} C† G is constructed ONLY when C† G C
#   is invertible, and independently verifies P_U^2 = P_U, im(P_U) = U, ker(P_U) = U^perp,
#   and P_U† G = G P_U. Never silently substitutes a pseudoinverse on degenerate U.

# ---------------------------------------------------------------------------
# 1. InnerProductSpace Qualification
# ---------------------------------------------------------------------------

"""
    InnerProductSpace

A verified inner product space `(V, h)` with positive-definiteness evidence and
optional bridge to GEN4D `InnerProductRealization`.
"""
struct InnerProductSpace
    name::String
    space::EffectiveVectorSpace
    form::SesquilinearForm
    is_exact::Bool
    is_positive_definite::Bool
    verification_method::Symbol       # :exact_sylvester, :numerical_cholesky, :rejected
    gen4d_realization::Union{Nothing, InnerProductRealization}
    reason::String
end

Base.show(io::IO, ips::InnerProductSpace) =
    print(io, "InnerProductSpace($(ips.name), pd=$(ips.is_positive_definite), method=$(ips.verification_method))")

"""
    qualify_inner_product_space(h::SesquilinearForm; name=nothing, tol=1e-12) -> NamedTuple

Qualifies `h : V × V → K` as a genuine inner product space.
- Rejects non-same-space or non-Hermitian forms.
- Over `RationalDomain`: verifies exact positive-definiteness via GEN4D `inner_product_realization`
  (exact Sylvester criterion).
- Over finite fields or domains without positive-definiteness semantics: returns
  `status = :UNSUPPORTED_DOMAIN` (never falsely claims positive-definiteness!).
"""
function qualify_inner_product_space(
        h::SesquilinearForm;
        name::Union{Nothing, String} = nothing,
        tol::Float64 = 1e-12)
    nm = name === nothing ? "IPS($(h.left_space.name), $(h.name))" : name
    props = inspect_sesquilinear_properties(h)
    if !props.is_same_space || !props.is_hermitian
        return (status=:REJECTED_NOT_HERMITIAN, inner_product_space=nothing,
            reason="Inner product requires a Hermitian form on a single space V × V.")
    end
    d = h.field
    if d isa RationalDomain
        n = size(h.gram, 1)
        G_rat = Matrix{Rational{BigInt}}([coeff_coerce(d, h.gram[i, j]) for i in 1:n, j in 1:n])
        ipr = inner_product_realization(h.left_space.name, G_rat; domain=d, tol=tol)
        if ipr.is_positive_definite
            ips = InnerProductSpace(nm, h.left_space, h, true, true, ipr.verification_method, ipr, ipr.reason)
            return (status=:VERIFIED_INNER_PRODUCT, inner_product_space=ips, reason=ipr.reason)
        else
            return (status=:REJECTED_NOT_POSITIVE_DEFINITE, inner_product_space=nothing, reason=ipr.reason)
        end
    end
    return (status=:UNSUPPORTED_DOMAIN, inner_product_space=nothing,
        reason="Domain $(coeff_domain_name(d)) does not have verified ordered positive-definiteness semantics for inner products.")
end

qualify_inner_product_space(B::BilinearPairing; name=nothing, tol=1e-12) =
    qualify_inner_product_space(as_sesquilinear(B); name=name, tol=tol)

# ---------------------------------------------------------------------------
# 2. Orthogonality & Orthogonal Complements
# ---------------------------------------------------------------------------

"""
    are_orthogonal(h::SesquilinearForm, v, w) -> Bool
"""
are_orthogonal(h::SesquilinearForm, v, w)::Bool =
    coeff_iszero(h.field, evaluate_sesquilinear(h, v, w))

are_orthogonal(B::BilinearPairing, v, w)::Bool =
    coeff_iszero(B.field, evaluate_bilinear(B, v, w))

"""
    subspaces_orthogonal(h::SesquilinearForm, U::VectorSubspace, W::VectorSubspace) -> Bool
"""
function subspaces_orthogonal(h::SesquilinearForm, U::VectorSubspace, W::VectorSubspace)::Bool
    for u in U.basis.vectors, w in W.basis.vectors
        are_orthogonal(h, u, w) || return false
    end
    return true
end

subspaces_orthogonal(B::BilinearPairing, U::VectorSubspace, W::VectorSubspace)::Bool =
    subspaces_orthogonal(as_sesquilinear(B), U, W)

"""
    right_orthogonal_complement(h::SesquilinearForm, U::VectorSubspace) -> NamedTuple

Computes `U^{⊥_R} = {w ∈ W : h(u, w) = 0 ∀u ∈ U}` via exact nullspace of `C_U† G`,
independently verifying orthogonality and (when `h` is on a single space `V`)
checking whether `U ∩ U^⊥ = {0}` so `V = U ⊕ U^⊥` holds.
"""
function right_orthogonal_complement(h::SesquilinearForm, U::VectorSubspace)
    U.ambient.space_id == h.left_space.space_id ||
        throw(ArgumentError("Subspace U does not belong to h.left_space."))
    d = h.field
    k = subspace_dimension(U)
    m = length(h.left_basis)
    n = length(h.right_basis)

    # C_U is m × k; condition h(u_i, w) = 0 is (C_U† G) [w] = 0
    C_U = Matrix{Any}(undef, m, k)
    for j in 1:k
        cj = _p4d_coords_in_basis(h.left_basis, U.basis.vectors[j])
        for i in 1:m
            C_U[i, j] = cj[i]
        end
    end
    CU_dag = involution_transpose(h.involution, C_U)
    M = _p4d_mat_mul(d, CU_dag, h.gram)
    ns = _p4d_nullspace_basis(d, M)
    perp_vecs = Any[_p4d_reconstruct_in_basis(h.right_basis, c) for c in ns]
    U_perp = span_subspace(h.right_space, perp_vecs; name="($(U.name))⊥")

    # Independent verification: h(u, w) = 0 for all basis pairs
    ok = U_perp.verified && subspaces_orthogonal(h, U, U_perp)

    # Direct sum check (only meaningful on same space)
    inter_dim = nothing
    is_direct_sum = false
    if h.is_same_space
        inter = intersect_subspaces(U, U_perp)
        inter_dim = subspace_dimension(inter)
        is_direct_sum = (inter_dim == 0) && (subspace_dimension(U) + subspace_dimension(U_perp) == n)
    end
    return (
        complement = U_perp,
        dimension = subspace_dimension(U_perp),
        intersection_dim = inter_dim,
        is_orthogonal_direct_sum = is_direct_sum,
        verified = ok,
        reason = ok ? (is_direct_sum ?
            "Verified U⊥ (dim=$(subspace_dimension(U_perp))) with V = U ⊕ U⊥." :
            "Verified U⊥ (dim=$(subspace_dimension(U_perp))); V ≠ U ⊕ U⊥ (intersection dim=$(inter_dim)).") :
            "Orthogonal complement verification failed."
    )
end

"""
    left_orthogonal_complement(h::SesquilinearForm, W::VectorSubspace) -> NamedTuple

Computes `W^{⊥_L} = {v ∈ V : h(v, w) = 0 ∀w ∈ W}` via exact nullspace of `(G C_W)†`.
"""
function left_orthogonal_complement(h::SesquilinearForm, W::VectorSubspace)
    W.ambient.space_id == h.right_space.space_id ||
        throw(ArgumentError("Subspace W does not belong to h.right_space."))
    d = h.field
    k = subspace_dimension(W)
    n = length(h.right_basis)

    C_W = Matrix{Any}(undef, n, k)
    for j in 1:k
        cj = _p4d_coords_in_basis(h.right_basis, W.basis.vectors[j])
        for i in 1:n
            C_W[i, j] = cj[i]
        end
    end
    # h(v, w_j) = σ(v)^T (G C_W) = 0  <=>  (G C_W)† v = 0
    GCW = _p4d_mat_mul(d, h.gram, C_W)
    M = involution_transpose(h.involution, GCW)
    ns = _p4d_nullspace_basis(d, M)
    perp_vecs = Any[_p4d_reconstruct_in_basis(h.left_basis, c) for c in ns]
    W_perp = span_subspace(h.left_space, perp_vecs; name="⊥($(W.name))")
    ok = W_perp.verified && subspaces_orthogonal(h, W_perp, W)
    return (complement=W_perp, dimension=subspace_dimension(W_perp), verified=ok)
end

orthogonal_complement(h::SesquilinearForm, U::VectorSubspace) = right_orthogonal_complement(h, U)
orthogonal_complement(B::BilinearPairing, U::VectorSubspace) = right_orthogonal_complement(as_sesquilinear(B), U)
left_orthogonal_complement(B::BilinearPairing, W::VectorSubspace) = left_orthogonal_complement(as_sesquilinear(B), W)
right_orthogonal_complement(B::BilinearPairing, U::VectorSubspace) = right_orthogonal_complement(as_sesquilinear(B), U)

# ---------------------------------------------------------------------------
# 3. Exact Gram-Schmidt Orthogonalization (No Silent Field Extension!)
# ---------------------------------------------------------------------------

"""
    gram_schmidt_orthogonalize(h::SesquilinearForm, vectors::AbstractVector) -> NamedTuple

Performs exact Gram-Schmidt orthogonalization:
    u_k = v_k - Σ_{i < k} (h(u_i, v_k) / h(u_i, u_i)) · u_i
- Skips linearly dependent / zero vectors cleanly.
- Fails cleanly with `status = :ISOTROPIC_ENCOUNTERED` if a nonzero intermediate
  vector `u_k` has `h(u_k, u_k) == 0` (cannot divide by 0 in indefinite/finite forms).
- Independently verifies pairwise orthogonality `h(u_i, u_j) = 0` (`i ≠ j`) and
  exact span equality `span(u) == span(v)`.
- NEVER normalizes by taking square roots or converting to Float64.
"""
function gram_schmidt_orthogonalize(h::SesquilinearForm, vectors::AbstractVector)
    props = inspect_sesquilinear_properties(h)
    props.is_hermitian || return (status=:NOT_HERMITIAN, orthogonal_vectors=Any[], verified=false,
        reason="Gram-Schmidt requires a Hermitian/symmetric form.")
    V = h.left_space
    d = h.field
    u_list = Any[]
    u_norms_sq = Any[]

    for (idx, v) in enumerate(vectors)
        _assert_vector_in_space(V, v, "gram_schmidt_orthogonalize")
        w = v
        for i in eachindex(u_list)
            num = evaluate_sesquilinear(h, u_list[i], w)
            if !coeff_iszero(d, num)
                coeff = coeff_mul(d, num, coeff_inv(d, u_norms_sq[i]))
                w = vector_add(V, w, vector_neg(V, vector_scale(V, coeff, u_list[i])))
            end
        end
        if vector_iszero(V, w)
            continue
        end
        norm_sq = evaluate_sesquilinear(h, w, w)
        if coeff_iszero(d, norm_sq)
            return (status=:ISOTROPIC_ENCOUNTERED, orthogonal_vectors=u_list, isotropic_vector=w,
                verified=false,
                reason="Encountered nonzero isotropic vector at input index $(idx): h(u, u) = 0.")
        end
        push!(u_list, w)
        push!(u_norms_sq, norm_sq)
    end

    # Independent verification: pairwise orthogonality + span equality
    ok = true
    for i in eachindex(u_list), j in (i+1):length(u_list)
        if !are_orthogonal(h, u_list[i], u_list[j])
            ok = false; break
        end
    end
    span_in = span_subspace(V, Any[v for v in vectors]; name="GS_in")
    span_out = span_subspace(V, u_list; name="GS_out")
    eq1 = is_subspace_of(span_in, span_out)
    eq2 = is_subspace_of(span_out, span_in)
    ok = ok && (eq1.is_subspace === true) && (eq2.is_subspace === true)
    return (
        status = ok ? :VERIFIED : :FAILED,
        orthogonal_vectors = u_list,
        squared_norms = u_norms_sq,
        verified = ok,
        reason = ok ? "Verified exact Gram-Schmidt orthogonal basis ($(length(u_list)) vectors) with identical span." :
                      "Gram-Schmidt verification failed."
    )
end

gram_schmidt_orthogonalize(B::BilinearPairing, vectors::AbstractVector) =
    gram_schmidt_orthogonalize(as_sesquilinear(B), vectors)

"""
    orthonormalize(h::SesquilinearForm, vectors::AbstractVector) -> NamedTuple

Attempts exact orthonormalization. If `h(u_i, u_i)` is not a perfect square in the
coefficient domain (e.g. `2` in `ℚ`), strictly refuses to fabricate `√2` or cast to
`Float64` and returns `status = :UNSUPPORTED_NO_SQRT` along with the exact orthogonal basis.
"""
function orthonormalize(h::SesquilinearForm, vectors::AbstractVector)
    gs = gram_schmidt_orthogonalize(h, vectors)
    gs.status == :VERIFIED || return gs
    d = h.field
    V = h.left_space
    if !(d isa RationalDomain)
        return (status=:UNSUPPORTED_NO_SQRT, orthogonal_vectors=gs.orthogonal_vectors,
            orthonormal_vectors=nothing, verified=false,
            reason="Exact square root / normalization is not supported on domain $(coeff_domain_name(d)).")
    end
    on_vecs = Any[]
    for (u, nsq) in zip(gs.orthogonal_vectors, gs.squared_norms)
        r = coeff_coerce(d, nsq)
        if r <= 0
            return (status=:NOT_POSITIVE_NORM, orthogonal_vectors=gs.orthogonal_vectors,
                orthonormal_vectors=nothing, verified=false,
                reason="Cannot normalize vector with non-positive squared norm $(r).")
        end
        sn = isqrt(numerator(r))
        sd = isqrt(denominator(r))
        if sn * sn != numerator(r) || sd * sd != denominator(r)
            return (status=:UNSUPPORTED_NO_SQRT, orthogonal_vectors=gs.orthogonal_vectors,
                orthonormal_vectors=nothing, verified=false,
                reason="Squared norm $(r) is not a perfect square in ℚ; refusing to fabricate √($(r)) or cast to Float64.")
        end
        inv_norm = Rational{BigInt}(sd, sn)
        push!(on_vecs, vector_scale(V, inv_norm, u))
    end
    # Verify orthonormality h(e_i, e_j) = δ_{ij}
    ok = true
    o = coeff_one(d)
    z = coeff_zero(d)
    for i in eachindex(on_vecs), j in eachindex(on_vecs)
        val = evaluate_sesquilinear(h, on_vecs[i], on_vecs[j])
        if !coeff_equal(d, val, i == j ? o : z)
            ok = false; break
        end
    end
    return (status=ok ? :VERIFIED : :FAILED, orthogonal_vectors=gs.orthogonal_vectors,
        orthonormal_vectors=on_vecs, verified=ok,
        reason=ok ? "Verified exact orthonormal basis over ℚ." : "Orthonormalization check failed.")
end

orthonormalize(B::BilinearPairing, vectors::AbstractVector) =
    orthonormalize(as_sesquilinear(B), vectors)

# ---------------------------------------------------------------------------
# 4. Orthogonal Projection P_U = C (C† G C)^{-1} C† G
# ---------------------------------------------------------------------------

"""
    orthogonal_projection(h::SesquilinearForm, U::VectorSubspace; name=nothing) -> NamedTuple

Constructs the orthogonal projection `P_U : V → V` onto `U` with respect to a
Hermitian/symmetric form `h`:
    P_U = C (C† G C)^{-1} C† G
where columns of `C` are the coordinates of `U`'s basis in `h.left_basis`.
- If `C† G C` is singular (degenerate restriction `h|_U`), returns `status = :DEGENERATE_RESTRICTION`
  (NEVER substitutes a pseudoinverse).
- Independently verifies `P_U^2 = P_U`, `im(P_U) = U`, `ker(P_U) = U⊥`, and `P_U† G = G P_U`.
"""
function orthogonal_projection(
        h::SesquilinearForm,
        U::VectorSubspace;
        name::Union{Nothing, String} = nothing)
    props = inspect_sesquilinear_properties(h)
    props.is_hermitian || return (status=:NOT_HERMITIAN, projection=nothing, matrix=nothing,
        verified=false, reason="Orthogonal projection requires a Hermitian/symmetric form.")
    U.ambient.space_id == h.left_space.space_id ||
        throw(ArgumentError("Subspace U does not belong to h.left_space."))

    V = h.left_space
    B = h.left_basis
    d = h.field
    n = length(B)
    k = subspace_dimension(U)
    nm = name === nothing ? "P_$(U.name)" : name

    # Special cases: k == 0 (zero projection) or n == 0
    if k == 0
        P_mat = Matrix{Any}([coeff_zero(d) for _ in 1:n, _ in 1:n])
        lmap = effective_linear_map(V, V, v -> V.underlying_module.zero;
            name=nm, qualification=:algebraic_derivation)
        return (status=:VERIFIED, projection=lmap, matrix=P_mat, verified=true,
            reason="Zero subspace projection P_0 = 0 verified.")
    end

    C = Matrix{Any}(undef, n, k)
    for j in 1:k
        cj = _p4d_coords_in_basis(B, U.basis.vectors[j])
        for i in 1:n
            C[i, j] = cj[i]
        end
    end
    Cd = involution_transpose(h.involution, C)
    CdG = _p4d_mat_mul(d, Cd, h.gram)
    G_U = _p4d_mat_mul(d, CdG, C)
    inv_GU = _p4d_mat_inv(d, G_U)
    if !inv_GU.invertible
        return (status=:DEGENERATE_RESTRICTION, projection=nothing, matrix=nothing,
            restricted_gram=G_U, verified=false,
            reason="Restriction of form $(h.name) to $(U.name) is degenerate (C†GC singular); orthogonal projection does not exist.")
    end

    P_mat = _p4d_mat_mul(d, _p4d_mat_mul(d, C, inv_GU.inverse), CdG)
    apply_fn = v -> begin
        vc = _p4d_coords_in_basis(B, v)
        _p4d_reconstruct_in_basis(B, _p4d_mat_vec_mul(d, P_mat, vc))
    end
    lmap = effective_linear_map(V, V, apply_fn; name=nm, qualification=:algebraic_derivation)

    # Independent verification:
    # 1. P^2 = P
    P2_ok = _p4d_mat_equal(d, _p4d_mat_mul(d, P_mat, P_mat), P_mat)
    # 2. P† G = G P
    PdG = _p4d_mat_mul(d, involution_transpose(h.involution, P_mat), h.gram)
    GP = _p4d_mat_mul(d, h.gram, P_mat)
    sa_ok = _p4d_mat_equal(d, PdG, GP)
    # 3. im(P) = U
    im_vecs = Any[lmap(ej) for ej in B.vectors]
    im_sub = span_subspace(V, im_vecs; name="im($(nm))")
    im_ok = (is_subspace_of(im_sub, U).is_subspace === true) && (is_subspace_of(U, im_sub).is_subspace === true)
    # 4. ker(P) = U⊥
    perp = orthogonal_complement(h, U).complement
    ker_ok = all(w -> vector_iszero(V, lmap(w)), perp.basis.vectors) &&
             (n - _p4d_matrix_rank(d, P_mat) == subspace_dimension(perp))

    ok = P2_ok && sa_ok && im_ok && ker_ok
    return (
        status = ok ? :VERIFIED : :FAILED,
        projection = lmap,
        matrix = P_mat,
        restricted_gram = G_U,
        idempotent = P2_ok,
        self_adjoint = sa_ok,
        image_equals_U = im_ok,
        kernel_equals_Uperp = ker_ok,
        verified = ok,
        reason = ok ? "Verified orthogonal projection: P²=P, im(P)=U, ker(P)=U⊥, P†G=GP." :
                      "Orthogonal projection verification failed."
    )
end

orthogonal_projection(B::BilinearPairing, U::VectorSubspace; name=nothing) =
    orthogonal_projection(as_sesquilinear(B), U; name=name)
