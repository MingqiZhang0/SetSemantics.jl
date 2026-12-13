# Algebra Phase 4B — Linear Maps, Kernels, Images, Rank-Nullity & First Isomorphism,
# Basis Changes (General Non-Square & Operator Similarity), Invariant Subspaces,
# Restrictions, Quotient Operators, Projections, Spectral Bridge, Symbolic Generic Rank
# & Approximate Numerical Rank.
#
# Reuses:
# - Phase 4A `EffectiveModuleHom`
# - GEN4C `solve_exact_linear_system`, `verify_linear_solution_space`, `verify_inconsistency_certificate`
# - GEN4D `BasisTransformation`, `check_invariant_subspace`, `compute_spectrum`

const VALID_LINEAR_MAP_QUALIFICATIONS = (
    :matrix_defined,
    :basis_extension,
    :algebraic_derivation,
    :verified_finite,
    :user_declared_with_assumption,
    :unverified_callback,
)

# ---------------------------------------------------------------------------
# 1. EffectiveLinearMap
# ---------------------------------------------------------------------------

"""
    EffectiveLinearMap

A `K`-linear map `T : V → W` between `EffectiveVectorSpace`s over the same verified field `K`,
wrapping a Phase 4A `EffectiveModuleHom` with explicit linearity qualification.
Unverified arbitrary callbacks (`:unverified_callback`) are refused for certified matrix,
kernel, image, and rank operations.
"""
struct EffectiveLinearMap
    name::String
    domain::EffectiveVectorSpace
    codomain::EffectiveVectorSpace
    hom::EffectiveModuleHom
    qualification::Symbol
    assumptions::Vector{String}
end

Base.show(io::IO, T::EffectiveLinearMap) =
    print(io, "EffectiveLinearMap($(T.name): $(T.domain.name) → $(T.codomain.name), qual=$(T.qualification))")

function (T::EffectiveLinearMap)(v)
    _assert_vector_in_space(T.domain, v, "apply $(T.name)")
    out = T.hom.apply_fn(v)
    _assert_vector_in_space(T.codomain, out, "output of $(T.name)")
    return out
end

function _assert_certified_linear_map(T::EffectiveLinearMap, ctx::String)
    T.qualification != :unverified_callback ||
        throw(ArgumentError("$(ctx): '$(T.name)' is an :unverified_callback; linearity is not established."))
    return nothing
end

"""
    effective_linear_map(V, W, fn; name="T", qualification=:unverified_callback, assumptions=String[]) -> EffectiveLinearMap

Construct a linear map `T : V → W` wrapping a Phase 4A `EffectiveModuleHom`.
"""
function effective_linear_map(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        fn::Function;
        name::String = "T",
        qualification::Symbol = :unverified_callback,
        assumptions::Vector{String} = String[])::EffectiveLinearMap
    _assert_same_scalar_field(V, W, "effective_linear_map")
    qualification in VALID_LINEAR_MAP_QUALIFICATIONS ||
        throw(ArgumentError("Invalid qualification $(repr(qualification))."))
    hom_qual = qualification == :basis_extension ? :free_extension :
               (qualification == :verified_finite ? :verified_finite :
               (qualification in VALID_HOM_QUALIFICATIONS ? qualification : :algebraic_derivation))
    hom = effective_module_hom(V.underlying_module, W.underlying_module, fn;
        name=name, qualification=hom_qual, verify=false)
    return EffectiveLinearMap(name, V, W, hom, qualification, copy(assumptions))
end

"""
    linear_map_from_basis_images(V, W, B, images; name="T_ext") -> EffectiveLinearMap

Construct the unique linear map `T : V → W` satisfying `T(b_i) = images[i]` for a
full-space basis `B` of `V`.
"""
function linear_map_from_basis_images(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        B::VectorSpaceBasis,
        images::AbstractVector;
        name::String = "T_ext")::EffectiveLinearMap
    _assert_same_vector_space(V, B.space, "linear_map_from_basis_images")
    _assert_same_scalar_field(V, W, "linear_map_from_basis_images")
    B.scope == :full_space ||
        throw(ArgumentError("linear_map_from_basis_images requires a :full_space basis of '$(V.name)'."))
    imgs = Any[img for img in images]
    length(imgs) == length(B) ||
        throw(DimensionMismatch("Expected $(length(B)) image vectors, got $(length(imgs))."))
    for img in imgs
        _assert_vector_in_space(W, img, "linear_map_from_basis_images")
    end
    fn = v -> begin
        cr = basis_coordinates(B, v)
        cr.status == :UNIQUE_COORDINATES || throw(ArgumentError("Could not decompose vector in basis of '$(V.name)'."))
        linear_combination(W, cr.coordinates, imgs)
    end
    return effective_linear_map(V, W, fn; name=name, qualification=:basis_extension)
end

"""
    linear_map_from_matrix(V, W, B_dom, B_cod, A; name="T_mat") -> EffectiveLinearMap

Construct the linear map `T : V → W` whose matrix in `(B_dom, B_cod)` (column convention) is `A`.
"""
function linear_map_from_matrix(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        B_dom::VectorSpaceBasis,
        B_cod::VectorSpaceBasis,
        A::AbstractMatrix;
        name::String = "T_mat")::EffectiveLinearMap
    _assert_same_vector_space(V, B_dom.space, "linear_map_from_matrix domain")
    _assert_same_vector_space(W, B_cod.space, "linear_map_from_matrix codomain")
    _assert_same_scalar_field(V, W, "linear_map_from_matrix")
    m, n = size(A)
    (m == length(B_cod) && n == length(B_dom)) ||
        throw(DimensionMismatch("Matrix size $(size(A)) does not match codomain dim $(length(B_cod)) × domain dim $(length(B_dom))."))
    D = V.coeff_domain
    C = coeff_type(D)
    Ae = Matrix{C}([coeff_coerce(D, A[i, j]) for i in 1:m, j in 1:n])
    imgs = Any[reconstruct_vector(B_cod, Ae[:, j]) for j in 1:n]
    T = linear_map_from_basis_images(V, W, B_dom, imgs; name=name)
    return EffectiveLinearMap(name, V, W, T.hom, :matrix_defined, String[])
end

identity_linear_map(V::EffectiveVectorSpace; name::String = "id_$(V.name)") =
    effective_linear_map(V, V, v -> v; name=name, qualification=:algebraic_derivation)

zero_linear_map(V::EffectiveVectorSpace, W::EffectiveVectorSpace; name::String = "0_$(V.name)_to_$(W.name)") =
    effective_linear_map(V, W, _ -> vector_zero(W); name=name, qualification=:algebraic_derivation)

function compose_linear_maps(S::EffectiveLinearMap, T::EffectiveLinearMap; name::Union{Nothing, String} = nothing)::EffectiveLinearMap
    _assert_same_vector_space(T.codomain, S.domain, "compose_linear_maps")
    _assert_certified_linear_map(S, "compose_linear_maps S")
    _assert_certified_linear_map(T, "compose_linear_maps T")
    nm = name === nothing ? "($(S.name) ∘ $(T.name))" : name
    return effective_linear_map(T.domain, S.codomain, v -> S(T(v)); name=nm, qualification=:algebraic_derivation)
end

function add_linear_maps(T1::EffectiveLinearMap, T2::EffectiveLinearMap; name::Union{Nothing, String} = nothing)::EffectiveLinearMap
    _assert_same_vector_space(T1.domain, T2.domain, "add_linear_maps domain")
    _assert_same_vector_space(T1.codomain, T2.codomain, "add_linear_maps codomain")
    _assert_certified_linear_map(T1, "add_linear_maps T1")
    _assert_certified_linear_map(T2, "add_linear_maps T2")
    nm = name === nothing ? "($(T1.name) + $(T2.name))" : name
    return effective_linear_map(T1.domain, T1.codomain, v -> vector_add(T1.codomain, T1(v), T2(v));
        name=nm, qualification=:algebraic_derivation)
end

function scale_linear_map(a, T::EffectiveLinearMap; name::Union{Nothing, String} = nothing)::EffectiveLinearMap
    _assert_certified_linear_map(T, "scale_linear_map")
    ac = coeff_coerce(T.domain.coeff_domain, a)
    nm = name === nothing ? "($(a)·$(T.name))" : name
    return effective_linear_map(T.domain, T.codomain, v -> vector_scale(T.codomain, ac, T(v));
        name=nm, qualification=:algebraic_derivation)
end

"""
    linear_maps_equal(T1::EffectiveLinearMap, T2::EffectiveLinearMap; basis=nothing) -> Bool

Decide `T1 == T2` on a finite-dimensional domain by checking equality on every vector
of a full-space basis (never by random sampling!).
"""
function linear_maps_equal(T1::EffectiveLinearMap, T2::EffectiveLinearMap; basis::Union{Nothing, VectorSpaceBasis} = nothing)::Bool
    _assert_same_vector_space(T1.domain, T2.domain, "linear_maps_equal domain")
    _assert_same_vector_space(T1.codomain, T2.codomain, "linear_maps_equal codomain")
    _assert_certified_linear_map(T1, "linear_maps_equal T1")
    _assert_certified_linear_map(T2, "linear_maps_equal T2")
    B = basis === nothing ? canonical_basis(T1.domain) : basis
    B.scope == :full_space || throw(ArgumentError("linear_maps_equal requires a :full_space basis."))
    for b in B.vectors
        vector_eq(T1.codomain, T1(b), T2(b)) == :EQUAL || return false
    end
    return true
end

"""
    quotient_projection_map(Q::QuotientVectorSpace; name=nothing) -> EffectiveLinearMap

Canonical surjective linear projection `q : V → V/U`, `v ↦ [v]`.
"""
function quotient_projection_map(Q::QuotientVectorSpace; name::Union{Nothing, String} = nothing)::EffectiveLinearMap
    nm = name === nothing ? "q_$(Q.name)" : name
    return effective_linear_map(Q.ambient, Q.quotient_space, v -> quotient_coset(Q, v);
        name=nm, qualification=:algebraic_derivation)
end

"""
    induce_quotient_linear_map(Q::QuotientVectorSpace, T::EffectiveLinearMap; name=nothing) -> EffectiveLinearMap

Given `Q = V/U` and `T : V → W`, verify `U ⊆ ker(T)` (refusing otherwise!) and construct
the induced linear map `T̄ : V/U → W`, `T̄([v]) = T(v)`.
"""
function induce_quotient_linear_map(
        Q::QuotientVectorSpace,
        T::EffectiveLinearMap;
        name::Union{Nothing, String} = nothing)::EffectiveLinearMap
    _assert_same_vector_space(Q.ambient, T.domain, "induce_quotient_linear_map")
    _assert_certified_linear_map(T, "induce_quotient_linear_map")
    for u in Q.subspace.basis.vectors
        vector_iszero(T.codomain, T(u)) ||
            throw(ArgumentError("induce_quotient_linear_map: subspace '$(Q.subspace.name)' is NOT contained in ker($(T.name))."))
    end
    nm = name === nothing ? "induced($(T.name))" : name
    return effective_linear_map(Q.quotient_space, T.codomain, qv -> T(qv.representative);
        name=nm, qualification=:algebraic_derivation)
end

# ---------------------------------------------------------------------------
# 2. Automatic Matrix Representation in Chosen Bases
# ---------------------------------------------------------------------------

"""
    linear_map_matrix(T::EffectiveLinearMap; domain_basis=nothing, codomain_basis=nothing, convention=:column_coordinate) -> NamedTuple

Compute the exact matrix `[T]_{C←B}` of `T : V → W` with respect to ordered bases
`B` of `V` and `C` of `W` (defaulting to `canonical_basis`).
"""
function linear_map_matrix(
        T::EffectiveLinearMap;
        domain_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        codomain_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        convention::Symbol = :column_coordinate)
    _assert_certified_linear_map(T, "linear_map_matrix")
    (convention == :column_coordinate || convention == :operator_row_equation) ||
        throw(ArgumentError("Unsupported convention $(repr(convention)); use :column_coordinate or :operator_row_equation."))
    B = domain_basis === nothing ? canonical_basis(T.domain) : domain_basis
    C_b = codomain_basis === nothing ? canonical_basis(T.codomain) : codomain_basis
    _assert_same_vector_space(T.domain, B.space, "linear_map_matrix domain_basis")
    _assert_same_vector_space(T.codomain, C_b.space, "linear_map_matrix codomain_basis")

    D = T.domain.coeff_domain
    CT = coeff_type(D)
    m = length(C_b)
    n = length(B)
    A = Matrix{CT}(undef, m, n)
    ok = true
    for j in 1:n
        img = T(B.vectors[j])
        cr = basis_coordinates(C_b, img)
        if cr.status == :UNIQUE_COORDINATES && cr.verified
            for i in 1:m
                A[i, j] = cr.coordinates[i]
            end
        else
            ok = false
            throw(ArgumentError("linear_map_matrix: image of basis vector #$(j) could not be expressed in codomain basis."))
        end
    end
    M_out = convention == :column_coordinate ? A : Matrix{CT}(transpose(A))
    return (matrix=M_out, domain_basis=B, codomain_basis=C_b, convention=convention, verified=ok)
end

# ---------------------------------------------------------------------------
# 3. Kernel, Image, Rank, Nullity, Linear Equations & Rank-Nullity / 1st Iso
# ---------------------------------------------------------------------------

"""
    kernel_space(T::EffectiveLinearMap; basis=nothing) -> VectorSubspace

Compute the COMPLETE kernel `ker(T) = {v ∈ V : T(v) = 0}` using GEN4C exact Gauss-Jordan
elimination, reconstructing actual kernel basis vectors in `V` and verifying `T(k_i) = 0`,
independence, and completeness (`nullity == n - rank`).
"""
function kernel_space(T::EffectiveLinearMap; basis::Union{Nothing, VectorSpaceBasis} = nothing)::VectorSubspace
    _assert_certified_linear_map(T, "kernel_space")
    B = basis === nothing ? canonical_basis(T.domain) : basis
    images = Any[T(b) for b in B.vectors]
    rel = solve_linear_relations(T.codomain, images)
    (rel.status == :INDEPENDENT || rel.status == :DEPENDENT) ||
        throw(ArgumentError("kernel_space failed: $(rel.reason)"))
    ker_vecs = Any[reconstruct_vector(B, rvec) for rvec in rel.relation_basis]
    K_sub = span_subspace(T.domain, ker_vecs; name="ker($(T.name))")
    all_zero = all(k -> vector_iszero(T.codomain, T(k)), K_sub.basis.vectors)
    complete = (length(K_sub.basis) == length(B) - rel.rank)
    return VectorSubspace(K_sub.name, K_sub.subspace_id, T.domain, K_sub.basis, K_sub.generators,
        K_sub.verified && all_zero && complete && rel.verified)
end

"""
    image_space(T::EffectiveLinearMap; basis=nothing) -> VectorSubspace

Compute `im(T) = span{T(b) : b ∈ B} ≤ W` via `span_subspace`.
"""
function image_space(T::EffectiveLinearMap; basis::Union{Nothing, VectorSpaceBasis} = nothing)::VectorSubspace
    _assert_certified_linear_map(T, "image_space")
    B = basis === nothing ? canonical_basis(T.domain) : basis
    images = Any[T(b) for b in B.vectors]
    return span_subspace(T.codomain, images; name="im($(T.name))")
end

linear_map_rank(T::EffectiveLinearMap)::Int = subspace_dimension(image_space(T))
linear_map_nullity(T::EffectiveLinearMap)::Int = subspace_dimension(kernel_space(T))

"""
    solve_linear_map_equation(T::EffectiveLinearMap, rhs) -> NamedTuple

Solve `T(v) = rhs` in `V` using GEN4C exact Gauss-Jordan elimination:
- If consistent: returns particular solution `v0 ∈ V` (verified `T(v0) == rhs`) + complete `kernel_space(T)`.
- If inconsistent: returns `:NO_SOLUTION` with verified GEN4C `InconsistencyCertificate`.
"""
function solve_linear_map_equation(T::EffectiveLinearMap, rhs)
    _assert_certified_linear_map(T, "solve_linear_map_equation")
    _assert_vector_in_space(T.codomain, rhs, "solve_linear_map_equation rhs")
    B_dom = canonical_basis(T.domain)
    B_cod = canonical_basis(T.codomain)
    mat_res = linear_map_matrix(T; domain_basis=B_dom, codomain_basis=B_cod)
    rhs_cr = basis_coordinates(B_cod, rhs)
    rhs_cr.status == :UNIQUE_COORDINATES ||
        throw(ArgumentError("solve_linear_map_equation: rhs could not be decomposed in codomain basis."))

    D = T.domain.coeff_domain
    C = coeff_type(D)
    A = mat_res.matrix
    b = rhs_cr.coordinates
    n = length(B_dom)
    unks = [ScalarUnknown("x_$(j)", D; scope_id="lin_eq") for j in 1:n]
    sys = ExactLinearSystem{typeof(D), C}(D, A, b, unks, ScalarConstraint[], Dict{Symbol, Any}())
    res = solve_exact_linear_system(sys; completeness_scope="Solve $(T.name)(v) = rhs")

    if res.status == :UNIQUE_SOLUTION || res.status == :PARAMETRIZED_ALL_SOLUTIONS
        sol = res.solution_space
        vsol = verify_linear_solution_space(sys, sol)
        v0 = reconstruct_vector(B_dom, sol.particular)
        ker_vecs = Any[reconstruct_vector(B_dom, kv) for kv in sol.nullspace_basis]
        K_sub = span_subspace(T.domain, ker_vecs; name="ker($(T.name))")
        v0_ok = (vector_eq(T.codomain, T(v0), rhs) == :EQUAL)
        ker_ok = all(k -> vector_iszero(T.codomain, T(k)), K_sub.basis.vectors)
        return (
            status = res.status,
            particular = v0,
            kernel = K_sub,
            inconsistency_cert = nothing,
            verified = vsol.valid && v0_ok && ker_ok,
            reason = "Solved $(T.name)(v) = rhs; particular solution and kernel verified in original spaces."
        )
    elseif res.status == :NO_SOLUTION
        ic_ok = verify_inconsistency_certificate(sys, res.inconsistency_cert).valid
        return (
            status = :NO_SOLUTION,
            particular = nothing,
            kernel = nothing,
            inconsistency_cert = res.inconsistency_cert,
            verified = ic_ok,
            reason = "Equation $(T.name)(v) = rhs has NO solution (Farkas inconsistency certificate verified)."
        )
    else
        return (
            status = res.status, particular = nothing, kernel = nothing,
            inconsistency_cert = nothing, verified = false, reason = res.reason
        )
    end
end

"""
    verify_rank_nullity_and_first_isomorphism(T::EffectiveLinearMap) -> NamedTuple

Complete longitudinal construction for `T : V → W`:
`T → ker(T) → im(T) → Q = V/ker(T) → T̄ : V/ker(T) ≅ im(T)`
with explicit inverse `T̄⁻¹`, verifying well-definedness, linearity, injectivity,
surjectivity, and `dim(V) == rank(T) + nullity(T)`.
"""
function verify_rank_nullity_and_first_isomorphism(T::EffectiveLinearMap)
    _assert_certified_linear_map(T, "verify_rank_nullity_and_first_isomorphism")
    V = T.domain
    W = T.codomain
    B_V = canonical_basis(V)
    K = kernel_space(T; basis=B_V)
    I = image_space(T; basis=B_V)
    Q = quotient_vector_space(V, K; name="($(V.name) / ker($(T.name)))")
    T_bar = induce_quotient_linear_map(Q, T; name="T̄($(T.name))")

    # Verify T̄ maps Q's basis bijectively onto a basis of im(T)
    B_Q = canonical_basis(Q.quotient_space)
    q_imgs = Any[T_bar(b) for b in B_Q.vectors]
    img_from_Q = span_subspace(W, q_imgs; name="im(T̄)")
    surj_ok = subspaces_equal(img_from_Q, I).equal
    inj_rel = solve_linear_relations(W, q_imgs)
    inj_ok = (inj_rel.is_independent === true) && inj_rel.verified

    # Construct explicit inverse T̄⁻¹ on im(T) (using basis q_imgs)
    B_im_Q = extract_basis(W, q_imgs; scope=:subspace).basis
    inv_fn = w -> begin
        cr = basis_coordinates(B_im_Q, w)
        cr.status == :UNIQUE_COORDINATES || throw(ArgumentError("Element not in im(T)."))
        reconstruct_vector(B_Q, cr.coordinates)
    end
    roundtrip_Q = all(b -> quotient_eq(Q, inv_fn(T_bar(b)), b) == :EQUAL, B_Q.vectors)
    roundtrip_I = all(y -> vector_eq(W, T_bar(inv_fn(y)), y) == :EQUAL, B_im_Q.vectors)

    dim_V = length(B_V)
    rk = subspace_dimension(I)
    nul = subspace_dimension(K)
    rn_eq = (dim_V == rk + nul) && (quotient_dimension(Q) == rk)
    ok = K.verified && I.verified && Q.verified && surj_ok && inj_ok && roundtrip_Q && roundtrip_I && rn_eq
    return (
        verified = ok,
        kernel = K,
        image = I,
        quotient = Q,
        induced_map = T_bar,
        inverse_on_image = inv_fn,
        dim_domain = dim_V,
        rank = rk,
        nullity = nul,
        dim_quotient = quotient_dimension(Q),
        rank_nullity_holds = rn_eq,
        isomorphism_verified = surj_ok && inj_ok && roundtrip_Q && roundtrip_I,
        reason = ok ?
            "Verified V/ker(T) ≅ im(T) and dim(V) = $(dim_V) = $(rk) + $(nul) = rank(T) + nullity(T)." :
            "Rank-nullity / first isomorphism verification failed."
    )
end

# ---------------------------------------------------------------------------
# 4. Change of Basis (General Non-Square & Operator Similarity)
# ---------------------------------------------------------------------------

"""
    change_of_basis_matrix(B_old::VectorSpaceBasis, B_new::VectorSpaceBasis) -> NamedTuple

Compute the change-of-basis matrix `P = [B_new]_{B_old}` (columns are coordinates of
`B_new` in `B_old`, so `[v]_{B_old} = P * [v]_{B_new}` and `[v]_{B_new} = P⁻¹ * [v]_{B_old}`),
together with `P_inv = [B_old]_{B_new}` and verification `P * P_inv == I`.
"""
function change_of_basis_matrix(B_old::VectorSpaceBasis, B_new::VectorSpaceBasis)
    res = verify_dimension_invariance(B_old, B_new)
    res.verified || throw(ArgumentError("change_of_basis_matrix failed: $(res.reason)"))
    return (P=res.P, P_inv=res.Q, dim=res.dim1, verified=true,
        reason="Verified invertible change-of-basis matrix P = [B_new]_{B_old} with P * P_inv == I.")
end

"""
    transform_linear_map_matrix(T, B_old, B_new, C_old, C_new) -> NamedTuple

General change of basis for a (possibly non-square!) linear map `T : V → W`:
`[T]_{C_new ← B_new} = Q⁻¹ * [T]_{C_old ← B_old} * P`, where `P = [B_new]_{B_old}`
and `Q = [C_new]_{C_old}`. Independently verifies `Q * A_new == A_old * P` and
agreement with direct `linear_map_matrix(T; domain_basis=B_new, codomain_basis=C_new)`.
"""
function transform_linear_map_matrix(
        T::EffectiveLinearMap,
        B_old::VectorSpaceBasis,
        B_new::VectorSpaceBasis,
        C_old::VectorSpaceBasis,
        C_new::VectorSpaceBasis)
    D = T.domain.coeff_domain
    A_old = linear_map_matrix(T; domain_basis=B_old, codomain_basis=C_old).matrix
    P_res = change_of_basis_matrix(B_old, B_new)
    Q_res = change_of_basis_matrix(C_old, C_new)
    A_new = _exact_matmul(D, Q_res.P_inv, _exact_matmul(D, A_old, P_res.P))
    A_direct = linear_map_matrix(T; domain_basis=B_new, codomain_basis=C_new).matrix
    eq_intertwine = (_exact_matmul(D, Q_res.P, A_new) == _exact_matmul(D, A_old, P_res.P))
    eq_direct = (A_new == A_direct)
    return (
        A_old = A_old,
        A_new = A_new,
        P = P_res.P,
        Q = Q_res.P,
        Q_inv = Q_res.P_inv,
        verified = eq_intertwine && eq_direct,
        reason = (eq_intertwine && eq_direct) ?
            "Verified Q * A_new == A_old * P and exact match with direct matrix in (B_new, C_new)." :
            "Basis change verification failed."
    )
end

"""
    operator_similarity_transform(T::EffectiveLinearMap, B_old::VectorSpaceBasis, B_new::VectorSpaceBasis) -> NamedTuple

Similarity transform `[T]_{B_new} = P⁻¹ * [T]_{B_old} * P` for a linear operator `T : V → V`.
"""
function operator_similarity_transform(T::EffectiveLinearMap, B_old::VectorSpaceBasis, B_new::VectorSpaceBasis)
    _assert_same_vector_space(T.domain, T.codomain, "operator_similarity_transform")
    return transform_linear_map_matrix(T, B_old, B_new, B_old, B_new)
end

# ---------------------------------------------------------------------------
# 5. Invariant Subspaces, Restriction, Quotient Operator, Block Structure & Projections
# ---------------------------------------------------------------------------

"""
    check_operator_invariant_subspace(T::EffectiveLinearMap, U::VectorSubspace) -> NamedTuple

Check whether `U ≤ V` is `T`-invariant (`T(U) ⊆ U`) for `T : V → V`.
If invariant, returns:
- `restriction_matrix`: exact `k × k` matrix of `T|_U` in `U.basis`
- `quotient_operator`: induced linear operator `T̄ : V/U → V/U`
- `block_upper_triangular`: full matrix `[A B; 0 C]` in the extended basis `(B_U, W)`
- `is_block_diagonal`: whether `B == 0` (never falsely assumed!)
"""
function check_operator_invariant_subspace(T::EffectiveLinearMap, U::VectorSubspace)
    _assert_same_vector_space(T.domain, T.codomain, "check_operator_invariant_subspace")
    _assert_same_vector_space(T.domain, U.ambient, "check_operator_invariant_subspace U")
    _assert_certified_linear_map(T, "check_operator_invariant_subspace")
    V = T.domain
    D = V.coeff_domain
    C = coeff_type(D)
    k = subspace_dimension(U)

    # Check T(u_j) ∈ U for each basis vector u_j of U
    R_mat = Matrix{C}(undef, k, k)
    for j in 1:k
        img = T(U.basis.vectors[j])
        cr = subspace_contains(U, img)
        if cr.in_subspace !== true || !cr.verified
            return (
                is_invariant = false,
                restriction_matrix = nothing,
                quotient = nothing,
                quotient_operator = nothing,
                block_matrix = nothing,
                is_block_diagonal = false,
                verified = true,
                reason = "Subspace '$(U.name)' is NOT $(T.name)-invariant: T(u_$(j)) ∉ $(U.name)."
            )
        end
        for i in 1:k
            R_mat[i, j] = cr.coordinates[i]
        end
    end

    # Construct quotient space V/U and induced quotient operator T̄ : V/U → V/U
    Q = quotient_vector_space(V, U)
    T_bar = effective_linear_map(Q.quotient_space, Q.quotient_space,
        qv -> quotient_coset(Q, T(qv.representative));
        name="$(T.name)_bar", qualification=:algebraic_derivation)

    # Block upper-triangular matrix in extended basis (B_U, complement_reps)
    B_ext = Q.extended_basis
    M_block = linear_map_matrix(T; domain_basis=B_ext, codomain_basis=B_ext).matrix
    n = length(B_ext)
    lower_left_zero = all(coeff_iszero(D, M_block[i, j]) for i in (k + 1):n for j in 1:k)
    upper_right_zero = all(coeff_iszero(D, M_block[i, j]) for i in 1:k for j in (k + 1):n)

    return (
        is_invariant = true,
        restriction_matrix = R_mat,
        quotient = Q,
        quotient_operator = T_bar,
        extended_basis = B_ext,
        block_matrix = M_block,
        is_block_upper_triangular = lower_left_zero,
        is_block_diagonal = lower_left_zero && upper_right_zero,
        verified = lower_left_zero && Q.verified,
        reason = "Verified $(T.name)-invariant subspace '$(U.name)' (dim=$(k)); block upper-triangular=$(lower_left_zero), block diagonal=$(lower_left_zero && upper_right_zero)."
    )
end

"""
    projection_operator(V::EffectiveVectorSpace, U::VectorSubspace, W::VectorSubspace; name="P") -> NamedTuple

Given a direct sum `V = U ⊕ W`, construct the projection operator `P : V → V` onto `U`
along `W` (`P(u + w) = u`), verifying `P^2 = P`, `im(P) = U`, `ker(P) = W`, and explicitly
recording `is_orthogonal_projection = false`.
"""
function projection_operator(
        V::EffectiveVectorSpace,
        U::VectorSubspace,
        W::VectorSubspace;
        name::String = "P")
    ds = verify_direct_sum_decomposition(V, U, W)
    ds.verified || throw(ArgumentError("projection_operator requires V = U ⊕ W ($(ds.reason))."))
    ku = subspace_dimension(U)
    kw = subspace_dimension(W)
    B_uw = extract_basis(V, Any[U.basis.vectors..., W.basis.vectors...]; scope=:full_space).basis
    imgs = Any[U.basis.vectors..., [vector_zero(V) for _ in 1:kw]...]
    P = linear_map_from_basis_images(V, V, B_uw, imgs; name=name)
    P2 = compose_linear_maps(P, P)
    idemp = linear_maps_equal(P2, P; basis=B_uw)
    im_ok = subspaces_equal(image_space(P), U).equal
    ker_ok = subspaces_equal(kernel_space(P), W).equal
    return (
        operator = P,
        is_idempotent = idemp,
        image_equals_U = im_ok,
        kernel_equals_W = ker_ok,
        is_orthogonal_projection = false,
        verified = idemp && im_ok && ker_ok,
        reason = "Constructed projection $(name) onto $(U.name) along $(W.name) (P²=P, im=U, ker=W)."
    )
end

"""
    decompose_idempotent_operator(P::EffectiveLinearMap) -> NamedTuple

Given an idempotent linear operator `P : V → V` (`P² = P`), verify `P² = P` and
verify the direct sum decomposition `V = im(P) ⊕ ker(P)`.
"""
function decompose_idempotent_operator(P::EffectiveLinearMap)
    _assert_same_vector_space(P.domain, P.codomain, "decompose_idempotent_operator")
    V = P.domain
    P2 = compose_linear_maps(P, P)
    idemp = linear_maps_equal(P2, P)
    idemp || throw(ArgumentError("decompose_idempotent_operator: $(P.name) is NOT idempotent (P² ≠ P)."))
    I = image_space(P)
    K = kernel_space(P)
    ds = verify_direct_sum_decomposition(V, I, K)
    return (
        verified = idemp && ds.verified,
        image = I,
        kernel = K,
        direct_sum = ds,
        reason = "Verified idempotent decomposition $(V.name) = im($(P.name)) ⊕ ker($(P.name))."
    )
end

# ---------------------------------------------------------------------------
# 6. GEN4D Spectral Bridge + Original-Object Eigenvector Reconstruction
# ---------------------------------------------------------------------------

"""
    operator_spectrum(T::EffectiveLinearMap; basis=nothing) -> NamedTuple

Compute the exact spectrum of `T : V → V` by delegating to GEN4D `compute_spectrum`
on the matrix realization `[T]_B`, and reconstruct eigenvectors back into original
mathematical objects of `V`!
"""
function operator_spectrum(T::EffectiveLinearMap; basis::Union{Nothing, VectorSpaceBasis} = nothing)
    _assert_same_vector_space(T.domain, T.codomain, "operator_spectrum")
    B = basis === nothing ? canonical_basis(T.domain) : basis
    M_res = linear_map_matrix(T; domain_basis=B, codomain_basis=B)
    spec = compute_spectrum(M_res.matrix; domain=T.domain.coeff_domain)
    reconstructed = Dict{Any, Vector{Any}}()
    all_eig_ok = true
    for (eigval, es) in spec.exact_eigenspaces
        vecs = Any[]
        for cv in es.basis_vectors
            v = reconstruct_vector(B, cv)
            lhs = T(v)
            rhs = vector_scale(T.domain, eigval, v)
            if vector_eq(T.domain, lhs, rhs) != :EQUAL
                all_eig_ok = false
            end
            push!(vecs, v)
        end
        reconstructed[eigval] = vecs
    end
    return (
        spectrum = spec,
        basis = B,
        matrix = M_res.matrix,
        reconstructed_eigenvectors = reconstructed,
        eigenvectors_verified = all_eig_ok,
        reason = "Computed GEN4D spectrum of $(T.name) and reconstructed $(sum(length, values(reconstructed); init=0)) eigenvector(s) in $(T.domain.name)."
    )
end

# ---------------------------------------------------------------------------
# 7. Symbolic Generic Rank (RationalFunctionDomain) & Approximate Numerical Rank
# ---------------------------------------------------------------------------

"""
    symbolic_generic_rank(A::AbstractMatrix, D::RationalFunctionDomain) -> NamedTuple

Compute the generic rank of a matrix `A(t)` over `RationalFunctionDomain` `K(t)` using
GEN4C exact elimination, explicitly recording the nonzero pivot conditions so generic
rank is NEVER conflated with specialized parameter-point rank (e.g. `t = 0`).
"""
function symbolic_generic_rank(A::AbstractMatrix, D::RationalFunctionDomain)
    C = coeff_type(D)
    m, n = size(A)
    Ae = Matrix{C}([coeff_coerce(D, A[i, j]) for i in 1:m, j in 1:n])
    zvec = C[coeff_zero(D) for _ in 1:m]
    unks = [ScalarUnknown("x_$(j)", D; scope_id="sym_rk") for j in 1:n]
    sys = ExactLinearSystem{typeof(D), C}(D, Ae, zvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
    res = solve_exact_linear_system(sys; completeness_scope="Generic rank over $(coeff_domain_name(D))")
    sol = res.solution_space
    piv_conds = String[]
    for op in sol.elimination_trace.operations
        if op.kind == :scale && !isempty(op.invertibility_basis)
            push!(piv_conds, op.invertibility_basis)
        end
    end
    return (
        status = :GENERIC_RANK_OVER_FUNCTION_FIELD,
        generic_rank = sol.rank,
        pivot_cols = copy(sol.pivot_cols),
        nonzero_pivot_conditions = unique(piv_conds),
        valid_for_all_specializations = false,
        reason = "Generic rank over $(coeff_domain_name(D)) is $(sol.rank); specialized parameter points where pivots vanish require separate evaluation."
    )
end

"""
    approximate_numerical_rank(A::AbstractMatrix{<:Real}; atol=0.0, rtol=1e-12) -> NamedTuple

Compute an explicitly tagged `:APPROXIMATE_NUMERICAL` rank via `LinearAlgebra.svdvals`.
NEVER upgraded to exact mathematical rank!
"""
function approximate_numerical_rank(A::AbstractMatrix{<:Real}; atol::Float64 = 0.0, rtol::Float64 = 1e-12)
    Af = Matrix{Float64}(A)
    s = isempty(Af) ? Float64[] : LinearAlgebra.svdvals(Af)
    tol = isempty(s) ? atol : max(atol, rtol * maximum(s))
    rk = count(x -> x > tol, s)
    cond_num = (isempty(s) || minimum(s) == 0.0) ? Inf : maximum(s) / minimum(s)
    return (
        status = :APPROXIMATE_NUMERICAL,
        is_exact_mathematical_proof = false,
        numerical_rank = rk,
        singular_values = s,
        atol = atol,
        rtol = rtol,
        effective_tol = tol,
        condition_number = cond_num,
        reason = "Approximate numerical rank $(rk) at tol=$(tol) (cond=$(cond_num)); NOT an exact mathematical rank certificate."
    )
end
