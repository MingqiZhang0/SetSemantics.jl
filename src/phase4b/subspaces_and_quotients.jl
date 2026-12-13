# Algebra Phase 4B — Vector Subspaces (Span, Membership, Inclusion, Equality, Sum,
# Intersection, Grassmann Formula, Complements, Direct Sums) & Quotient Vector Spaces.

# ---------------------------------------------------------------------------
# 1. VectorSubspace
# ---------------------------------------------------------------------------

"""
    VectorSubspace

An effective finite-dimensional subspace `U ≤ V` represented by a verified `VectorSpaceBasis`
inside ambient `EffectiveVectorSpace` `V` (without requiring `V` to be finite-cardinality
or finite-dimensional!).
"""
struct VectorSubspace
    name::String
    subspace_id::UInt64
    ambient::EffectiveVectorSpace
    basis::VectorSpaceBasis
    generators::Vector{Any}
    verified::Bool
end

Base.show(io::IO, U::VectorSubspace) =
    print(io, "VectorSubspace($(U.name) ≤ $(U.ambient.name), dim=$(length(U.basis)), verified=$(U.verified))")

subspace_dimension(U::VectorSubspace)::Int = length(U.basis)

"""
    span_subspace(V::EffectiveVectorSpace, generators::AbstractVector; name=nothing) -> VectorSubspace

Construct `U = span_K(generators) ≤ V` via `extract_basis`, supporting empty `generators`
(`span(∅) = {0}`, dimension 0) and infinite-cardinality spaces like `ℚ[x]`.
"""
function span_subspace(
        V::EffectiveVectorSpace,
        generators::AbstractVector;
        name::Union{Nothing, String} = nothing)::VectorSubspace
    gens = Any[g for g in generators]
    ex = extract_basis(V, gens; scope=:subspace)
    nm = name === nothing ? "span($(length(gens)) gens in $(V.name))" : name
    sid = hash((:VectorSubspace, V.space_id, nm, ex.basis.basis_id))
    return VectorSubspace(nm, sid, V, ex.basis, gens, ex.verified)
end

"""
    subspace_contains(U::VectorSubspace, v) -> NamedTuple

Test `v ∈ U`, returning `(in_subspace, coordinates, verified, inconsistency_cert, reason)`.
"""
function subspace_contains(U::VectorSubspace, v)
    cr = basis_coordinates(U.basis, v)
    if cr.status == :UNIQUE_COORDINATES
        return (in_subspace=true, coordinates=cr.coordinates, verified=cr.verified,
            inconsistency_cert=nothing, reason=cr.reason)
    elseif cr.status == :NOT_IN_SPAN
        return (in_subspace=false, coordinates=nothing, verified=cr.verified,
            inconsistency_cert=cr.inconsistency_cert, reason=cr.reason)
    else
        return (in_subspace=nothing, coordinates=nothing, verified=false,
            inconsistency_cert=nothing, reason=cr.reason)
    end
end

in_span(v, U::VectorSubspace) = subspace_contains(U, v)

"""
    is_subspace_of(U::VectorSubspace, W::VectorSubspace) -> NamedTuple

Decide `U ⊆ W` by testing every basis vector of `U` for membership in `W`.
Returns coordinate witnesses if `U ⊆ W`, or an explicit counterexample vector `u ∈ U \\ W` if not.
"""
function is_subspace_of(U::VectorSubspace, W::VectorSubspace)
    _assert_same_vector_space(U.ambient, W.ambient, "is_subspace_of")
    witnesses = Vector{Any}()
    for u in U.basis.vectors
        res = subspace_contains(W, u)
        if res.in_subspace === true && res.verified
            push!(witnesses, res.coordinates)
        elseif res.in_subspace === false
            return (is_subspace=false, coordinate_witnesses=nothing, counterexample=u,
                verified=res.verified, reason="Basis vector of '$(U.name)' does not belong to '$(W.name)'.")
        else
            return (is_subspace=nothing, coordinate_witnesses=nothing, counterexample=nothing,
                verified=false, reason=res.reason)
        end
    end
    return (is_subspace=true, coordinate_witnesses=witnesses, counterexample=nothing,
        verified=true, reason="Verified $(U.name) ⊆ $(W.name) via exact basis coordinate witnesses.")
end

"""
    subspaces_equal(U::VectorSubspace, W::VectorSubspace) -> NamedTuple

Decide `U == W` via mutual inclusion `U ⊆ W` and `W ⊆ U` (never merely comparing dimensions!).
"""
function subspaces_equal(U::VectorSubspace, W::VectorSubspace)
    _assert_same_vector_space(U.ambient, W.ambient, "subspaces_equal")
    uw = is_subspace_of(U, W)
    wu = is_subspace_of(W, U)
    eq = (uw.is_subspace === true) && (wu.is_subspace === true)
    return (
        equal = eq,
        u_in_w = uw,
        w_in_u = wu,
        verified = uw.verified && wu.verified,
        reason = eq ? "Verified $(U.name) == $(W.name) by mutual inclusion." :
                      "Subspaces $(U.name) and $(W.name) are NOT equal."
    )
end

# ---------------------------------------------------------------------------
# 2. Subspace Sum, Intersection & Grassmann Formula
# ---------------------------------------------------------------------------

"""
    sum_subspaces(U::VectorSubspace, W::VectorSubspace; name=nothing) -> VectorSubspace

Compute `U + W = span(B_U ∪ B_W) ≤ V`.
"""
function sum_subspaces(U::VectorSubspace, W::VectorSubspace; name::Union{Nothing, String} = nothing)::VectorSubspace
    _assert_same_vector_space(U.ambient, W.ambient, "sum_subspaces")
    nm = name === nothing ? "($(U.name) + $(W.name))" : name
    return span_subspace(U.ambient, Any[U.basis.vectors..., W.basis.vectors...]; name=nm)
end

"""
    intersect_subspaces(U::VectorSubspace, W::VectorSubspace; name=nothing) -> VectorSubspace

Compute the COMPLETE intersection `U ∩ W` by solving `B_U x - B_W y = 0` via GEN4C
exact relation solving, reconstructing `u = B_U x` in `V`, extracting a basis of `U ∩ W`,
and verifying every basis vector belongs to both `U` and `W`.
"""
function intersect_subspaces(U::VectorSubspace, W::VectorSubspace; name::Union{Nothing, String} = nothing)::VectorSubspace
    _assert_same_vector_space(U.ambient, W.ambient, "intersect_subspaces")
    V = U.ambient
    nm = name === nothing ? "($(U.name) ∩ $(W.name))" : name
    ku = length(U.basis)
    kw = length(W.basis)
    if ku == 0 || kw == 0
        return span_subspace(V, Any[]; name=nm)
    end

    # Solve Σ x_i u_i + Σ y_j (-w_j) = 0 in V via solve_linear_relations
    neg_w = Any[vector_neg(V, w) for w in W.basis.vectors]
    combined = Any[U.basis.vectors..., neg_w...]
    rel = solve_linear_relations(V, combined)
    (rel.status == :INDEPENDENT || rel.status == :DEPENDENT) ||
        throw(ArgumentError("intersect_subspaces failed: $(rel.reason)"))

    inter_gens = Any[]
    for rvec in rel.relation_basis
        x_part = rvec[1:ku]
        u_vec = linear_combination(V, x_part, U.basis.vectors)
        push!(inter_gens, u_vec)
    end
    I_sub = span_subspace(V, inter_gens; name=nm)

    # Independent verification: I_sub ⊆ U and I_sub ⊆ W
    in_u = is_subspace_of(I_sub, U)
    in_w = is_subspace_of(I_sub, W)
    ok = I_sub.verified && (in_u.is_subspace === true) && (in_w.is_subspace === true)
    return VectorSubspace(I_sub.name, I_sub.subspace_id, V, I_sub.basis, I_sub.generators, ok)
end

"""
    verify_grassmann_formula(U::VectorSubspace, W::VectorSubspace) -> NamedTuple

Compute `U + W` and `U ∩ W` and verify Grassmann's dimension formula:
`dim(U + W) + dim(U ∩ W) == dim(U) + dim(W)`, backed by the exact relation space
`ker(Φ : U ⊕ W → U + W)` whose dimension equals `dim(U ∩ W)`.
"""
function verify_grassmann_formula(U::VectorSubspace, W::VectorSubspace)
    _assert_same_vector_space(U.ambient, W.ambient, "verify_grassmann_formula")
    S = sum_subspaces(U, W)
    I = intersect_subspaces(U, W)
    du, dw, ds, di = subspace_dimension(U), subspace_dimension(W), subspace_dimension(S), subspace_dimension(I)
    eq_holds = (ds + di == du + dw)
    ok = U.verified && W.verified && S.verified && I.verified && eq_holds
    return (
        verified = ok,
        sum_space = S,
        intersection_space = I,
        dim_U = du,
        dim_W = dw,
        dim_sum = ds,
        dim_intersection = di,
        formula_holds = eq_holds,
        reason = ok ?
            "Verified Grassmann formula: dim(U+W) + dim(U∩W) = $(ds) + $(di) = $(du) + $(dw) = dim(U) + dim(W)." :
            "Grassmann formula verification failed."
    )
end

# ---------------------------------------------------------------------------
# 3. Complements & Direct Sum Decomposition
# ---------------------------------------------------------------------------

"""
    complement_subspace(V::EffectiveVectorSpace, U::VectorSubspace; name=nothing) -> NamedTuple

Construct a complement subspace `W ≤ V` such that `V = U ⊕ W` via `extend_basis`.
Explicitly records `depends_on_choice = true` and `is_orthogonal_complement = false`
(orthogonality requires an inner product, deferred to Phase 4D).
"""
function complement_subspace(V::EffectiveVectorSpace, U::VectorSubspace; name::Union{Nothing, String} = nothing)
    _assert_same_vector_space(V, U.ambient, "complement_subspace")
    B_V = canonical_basis(V)
    ext = extend_basis(V, U.basis.vectors, B_V.vectors; scope=:full_space)
    nm = name === nothing ? "complement($(U.name) in $(V.name))" : name
    W = span_subspace(V, ext.added_vectors; name=nm)
    ds = verify_direct_sum_decomposition(V, U, W)
    return (
        complement = W,
        extended_basis = ext.basis,
        direct_sum = ds,
        depends_on_choice = true,
        is_orthogonal_complement = false,
        verified = ds.verified,
        reason = "Constructed choice-dependent complement $(W.name) (dim=$(subspace_dimension(W))) with V = U ⊕ W."
    )
end

"""
    verify_direct_sum_decomposition(V::EffectiveVectorSpace, U::VectorSubspace, W::VectorSubspace) -> NamedTuple

Verify `V = U ⊕ W` (`U + W = V` and `U ∩ W = {0}`) on any finite-dimensional `V`
(without requiring `V` to be finite-cardinality!).
"""
function verify_direct_sum_decomposition(V::EffectiveVectorSpace, U::VectorSubspace, W::VectorSubspace)
    _assert_same_vector_space(V, U.ambient, "verify_direct_sum_decomposition U")
    _assert_same_vector_space(V, W.ambient, "verify_direct_sum_decomposition W")
    S = sum_subspaces(U, W)
    I = intersect_subspaces(U, W)
    B_V = canonical_basis(V)
    V_sub = span_subspace(V, B_V.vectors; name=V.name)
    spans_all = subspaces_equal(S, V_sub).equal
    trivial_inter = (subspace_dimension(I) == 0)
    ok = spans_all && trivial_inter && S.verified && I.verified
    return (
        verified = ok,
        is_direct_sum = ok,
        sum_equals_V = spans_all,
        intersection_is_zero = trivial_inter,
        sum_space = S,
        intersection_space = I,
        reason = ok ?
            "Verified internal direct sum $(V.name) = $(U.name) ⊕ $(W.name)." :
            "Direct sum failed: U+W==V is $(spans_all), U∩W=={0} is $(trivial_inter)."
    )
end

# ---------------------------------------------------------------------------
# 4. Quotient Vector Space V / U
# ---------------------------------------------------------------------------

"""
    QuotientVector

A coset `[v] = v + U` in a `QuotientVectorSpace` `Q = V / U`.
"""
struct QuotientVector
    quotient_id::UInt64
    representative::Any
end

Base.show(io::IO, qv::QuotientVector) = print(io, "[$(qv.representative)]")

"""
    QuotientVectorSpace

Effective quotient vector space `V / U` preserving the exact original scalar field `K`,
equipped with an effective quotient basis `([w_1], ..., [w_r])` obtained by extending
`U`'s basis to `V`, and backed by an `EffectiveVectorSpace` so all Phase 4B algorithms
apply uniformly to `V / U`!
"""
struct QuotientVectorSpace
    name::String
    quotient_id::UInt64
    ambient::EffectiveVectorSpace
    subspace::VectorSubspace
    extended_basis::VectorSpaceBasis
    complement_representatives::Vector{Any}
    quotient_space::EffectiveVectorSpace
    verified::Bool
end

Base.show(io::IO, Q::QuotientVectorSpace) =
    print(io, "QuotientVectorSpace($(Q.name), dim=$(quotient_dimension(Q)), verified=$(Q.verified))")

quotient_dimension(Q::QuotientVectorSpace)::Int = length(Q.complement_representatives)
quotient_coset(Q::QuotientVectorSpace, v)::QuotientVector = begin
    _assert_vector_in_space(Q.ambient, v, "quotient_coset")
    QuotientVector(Q.quotient_id, v)
end

function quotient_eq(Q::QuotientVectorSpace, q1::QuotientVector, q2::QuotientVector)::Symbol
    q1.quotient_id == Q.quotient_id && q2.quotient_id == Q.quotient_id ||
        throw(ArgumentError("quotient_eq: coset does not belong to '$(Q.name)'."))
    diff = vector_sub(Q.ambient, q1.representative, q2.representative)
    res = subspace_contains(Q.subspace, diff)
    res.in_subspace === true && return :EQUAL
    res.in_subspace === false && return :NOT_EQUAL
    return :UNKNOWN
end

"""
    quotient_vector_space(V::EffectiveVectorSpace, U::VectorSubspace; name=nothing) -> QuotientVectorSpace

Construct the quotient vector space `V / U`:
- Preserves the exact original scalar field `K = V.scalar_field`.
- Extends `B_U` to `B_V = (u_1, ..., u_k, w_1, ..., w_r)`.
- Uses `([w_1], ..., [w_r])` as an effective basis of `V / U` with `dim(V/U) = dim(V) - dim(U)`.
- Mathematical equality is `[v] = [w] ⇔ v - w ∈ U`.
"""
function quotient_vector_space(
        V::EffectiveVectorSpace,
        U::VectorSubspace;
        name::Union{Nothing, String} = nothing)::QuotientVectorSpace
    _assert_same_vector_space(V, U.ambient, "quotient_vector_space")
    B_V = canonical_basis(V)
    ext = extend_basis(V, U.basis.vectors, B_V.vectors; scope=:full_space)
    k = length(U.basis)
    r = length(ext.added_vectors)
    nm = name === nothing ? "($(V.name) / $(U.name))" : name
    qid = hash((:QuotientVectorSpace, V.space_id, U.subspace_id, nm))
    D = V.coeff_domain
    C = coeff_type(D)

    q_zero = QuotientVector(qid, vector_zero(V))
    q_basis = Any[QuotientVector(qid, w) for w in ext.added_vectors]
    q_labels = String["[w_$(i)]" for i in 1:r]

    M_q = effective_left_module(
        V.scalar_field, nm;
        is_complete_finite = false,
        is_valid = x -> (x isa QuotientVector && x.quotient_id == qid && V.underlying_module.is_valid(x.representative)),
        eq_decider = (x, y) -> begin
            diff = vector_sub(V, x.representative, y.representative)
            res = subspace_contains(U, diff)
            res.in_subspace === true ? :EQUAL : (res.in_subspace === false ? :NOT_EQUAL : :UNKNOWN)
        end,
        add = (x, y) -> QuotientVector(qid, vector_add(V, x.representative, y.representative)),
        neg = x -> QuotientVector(qid, vector_neg(V, x.representative)),
        zero = q_zero,
        action = (a, x) -> QuotientVector(qid, vector_scale(V, a, x.representative)),
        kind = :quotient_vector_space,
        verify = false
    )

    cfn = qv -> begin
        cr = basis_coordinates(ext.basis, qv.representative)
        cr.status == :UNIQUE_COORDINATES || error("Quotient coordinate extraction failed.")
        C[cr.coordinates[k + i] for i in 1:r]
    end
    rfn = cs -> QuotientVector(qid, linear_combination(V, cs, ext.added_vectors))

    rep = global_basis_representation(q_basis, cfn, rfn; basis_labels=q_labels,
        description="Quotient basis ([w_1], ..., [w_$(r)]) of $(nm)")
    Q_space = effective_vector_space(M_q; representation=rep, dimension_status=:KNOWN_FINITE,
        known_dimension=r, name=nm)

    dim_ok = (r == length(B_V) - k)
    return QuotientVectorSpace(nm, qid, V, U, ext.basis, ext.added_vectors, Q_space, ext.verified && dim_ok)
end
