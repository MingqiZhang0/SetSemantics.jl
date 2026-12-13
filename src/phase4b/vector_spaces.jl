# Algebra Phase 4B — Effective Vector Spaces, Faithful Linear Representations,
# Linear Combinations, Generating Maps & Bridges to Phase 4A / GEN4D / Phase 3C / Phase 3D / GEN4B.
#
# Mathematical contracts:
# - A vector space V over a field K is built directly on Phase 4A `EffectiveModule`
#   whose scalar ring `K` is a verified commutative field (`K.is_field == :VERIFIED`).
#   Non-field rings (e.g. Z, Z/4Z, M_2(F_2)) are strictly rejected.
# - Separates abstract vector space identity (`space_id`), scalar field identity (`ring_id`),
#   and effective linear representation (`FaithfulLinearRepresentation`).
# - Explicitly distinguishes representation qualifications:
#     :global_basis, :faithful_embedding, :finite_support, :nc_normal_form,
#     :finite_complete, :unfaithful, :missing
#   Refuses to use `:unfaithful` or `:missing` representations for exact relation solving.
# - Preserves the zero vector space V = {0} (dimension 0, empty basis, singleton carrier).
# - Distinguishes local finite-support coordinates (e.g. in K[x]) from global finite-dimensionality.

const VALID_LINEAR_REP_KINDS = (
    :global_basis,
    :faithful_embedding,
    :finite_support,
    :nc_normal_form,
    :finite_complete,
    :unfaithful,
    :missing,
)

# ---------------------------------------------------------------------------
# 1. FaithfulLinearRepresentation
# ---------------------------------------------------------------------------

"""
    FaithfulLinearRepresentation

Records how elements of an `EffectiveVectorSpace` are faithfully mapped into exact
coordinates over `K = V.scalar_field.coeff_domain` for GEN4C exact linear relation solving.

- `kind`:
  - `:global_basis`       — global finite basis of `V` of dimension `global_dim`
  - `:faithful_embedding` — injective K-linear map `V → K^ambient_dim`
  - `:finite_support`     — local finite-support coordinate extraction (e.g. polynomials `K[x]`):
                            `local_coords_fn(vecs)` returns `(coord_matrix, support_keys, reconstruct_fn)`
                            without claiming the whole space `V` is finite-dimensional!
  - `:nc_normal_form`     — GEN4B `NCRewriteSystem` + optional `ConfluenceCertificate`
  - `:finite_complete`    — complete finite carrier (fallback)
  - `:unfaithful`         — explicitly non-injective map (REJECTED for relation solving!)
  - `:missing`            — no effective coordinate representation available
"""
struct FaithfulLinearRepresentation
    kind::Symbol
    is_faithful::Bool
    is_global_finite::Bool
    global_dim::Union{Nothing, Int}
    coord_fn::Union{Nothing, Function}          # v -> Vector{C} (for :global_basis / :faithful_embedding)
    reconstruct_fn::Union{Nothing, Function}    # c::Vector -> v (for :global_basis)
    local_coords_fn::Union{Nothing, Function}   # vecs::Vector -> (A::Matrix{C}, keys::Vector, recon_fn)
    basis_elements::Union{Nothing, Vector{Any}}
    basis_labels::Union{Nothing, Vector{String}}
    nc_system::Any
    nc_cert::Any
    description::String
end

function missing_linear_representation(desc::String = "No effective linear representation provided.")::FaithfulLinearRepresentation
    return FaithfulLinearRepresentation(
        :missing, false, false, nothing, nothing, nothing, nothing, nothing, nothing, nothing, nothing, desc
    )
end

function unfaithful_linear_representation(coord_fn::Function, desc::String = "Non-injective (unfaithful) projection.")::FaithfulLinearRepresentation
    return FaithfulLinearRepresentation(
        :unfaithful, false, false, nothing, coord_fn, nothing, nothing, nothing, nothing, nothing, nothing, desc
    )
end

function faithful_embedding_representation(
        coord_fn::Function,
        ambient_dim::Int;
        reconstruct_fn::Union{Nothing, Function} = nothing,
        description::String = "Faithful K-linear embedding into K^$(ambient_dim)")::FaithfulLinearRepresentation
    ambient_dim >= 0 || throw(ArgumentError("ambient_dim must be non-negative, got $(ambient_dim)"))
    return FaithfulLinearRepresentation(
        :faithful_embedding, true, false, ambient_dim,
        coord_fn, reconstruct_fn, nothing, nothing, nothing, nothing, nothing, description
    )
end

function global_basis_representation(
        basis_elements::Vector{Any},
        coord_fn::Function,
        reconstruct_fn::Function;
        basis_labels::Union{Nothing, Vector{String}} = nothing,
        description::String = "Global verified basis of dimension $(length(basis_elements))")::FaithfulLinearRepresentation
    n = length(basis_elements)
    lbls = basis_labels === nothing ? String["e_$(i)" for i in 1:n] : copy(basis_labels)
    length(lbls) == n || throw(DimensionMismatch("basis_labels length $(length(lbls)) != basis length $(n)"))
    return FaithfulLinearRepresentation(
        :global_basis, true, true, n,
        coord_fn, reconstruct_fn, nothing, copy(basis_elements), lbls, nothing, nothing, description
    )
end

function finite_support_representation(
        local_coords_fn::Function;
        description::String = "Local finite-support coordinate representation (ambient space may be infinite-dimensional)")::FaithfulLinearRepresentation
    return FaithfulLinearRepresentation(
        :finite_support, true, false, nothing,
        nothing, nothing, local_coords_fn, nothing, nothing, nothing, nothing, description
    )
end

# ---------------------------------------------------------------------------
# 2. EffectiveVectorSpace
# ---------------------------------------------------------------------------

"""
    EffectiveVectorSpace

Mature effective vector space `V` over a verified field `K`, wrapping a Phase 4A
`EffectiveModule` together with a `FaithfulLinearRepresentation` and explicit
finite/infinite-dimensionality qualification.
"""
struct EffectiveVectorSpace
    name::String
    space_id::UInt64
    scalar_field::EffectiveScalarRing
    coeff_domain::CoefficientDomain
    underlying_module::EffectiveModule
    representation::FaithfulLinearRepresentation
    dimension_status::Symbol    # :KNOWN_FINITE | :INFINITE_DIMENSIONAL | :UNKNOWN
    known_dimension::Union{Nothing, Int}
    metadata::Dict{Symbol, Any}
end

Base.show(io::IO, V::EffectiveVectorSpace) =
    print(io, "EffectiveVectorSpace($(V.name) over $(V.scalar_field.name), dim=$(V.dimension_status == :KNOWN_FINITE ? V.known_dimension : V.dimension_status), rep=$(V.representation.kind))")

function _assert_verified_field_ring(K::EffectiveScalarRing, ctx::String)
    K.is_field == :VERIFIED ||
        throw(ArgumentError("$(ctx): scalar ring '$(K.name)' is not a verified field (is_field=$(K.is_field)). Vector spaces require a verified field."))
    K.is_commutative == :VERIFIED ||
        throw(ArgumentError("$(ctx): scalar ring '$(K.name)' is not a verified commutative field (is_commutative=$(K.is_commutative))."))
    K.coeff_domain !== nothing && coeff_is_field(K.coeff_domain) ||
        throw(ArgumentError("$(ctx): scalar field '$(K.name)' must carry a verified field CoefficientDomain."))
    return nothing
end

"""
    effective_vector_space(M::EffectiveModule; representation=nothing, dimension_status=:AUTO, known_dimension=nothing, name=M.name, metadata=Dict{Symbol,Any}()) -> EffectiveVectorSpace

Construct an `EffectiveVectorSpace` from a Phase 4A `EffectiveModule` over a verified field `K`.
Automatically derives a `:global_basis` representation if `M` is a finite-rank free module
or `:extension_module`. Strictly rejects non-field scalar rings!
"""
function effective_vector_space(
        M::EffectiveModule;
        representation::Union{Nothing, FaithfulLinearRepresentation} = nothing,
        dimension_status::Symbol = :AUTO,
        known_dimension::Union{Nothing, Int} = nothing,
        name::String = M.name,
        metadata::Dict{Symbol, Any} = Dict{Symbol, Any}())::EffectiveVectorSpace
    K = module_scalar_ring(M)
    _assert_verified_field_ring(K, "effective_vector_space")
    D = K.coeff_domain
    C = coeff_type(D)

    rep = representation
    if rep === nothing
        if get(M.metadata, :is_free, false) && haskey(M.metadata, :free_rank)
            n = M.metadata[:free_rank]::Int
            sb = Any[b for b in standard_basis(M)]
            lbls = String[string(l) for l in get(M.metadata, :basis_labels, ["e_$(i)" for i in 1:n])]
            cfn = v -> C[coeff_coerce(D, c) for c in coordinates(M, v)]
            rfn = cs -> reconstruct_from_coordinates(M, Any[coeff_coerce(D, c) for c in cs])
            rep = global_basis_representation(sb, cfn, rfn; basis_labels=lbls,
                description="Global standard basis of free $(K.name)-module $(M.name) (dim=$(n))")
        elseif M.is_complete_finite && M.elements !== nothing
            rep = FaithfulLinearRepresentation(
                :finite_complete, true, true, nothing, nothing, nothing, nothing,
                nothing, nothing, nothing, nothing, "Complete finite carrier ($(length(M.elements)) elements)"
            )
        else
            rep = missing_linear_representation("No effective coordinate representation attached to $(M.name).")
        end
    end

    dstat = dimension_status
    kdim = known_dimension
    if dstat == :AUTO
        if rep.kind == :global_basis && rep.global_dim !== nothing
            dstat = :KNOWN_FINITE
            kdim = rep.global_dim
        elseif kdim !== nothing
            dstat = :KNOWN_FINITE
        else
            dstat = :UNKNOWN
        end
    end

    sid = hash((:EffectiveVectorSpace, name, K.ring_id, M.module_id, objectid(rep)))
    return EffectiveVectorSpace(name, sid, K, D, M, rep, dstat, kdim, copy(metadata))
end

# ---------------------------------------------------------------------------
# 3. Core Vector Operations (Strict Space & Field Identity Checks)
# ---------------------------------------------------------------------------

function _assert_vector_in_space(V::EffectiveVectorSpace, v, ctx::String)
    V.underlying_module.is_valid(v) ||
        throw(ArgumentError("$(ctx): element $(repr(v)) does not belong to vector space '$(V.name)'."))
    return nothing
end

function _assert_scalar_in_field(V::EffectiveVectorSpace, a, ctx::String)
    V.scalar_field.is_valid(a) ||
        throw(ArgumentError("$(ctx): scalar $(repr(a)) does not belong to field '$(V.scalar_field.name)'."))
    return nothing
end

function _assert_same_vector_space(V1::EffectiveVectorSpace, V2::EffectiveVectorSpace, ctx::String)
    V1.space_id == V2.space_id ||
        throw(ArgumentError("$(ctx): vector space mismatch ('$(V1.name)' vs '$(V2.name)')."))
    return nothing
end

function _assert_same_scalar_field(V1::EffectiveVectorSpace, V2::EffectiveVectorSpace, ctx::String)
    V1.scalar_field.ring_id == V2.scalar_field.ring_id ||
        throw(ArgumentError("$(ctx): scalar field mismatch ('$(V1.scalar_field.name)' vs '$(V2.scalar_field.name)')."))
    return nothing
end

vector_zero(V::EffectiveVectorSpace) = V.underlying_module.zero
vector_eq(V::EffectiveVectorSpace, u, v)::Symbol = mod_eq(V.underlying_module, u, v)
vector_iszero(V::EffectiveVectorSpace, u)::Bool = (vector_eq(V, u, vector_zero(V)) == :EQUAL)
vector_add(V::EffectiveVectorSpace, u, v) = mod_add(V.underlying_module, u, v)
vector_neg(V::EffectiveVectorSpace, u) = mod_neg(V.underlying_module, u)
vector_sub(V::EffectiveVectorSpace, u, v) = mod_sub(V.underlying_module, u, v)
vector_scale(V::EffectiveVectorSpace, a, u) = mod_smul_left(V.underlying_module, a, u)

"""
    linear_combination(V::EffectiveVectorSpace, scalars::AbstractVector, vectors::AbstractVector)

Compute `Σ_i a_i · v_i` in `V` with strict scalar-field and vector-space validation.
An empty linear combination returns `vector_zero(V)`.
"""
function linear_combination(V::EffectiveVectorSpace, scalars::AbstractVector, vectors::AbstractVector)
    length(scalars) == length(vectors) ||
        throw(DimensionMismatch("linear_combination: $(length(scalars)) scalars vs $(length(vectors)) vectors."))
    acc = vector_zero(V)
    for (a, v) in zip(scalars, vectors)
        a_coerced = coeff_coerce(V.coeff_domain, a)
        _assert_scalar_in_field(V, a_coerced, "linear_combination")
        _assert_vector_in_space(V, v, "linear_combination")
        acc = vector_add(V, acc, vector_scale(V, a_coerced, v))
    end
    return acc
end

"""
    generating_map(V::EffectiveVectorSpace, generators::AbstractVector; name=nothing) -> EffectiveModuleHom

Construct the universal generating map `Φ_S : K^n → V`, `(a_1, ..., a_n) ↦ Σ_i a_i v_i`,
reusing Phase 4A `free_left_module` and `extend_generator_map`.
`span(S) = im(Φ_S)` and `Relations(S) = ker(Φ_S)`.
"""
function generating_map(V::EffectiveVectorSpace, generators::AbstractVector; name::Union{Nothing, String} = nothing)
    gens = Any[g for g in generators]
    for g in gens
        _assert_vector_in_space(V, g, "generating_map")
    end
    F = free_left_module(V.scalar_field, length(gens); name="$(V.scalar_field.name)^$(length(gens))")
    hname = name === nothing ? "Φ_$(V.name)(n=$(length(gens)))" : name
    return extend_generator_map(F, V.underlying_module, gens; name=hname).hom
end

# ---------------------------------------------------------------------------
# 4. Standard & Non-Standard Vector Space Constructors
# ---------------------------------------------------------------------------

"""
    zero_vector_space(K::CoefficientDomain; name=nothing) -> EffectiveVectorSpace

Construct the 0-dimensional vector space `{0}` over field `K` (empty basis, singleton carrier).
"""
function zero_vector_space(K::CoefficientDomain; name::Union{Nothing, String} = nothing)::EffectiveVectorSpace
    coeff_is_field(K) || throw(ArgumentError("zero_vector_space requires a field CoefficientDomain."))
    R = effective_scalar_ring(K)
    nm = name === nothing ? "{0}_$(coeff_domain_name(K))" : name
    F0 = free_left_module(R, 0; name=nm)
    return effective_vector_space(F0; name=nm)
end

"""
    coordinate_vector_space(K::CoefficientDomain, n::Int; name=nothing, labels=nothing) -> EffectiveVectorSpace

Construct the standard coordinate vector space `K^n` over verified field `K` via Phase 4A `free_left_module`.
"""
function coordinate_vector_space(
        K::CoefficientDomain,
        n::Int;
        name::Union{Nothing, String} = nothing,
        labels::Union{Nothing, Vector{String}} = nothing)::EffectiveVectorSpace
    coeff_is_field(K) || throw(ArgumentError("coordinate_vector_space requires a field CoefficientDomain."))
    n >= 0 || throw(ArgumentError("Dimension must be non-negative, got $(n)"))
    R = effective_scalar_ring(K)
    nm = name === nothing ? "$(coeff_domain_name(K))^$(n)" : name
    Fn = free_left_module(R, n; name=nm)
    if labels !== nothing
        length(labels) == n || throw(DimensionMismatch("Expected $(n) labels, got $(length(labels))"))
        Fn.metadata[:basis_labels] = copy(labels)
    end
    return effective_vector_space(Fn; name=nm)
end

"""
    polynomial_vector_space(K::CoefficientDomain; maximum_degree=nothing, var=:x, name=nothing) -> EffectiveVectorSpace

Construct the `K`-vector space of univariate polynomials `K[x]` (if `maximum_degree === nothing`,
marked `:INFINITE_DIMENSIONAL` with `:finite_support` local coordinates) or `P_d(K)` of degree
`<= maximum_degree` (marked `:KNOWN_FINITE` with global monomial basis `(1, x, ..., x^d)`).
Elements are real Phase 3C `UnivariatePolynomial` objects.
"""
function polynomial_vector_space(
        K::CoefficientDomain;
        maximum_degree::Union{Nothing, Int} = nothing,
        var::Symbol = :x,
        name::Union{Nothing, String} = nothing)::EffectiveVectorSpace
    coeff_is_field(K) || throw(ArgumentError("polynomial_vector_space requires a field CoefficientDomain."))
    PR = univariate_polynomial_ring(K, var)
    R = effective_scalar_ring(K)
    C = coeff_type(K)
    zpoly = poly_zero(PR)

    if maximum_degree !== nothing
        maximum_degree >= 0 || throw(ArgumentError("maximum_degree must be >= 0, got $(maximum_degree)"))
        d = maximum_degree
        nm = name === nothing ? "P_$(d)($(coeff_domain_name(K)))" : name
        is_val = p -> (p isa UnivariatePolynomial && p.ring == PR && (iszero(p) || poly_degree_or_neg_inf(p) <= d))
        M = effective_left_module(
            R, nm;
            is_complete_finite = false,
            is_valid = is_val,
            eq_decider = (p, q) -> (p == q ? :EQUAL : :NOT_EQUAL),
            add = (p, q) -> p + q,
            neg = p -> -p,
            zero = zpoly,
            action = (a, p) -> poly_const(PR, coeff_coerce(K, a)) * p,
            kind = :polynomial_vector_space,
            verify = false
        )
        basis_elems = Any[univariate_poly_from_terms(PR, Dict{Int, C}(k => coeff_one(K))) for k in 0:d]
        basis_lbls = String[k == 0 ? "1" : (k == 1 ? string(var) : "$(var)^$(k)") for k in 0:d]
        cfn = p -> C[poly_coeff(p, k) for k in 0:d]
        rfn = cs -> begin
            acc = zpoly
            for k in 0:d
                c = coeff_coerce(K, cs[k + 1])
                if !coeff_iszero(K, c)
                    acc = acc + univariate_poly_from_terms(PR, Dict{Int, C}(k => c))
                end
            end
            acc
        end
        rep = global_basis_representation(basis_elems, cfn, rfn; basis_labels=basis_lbls,
            description="Monomial basis (1, $(var), ..., $(var)^$(d)) of $(nm)")
        return effective_vector_space(M; representation=rep, dimension_status=:KNOWN_FINITE,
            known_dimension=d + 1, name=nm, metadata=Dict{Symbol, Any}(:poly_ring => PR, :maximum_degree => d))
    else
        nm = name === nothing ? "$(coeff_domain_name(K))[$(var)]" : name
        is_val = p -> (p isa UnivariatePolynomial && p.ring == PR)
        M = effective_left_module(
            R, nm;
            is_complete_finite = false,
            is_valid = is_val,
            eq_decider = (p, q) -> (p == q ? :EQUAL : :NOT_EQUAL),
            add = (p, q) -> p + q,
            neg = p -> -p,
            zero = zpoly,
            action = (a, p) -> poly_const(PR, coeff_coerce(K, a)) * p,
            kind = :polynomial_vector_space,
            verify = false
        )
        local_fn = vecs -> begin
            max_deg = -1
            for p in vecs
                if !iszero(p)
                    max_deg = max(max_deg, poly_degree_or_neg_inf(p))
                end
            end
            m = max_deg + 1
            n = length(vecs)
            A = Matrix{C}(undef, m, n)
            for j in 1:n, i in 1:m
                A[i, j] = poly_coeff(vecs[j], i - 1)
            end
            keys = Int[k for k in 0:max_deg]
            recon = cs -> begin
                acc = zpoly
                for (idx, k) in enumerate(keys)
                    c = coeff_coerce(K, cs[idx])
                    if !coeff_iszero(K, c)
                        acc = acc + univariate_poly_from_terms(PR, Dict{Int, C}(k => c))
                    end
                end
                acc
            end
            (A, keys, recon)
        end
        rep = finite_support_representation(local_fn;
            description="Finite-support monomial coordinates for infinite-dimensional $(nm)")
        return effective_vector_space(M; representation=rep, dimension_status=:INFINITE_DIMENSIONAL,
            known_dimension=nothing, name=nm, metadata=Dict{Symbol, Any}(:poly_ring => PR))
    end
end

"""
    matrix_vector_space(K::CoefficientDomain, rows::Int, cols::Int; name=nothing) -> EffectiveVectorSpace

Construct the `K`-vector space `M_{rows × cols}(K)` of exact `rows × cols` matrices over field `K`.
"""
function matrix_vector_space(
        K::CoefficientDomain,
        rows::Int,
        cols::Int;
        name::Union{Nothing, String} = nothing)::EffectiveVectorSpace
    coeff_is_field(K) || throw(ArgumentError("matrix_vector_space requires a field CoefficientDomain."))
    (rows >= 0 && cols >= 0) || throw(ArgumentError("Matrix dimensions must be non-negative."))
    R = effective_scalar_ring(K)
    C = coeff_type(K)
    nm = name === nothing ? "M_$(rows)x$(cols)($(coeff_domain_name(K)))" : name
    zmat = Matrix{C}([coeff_zero(K) for _ in 1:rows, _ in 1:cols])

    is_val = A -> (A isa AbstractMatrix && size(A) == (rows, cols))
    M = effective_left_module(
        R, nm;
        is_complete_finite = false,
        is_valid = is_val,
        eq_decider = (A, B) -> begin
            for i in 1:rows, j in 1:cols
                coeff_iszero(K, coeff_sub(K, coeff_coerce(K, A[i, j]), coeff_coerce(K, B[i, j]))) || return :NOT_EQUAL
            end
            :EQUAL
        end,
        add = (A, B) -> Matrix{C}([coeff_add(K, coeff_coerce(K, A[i, j]), coeff_coerce(K, B[i, j])) for i in 1:rows, j in 1:cols]),
        neg = A -> Matrix{C}([coeff_neg(K, coeff_coerce(K, A[i, j])) for i in 1:rows, j in 1:cols]),
        zero = zmat,
        action = (a, A) -> begin
            ac = coeff_coerce(K, a)
            Matrix{C}([coeff_mul(K, ac, coeff_coerce(K, A[i, j])) for i in 1:rows, j in 1:cols])
        end,
        kind = :matrix_vector_space,
        verify = false
    )

    basis_elems = Any[]
    basis_lbls = String[]
    for i in 1:rows, j in 1:cols
        E = copy(zmat)
        E[i, j] = coeff_one(K)
        push!(basis_elems, E)
        push!(basis_lbls, "E_$(i)$(j)")
    end
    cfn = A -> C[coeff_coerce(K, A[i, j]) for i in 1:rows for j in 1:cols]
    rfn = cs -> begin
        out = copy(zmat)
        idx = 1
        for i in 1:rows, j in 1:cols
            out[i, j] = coeff_coerce(K, cs[idx])
            idx += 1
        end
        out
    end
    rep = global_basis_representation(basis_elems, cfn, rfn; basis_labels=basis_lbls,
        description="Standard matrix-unit basis of $(nm)")
    return effective_vector_space(M; representation=rep, dimension_status=:KNOWN_FINITE,
        known_dimension=rows * cols, name=nm, metadata=Dict{Symbol, Any}(:rows => rows, :cols => cols))
end

"""
    extension_vector_space(L::AlgebraicExtension; emb=canonical_embedding(L), name=nothing) -> EffectiveVectorSpace

Bridge a Phase 3D algebraic field extension `L/K` into an `EffectiveVectorSpace` over `K`
by reusing Phase 4A `extension_as_left_module`.
"""
function extension_vector_space(
        L::AlgebraicExtension;
        emb::FieldEmbedding = canonical_embedding(L),
        name::Union{Nothing, String} = nothing)::EffectiveVectorSpace
    L_mod = extension_as_left_module(L; emb=emb, name=name)
    nm = name === nothing ? "$(L.name)_over_$(coeff_domain_name(L.base_domain))" : name
    return effective_vector_space(L_mod; name=nm, metadata=Dict{Symbol, Any}(:extension => L, :embedding => emb))
end

"""
    nc_algebra_vector_space(system::NCRewriteSystem{D, C}; cert=nothing, name=nothing) -> EffectiveVectorSpace

Wrap a GEN4B presented noncommutative algebra as an `EffectiveVectorSpace` over its
coefficient field `D`, using finite-support normal-form word coordinates (`:nc_normal_form`).
Does NOT claim the ambient algebra is finite-dimensional unless a global basis is separately proved.
"""
function nc_algebra_vector_space(
        system::NCRewriteSystem{D, C};
        cert::Union{Nothing, ConfluenceCertificate} = nothing,
        name::Union{Nothing, String} = nothing)::EffectiveVectorSpace where {D<:CoefficientDomain, C}
    d = system.presentation.domain
    coeff_is_field(d) || throw(ArgumentError("nc_algebra_vector_space requires a field CoefficientDomain."))
    R = effective_scalar_ring(d)
    nm = name === nothing ? "$(system.presentation.name)_as_$(coeff_domain_name(d))_space" : name
    znc = gnc_zero(d)

    M = effective_left_module(
        R, nm;
        is_complete_finite = false,
        is_valid = x -> (x isa GeneralNCPoly{D, C} && x.domain == d),
        eq_decider = (x, y) -> begin
            res = decide_nc_equality(system, x, y; cert=cert)
            res.decision == :EQUAL ? :EQUAL : (res.decision == :NOT_EQUAL ? :NOT_EQUAL : :UNKNOWN)
        end,
        add = (x, y) -> normal_form(system, x + y; cert=cert).polynomial,
        neg = x -> normal_form(system, -x; cert=cert).polynomial,
        zero = znc,
        action = (a, x) -> normal_form(system, coeff_coerce(d, a) * x; cert=cert).polynomial,
        kind = :nc_algebra_vector_space,
        verify = false
    )

    local_fn = vecs -> begin
        nfs = [normal_form(system, v; cert=cert).polynomial for v in vecs]
        word_set = Set{Tuple{Vararg{NCGenerator}}}()
        for p in nfs
            for w in keys(p.terms)
                push!(word_set, w)
            end
        end
        words = collect(word_set)
        m = length(words)
        n = length(nfs)
        A = Matrix{C}(undef, m, n)
        for j in 1:n, i in 1:m
            A[i, j] = get(nfs[j].terms, words[i], coeff_zero(d))
        end
        recon = cs -> begin
            acc = znc
            for (idx, w) in enumerate(words)
                c = coeff_coerce(d, cs[idx])
                if !coeff_iszero(d, c)
                    acc = acc + GeneralNCPoly{D, C}(d, Dict{Tuple{Vararg{NCGenerator}}, C}(w => c))
                end
            end
            normal_form(system, acc; cert=cert).polynomial
        end
        (A, words, recon)
    end

    rep = FaithfulLinearRepresentation(
        :nc_normal_form, true, false, nothing,
        nothing, nothing, local_fn, nothing, nothing, system, cert,
        "GEN4B normal-form word coordinates for $(system.presentation.name)"
    )
    return effective_vector_space(M; representation=rep, dimension_status=:UNKNOWN,
        known_dimension=nothing, name=nm, metadata=Dict{Symbol, Any}(:nc_system => system, :nc_cert => cert))
end

# ---------------------------------------------------------------------------
# 5. Internal Coordinate Extraction Helper (Used Across Phase 4B)
# ---------------------------------------------------------------------------

"""
    _extract_faithful_coord_matrix(V::EffectiveVectorSpace, vecs::Vector{Any}) -> NamedTuple

Extract an exact coordinate matrix `A::Matrix{C}` whose columns represent `vecs`
in a faithful linear representation of `V`, without ever accepting `:unfaithful` or `:missing`.
"""
function _extract_faithful_coord_matrix(V::EffectiveVectorSpace, vecs::Vector{Any})
    rep = V.representation
    D = V.coeff_domain
    C = coeff_type(D)

    if rep.kind == :missing
        return (status=:MISSING_REPRESENTATION, A=nothing, reason="Vector space '$(V.name)' has no effective linear representation.")
    end
    if !rep.is_faithful || rep.kind == :unfaithful
        return (status=:UNFAITHFUL_REPRESENTATION, A=nothing, reason="Representation '$(rep.description)' is not faithful; cannot be used for exact linear relation solving.")
    end

    for v in vecs
        _assert_vector_in_space(V, v, "_extract_faithful_coord_matrix")
    end

    n = length(vecs)
    if rep.kind == :global_basis || rep.kind == :faithful_embedding
        m = rep.global_dim::Int
        A = Matrix{C}(undef, m, n)
        for j in 1:n
            cv = rep.coord_fn(vecs[j])
            length(cv) == m || throw(DimensionMismatch("Coordinate function returned length $(length(cv)), expected $(m)."))
            for i in 1:m
                A[i, j] = coeff_coerce(D, cv[i])
            end
        end
        return (status=:OK, A=A, m=m, n=n, reason="Extracted faithful $(m)×$(n) coordinate matrix via $(rep.kind).")
    elseif rep.kind == :finite_support || rep.kind == :nc_normal_form
        A, keys_vec, recon_fn = rep.local_coords_fn(vecs)
        return (status=:OK, A=A, m=size(A, 1), n=size(A, 2), keys=keys_vec, recon=recon_fn,
            reason="Extracted local finite-support $(size(A, 1))×$(size(A, 2)) coordinate matrix via $(rep.kind).")
    else
        return (status=:UNSUPPORTED, A=nothing, reason="Representation kind $(rep.kind) does not support exact coordinate matrix extraction.")
    end
end

"""
    to_effective_linear_space(V::EffectiveVectorSpace; space_id=V.name) -> EffectiveLinearSpace

Bridge a finite-dimensional `EffectiveVectorSpace` with `:global_basis` to a GEN4D
`EffectiveLinearSpace` (reusing `free_coordinate_space`).
"""
function to_effective_linear_space(V::EffectiveVectorSpace; space_id::String = V.name)
    V.representation.kind == :global_basis ||
        throw(ArgumentError("to_effective_linear_space requires a :global_basis representation (got $(V.representation.kind))."))
    n = V.representation.global_dim::Int
    lbls = V.representation.basis_labels
    return free_coordinate_space(space_id, V.coeff_domain, n; labels=lbls)
end
