# Algebra Phase 3D — Field Embeddings, Power Bases & Coordinates,
# Extension Towers, Flattened Coordinates & Relative Minimal Polynomials
#
# Mathematical contracts:
# - Every field extension carries an explicit verified unital embedding `ι : K → L`
#   preserving `0`, `1`, `+`, `*`, and non-zero elements (injective).
# - Power basis `B = (1, α, ..., α^{n-1})` is justified mathematically by Euclidean
#   division modulo `f` and uniqueness of remainders of degree `< n`, and linked to
#   GEN4D `EffectiveLinearSpace` (`free_coordinate_space`).
# - Extension towers `K_0 ⊆ K_1 ⊆ ... ⊆ K_r` compose embeddings `ι_{0→r} = ι_r ∘ ... ∘ ι_1`,
#   construct explicit product bases `{u_i v_j ...}`, verify `[K_r : K_0] = ∏ [K_i : K_{i-1}]`,
#   and provide both hierarchical and flattened coordinates with lossless reconstruction.
# - `algebraic_minimal_polynomial(a; base_field, tower)` uses GEN4C `solve_exact_linear_system`
#   on coordinates of `1, a, a^2, ...` to find the FIRST linear dependence, independently
#   verifying monicity, annihilation `m(a) == 0`, strict linear independence of `1, ..., a^{d-1}`,
#   and base-field binding.

# ---------------------------------------------------------------------------
# 1. Field Embeddings ι : K → L
# ---------------------------------------------------------------------------

"""
    FieldEmbedding{D1<:CoefficientDomain, D2<:CoefficientDomain}

Verified unital field embedding `ι : K → L` between two verified field `CoefficientDomain`s.
Preserves source/target mathematical identities, zero, one, addition, multiplication, and injectivity.
"""
struct FieldEmbedding{D1<:CoefficientDomain, D2<:CoefficientDomain}
    source_domain::D1
    target_domain::D2
    apply_fn::Function
    kind::Symbol                        # :canonical_base_embedding, :composed_embedding, :identity_embedding, :induced_homomorphism
    source_name::String
    target_name::String
    verified::Bool
    verification_checks::Dict{Symbol, Bool}
    description::String
end

Base.show(io::IO, emb::FieldEmbedding) =
    print(io, "FieldEmbedding($(emb.source_name) → $(emb.target_name), $(emb.kind))")

"""
    embed_element(emb::FieldEmbedding, a)

Apply field embedding `ι : K → L` to `a ∈ K`, strictly validating that `a` belongs to `K`.
"""
function embed_element(emb::FieldEmbedding, a)
    if a isa AbstractFloat
        throw(ArgumentError("Floating-point input $(repr(a)) cannot be embedded via exact $(emb)."))
    end
    av = coeff_coerce(emb.source_domain, a)
    return emb.apply_fn(av)
end

function embed_vector(emb::FieldEmbedding{D1, D2}, v::AbstractVector) where {D1, D2}
    C2 = coeff_type(emb.target_domain)
    return C2[embed_element(emb, x) for x in v]
end

function embed_matrix(emb::FieldEmbedding{D1, D2}, A::AbstractMatrix) where {D1, D2}
    C2 = coeff_type(emb.target_domain)
    m, n = size(A)
    return Matrix{C2}([embed_element(emb, A[i, j]) for i in 1:m, j in 1:n])
end

"""
    embed_polynomial(emb::FieldEmbedding, p::UnivariatePolynomial, target_ring::UnivariatePolynomialRing)

Apply `ι_* : K[x] → L[y]` coefficient-wise to polynomial `p ∈ K[x]`.
"""
function embed_polynomial(
        emb::FieldEmbedding{D1, D2},
        p::UnivariatePolynomial{D1, C1},
        target_ring::UnivariatePolynomialRing{D2, C2}) where {D1, D2, C1, C2}
    p.ring.domain == emb.source_domain ||
        throw(ArgumentError("Polynomial domain '$(coeff_domain_name(p.ring.domain))' does not match embedding source '$(emb.source_name)'."))
    target_ring.domain == emb.target_domain ||
        throw(ArgumentError("Target ring domain '$(coeff_domain_name(target_ring.domain))' does not match embedding target '$(emb.target_name)'."))
    cs = C2[embed_element(emb, c) for c in p.coeffs]
    return UnivariatePolynomial{D2, C2}(target_ring, _normalize_uni_coeffs(target_ring.domain, cs))
end

"""
    verify_field_embedding(emb::FieldEmbedding; sample_elements=nothing, max_exhaustive=64) -> NamedTuple

Independently verifies that `emb` preserves `0`, `1`, `+`, `*`, and non-zero elements.
For finite source domains with `|K| <= max_exhaustive`, performs an EXHAUSTIVE check of
all pairs `(a, b) ∈ K × K` and verifies full injectivity.
"""
function verify_field_embedding(
        emb::FieldEmbedding{D1, D2};
        sample_elements::Union{Nothing, AbstractVector} = nothing,
        max_exhaustive::Int = 64) where {D1, D2}
    K = emb.source_domain
    L = emb.target_domain
    checks = Dict{Symbol, Bool}()
    checks[:source_is_field] = coeff_is_field(K)
    checks[:target_is_field] = coeff_is_field(L)

    zK = coeff_zero(K); oK = coeff_one(K)
    zL = coeff_zero(L); oL = coeff_one(L)

    iz = emb.apply_fn(zK)
    io = emb.apply_fn(oK)
    checks[:preserves_zero] = coeff_is_valid(L, iz) && coeff_equal(L, iz, zL)
    checks[:preserves_one] = coeff_is_valid(L, io) && coeff_equal(L, io, oL)
    checks[:one_nonzero] = !coeff_equal(L, io, zL)

    exhaustive = false
    elems = if sample_elements !== nothing
        [coeff_coerce(K, x) for x in sample_elements]
    elseif coeff_is_finite(K) && coeff_order(K) !== nothing && coeff_order(K) <= BigInt(max_exhaustive)
        exhaustive = true
        coeff_elements(K)
    else
        # Representative exact sample over infinite field (0, 1, -1, 2, 1/2 if Q, etc.)
        s = Any[zK, oK, coeff_neg(K, oK)]
        if coeff_characteristic(K) == 0
            two = coeff_from_int(K, 2)
            three = coeff_from_int(K, 3)
            push!(s, two, three, coeff_inv(K, two))
        end
        s
    end

    add_ok = true
    mul_ok = true
    nz_ok = true
    inj_ok = true
    images = Any[]

    for a in elems
        ia = emb.apply_fn(a)
        if !coeff_is_valid(L, ia)
            add_ok = false; mul_ok = false; nz_ok = false; break
        end
        if !coeff_iszero(K, a) && coeff_iszero(L, ia)
            nz_ok = false
        end
        if exhaustive
            for prev in images
                if coeff_equal(L, ia, prev)
                    inj_ok = false
                end
            end
            push!(images, ia)
        end
        for b in elems
            ib = emb.apply_fn(b)
            iab_add = emb.apply_fn(coeff_add(K, a, b))
            if !coeff_equal(L, iab_add, coeff_add(L, ia, ib))
                add_ok = false
            end
            iab_mul = emb.apply_fn(coeff_mul(K, a, b))
            if !coeff_equal(L, iab_mul, coeff_mul(L, ia, ib))
                mul_ok = false
            end
        end
    end

    checks[:preserves_addition] = add_ok
    checks[:preserves_multiplication] = mul_ok
    checks[:preserves_nonzero] = nz_ok
    if exhaustive
        checks[:exhaustive_injective] = inj_ok
    end

    ok = all(values(checks))
    scope = exhaustive ? :exhaustive_finite_verified : :sample_and_structural_verified
    return (verified = ok, scope = scope, checks = checks,
            reason = ok ? "Field embedding $(emb.source_name) → $(emb.target_name) verified ($(scope))." :
                          "Field embedding verification failed: $(checks)")
end

"""
    identity_embedding(K::CoefficientDomain) -> FieldEmbedding

Constructs the verified identity embedding `id_K : K → K`.
"""
function identity_embedding(K::D) where {D<:CoefficientDomain}
    coeff_is_field(K) || throw(ArgumentError("identity_embedding requires a verified field"))
    emb = FieldEmbedding{D, D}(
        K, K, x -> x, :identity_embedding,
        coeff_domain_name(K), coeff_domain_name(K),
        true, Dict{Symbol, Bool}(:identity => true),
        "Identity embedding on $(coeff_domain_name(K))"
    )
    return emb
end

"""
    canonical_embedding(L::AlgebraicExtension; target_domain=nothing) -> FieldEmbedding

Constructs the canonical base-field embedding `ι : K → L` sending `a ↦ [a]`
(constant polynomial class modulo `f`), and verifies its homomorphism contract.
"""
function canonical_embedding(
        L::AlgebraicExtension{D, C};
        target_domain::Union{Nothing, AlgebraicExtensionDomain{D, C}} = nothing) where {D<:CoefficientDomain, C}
    DL = target_domain === nothing ? effective_coefficient_domain(L) : target_domain
    DL.extension.fingerprint == L.fingerprint ||
        throw(ArgumentError("target_domain does not match extension '$(L.name)'."))
    K = L.base_domain
    fn = a -> ext_const(L, a)
    prelim = FieldEmbedding{D, AlgebraicExtensionDomain{D, C}}(
        K, DL, fn, :canonical_base_embedding,
        coeff_domain_name(K), coeff_domain_name(DL),
        false, Dict{Symbol, Bool}(),
        "Canonical base-field embedding $(coeff_domain_name(K)) → $(L.name) (a ↦ [a])"
    )
    v = verify_field_embedding(prelim)
    return FieldEmbedding{D, AlgebraicExtensionDomain{D, C}}(
        K, DL, fn, :canonical_base_embedding,
        coeff_domain_name(K), coeff_domain_name(DL),
        v.verified, v.checks, prelim.description
    )
end

"""
    compose_embeddings(emb_LM::FieldEmbedding, emb_KL::FieldEmbedding) -> FieldEmbedding

Composes `ι_LM : L → M` with `ι_KL : K → L` to form `ι_KM = ι_LM ∘ ι_KL : K → M`.
Strictly verifies `emb_KL.target_domain == emb_LM.source_domain`.
"""
function compose_embeddings(
        emb_LM::FieldEmbedding{D2, D3},
        emb_KL::FieldEmbedding{D1, D2b}) where {D1, D2, D2b, D3}
    emb_KL.target_domain == emb_LM.source_domain ||
        throw(ArgumentError("Cannot compose embeddings: intermediate domain mismatch ('$(emb_KL.target_name)' vs '$(emb_LM.source_name)')."))
    fn = a -> emb_LM.apply_fn(emb_KL.apply_fn(a))
    prelim = FieldEmbedding{D1, D3}(
        emb_KL.source_domain, emb_LM.target_domain, fn, :composed_embedding,
        emb_KL.source_name, emb_LM.target_name,
        false, Dict{Symbol, Bool}(),
        "Composed embedding $(emb_KL.source_name) → $(emb_LM.target_name) via $(emb_KL.target_name)"
    )
    v = verify_field_embedding(prelim)
    return FieldEmbedding{D1, D3}(
        emb_KL.source_domain, emb_LM.target_domain, fn, :composed_embedding,
        emb_KL.source_name, emb_LM.target_name,
        v.verified, v.checks, prelim.description
    )
end

# ---------------------------------------------------------------------------
# 2. Power Basis B = (1, α, ..., α^{n-1}), Coordinates & GEN4D Space Bridge
# ---------------------------------------------------------------------------

"""
    ExtensionBasis{D<:CoefficientDomain, C}

Standard power basis `B = (1, α, ..., α^{n-1})` of `L = K[x]/(f)` as an `n`-dimensional
`K`-vector space, linked to GEN4D `EffectiveLinearSpace{D, C}` (`free_coordinate_space`).
"""
struct ExtensionBasis{D<:CoefficientDomain, C}
    extension::AlgebraicExtension{D, C}
    base_domain::D
    elements::Vector{AlgebraicExtensionElement{D, C}}
    labels::Vector{String}
    degree::Int
    coordinate_space::EffectiveLinearSpace{D, C}
    mathematical_justification::String
    verified::Bool
end

"""
    power_basis(L::AlgebraicExtension) -> ExtensionBasis

Constructs the canonical power basis `(1, α, ..., α^{n-1})` of `L = K[x]/(f)` where `n = deg(f)`.
"""
function power_basis(L::AlgebraicExtension{D, C})::ExtensionBasis{D, C} where {D, C}
    n = L.degree
    alpha = extension_generator(L)
    elems = Vector{AlgebraicExtensionElement{D, C}}(undef, n)
    labels = Vector{String}(undef, n)
    cur = ext_one(L)
    for k in 0:(n - 1)
        elems[k + 1] = cur
        labels[k + 1] = k == 0 ? "1" : (k == 1 ? L.generator_display : "$(L.generator_display)^$(k)")
        if k < n - 1
            cur = cur * alpha
        end
    end
    space = free_coordinate_space("PowerBasis($(L.name)/$(coeff_domain_name(L.base_domain)))",
        L.base_domain, n; labels=labels)
    just = "By Euclidean division in $(L.poly_ring.name), every class [p] ∈ $(L.name) has a unique remainder of degree < $(n), and no nonzero polynomial of degree < $(n) lies in ($(L.modulus)); hence (1, ..., $(L.generator_display)^$(n-1)) is a $(coeff_domain_name(L.base_domain))-basis of dimension $(n)."
    return ExtensionBasis{D, C}(L, L.base_domain, elems, labels, n, space, just, true)
end

"""
    ext_coordinates(B::ExtensionBasis{D, C}, a::AlgebraicExtensionElement{D, C}) -> Vector{C}

Extracts the exact `K`-coordinate vector `[c_0, c_1, ..., c_{n-1}]` of `a` in power basis `B`.
"""
function ext_coordinates(B::ExtensionBasis{D, C}, a::AlgebraicExtensionElement{D, C})::Vector{C} where {D, C}
    a.extension.fingerprint == B.extension.fingerprint ||
        throw(ArgumentError("Element belongs to '$(a.extension.name)', not basis extension '$(B.extension.name)'."))
    return C[poly_coeff(a.rep, k) for k in 0:(B.degree - 1)]
end

"""
    ext_reconstruct(B::ExtensionBasis{D, C}, coords::AbstractVector) -> AlgebraicExtensionElement{D, C}

Reconstructs `Σ_{k=0}^{n-1} coords[k+1] * α^k ∈ L` from its `K`-coordinate vector.
"""
function ext_reconstruct(B::ExtensionBasis{D, C}, coords::AbstractVector)::AlgebraicExtensionElement{D, C} where {D, C}
    length(coords) == B.degree ||
        throw(DimensionMismatch("Expected $(B.degree) coordinates for basis of $(B.extension.name), got $(length(coords))."))
    d = B.base_domain
    cs = C[_coerce_poly_coeff(d, c) for c in coords]
    return ext_element(B.extension, cs)
end

"""
    verify_extension_basis(B::ExtensionBasis) -> NamedTuple

Independently verifies that `B = (1, α, ..., α^{n-1})` is a valid basis of `L/K`:
- Checks `B.degree == L.degree == deg(L.modulus)`.
- Checks `ext_coordinates(B, B.elements[j]) == e_j` (standard unit vector in `K^n`).
- Checks `ext_reconstruct(B, e_j) == B.elements[j]`.
- Checks coordinate matrix of `B` has full rank `n` (identity matrix `I_n`).
"""
function verify_extension_basis(B::ExtensionBasis{D, C}) where {D, C}
    L = B.extension
    d = B.base_domain
    n = B.degree
    checks = Dict{Symbol, Bool}()
    checks[:degree_match] = (n == L.degree && n == poly_degree(L.modulus) && length(B.elements) == n)

    coord_roundtrip = true
    identity_coords = true
    for j in 1:n
        v = ext_coordinates(B, B.elements[j])
        for i in 1:n
            expected = (i == j) ? coeff_one(d) : coeff_zero(d)
            if !coeff_equal(d, v[i], expected)
                identity_coords = false
            end
        end
        if ext_reconstruct(B, v) != B.elements[j]
            coord_roundtrip = false
        end
    end
    checks[:basis_elements_are_unit_vectors] = identity_coords
    checks[:roundtrip_reconstruct] = coord_roundtrip
    checks[:no_nonzero_poly_below_deg_in_ideal] = poly_is_monic(L.modulus) && (poly_degree(L.modulus) == n)

    ok = all(values(checks))
    return (verified = ok, dimension = n, checks = checks,
            reason = ok ? "Verified power basis of dimension $(n) for $(L.name)/$(coeff_domain_name(d))." :
                          "Extension basis verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 3. Field Extension Towers K_0 ⊆ K_1 ⊆ ... ⊆ K_r & Product Bases
# ---------------------------------------------------------------------------

"""
    ExtensionTower

A verified tower of finite simple algebraic extensions `K_0 ⊆ K_1 ⊆ ... ⊆ K_r`:
- `steps`: `Vector{AlgebraicExtension}` `[L_1, L_2, ..., L_r]` where `L_i.base_domain == effective_coefficient_domain(L_{i-1})`
- `domains`: `Vector{CoefficientDomain}` `[K_0, D(L_1), ..., D(L_r)]`
- `step_embeddings`: `Vector{FieldEmbedding}` `[ι_1: K_0 → L_1, ..., ι_r: L_{r-1} → L_r]`
- `total_embedding`: composed `FieldEmbedding` `ι_{0→r}: K_0 → L_r`
- `step_degrees`: `[n_1, ..., n_r]`
- `total_degree`: `∏ n_i = [K_r : K_0]`
- `product_basis`: explicit `Vector` of `∏ n_i` basis elements in `K_r` over `K_0`
- `product_basis_labels`: human-readable labels for each product basis element
"""
struct ExtensionTower
    steps::Vector{AlgebraicExtension}
    domains::Vector{CoefficientDomain}
    step_embeddings::Vector{FieldEmbedding}
    total_embedding::FieldEmbedding
    step_degrees::Vector{Int}
    total_degree::Int
    product_basis::Vector{Any}
    product_basis_labels::Vector{String}
    name::String
end

Base.show(io::IO, T::ExtensionTower) = print(io, "ExtensionTower($(T.name), deg=$(T.total_degree))")

"""
    extension_tower(steps::AbstractVector{<:AlgebraicExtension}) -> ExtensionTower
    extension_tower(L1::AlgebraicExtension, Ls::AlgebraicExtension...) -> ExtensionTower

Constructs a verified tower of field extensions `K_0 ⊆ L_1 ⊆ L_2 ⊆ ... ⊆ L_r`:
- Verifies each step `L_i` is a verified field extension.
- Verifies `L_i.base_domain` matches `effective_coefficient_domain(L_{i-1})`.
- Builds step embeddings `ι_i` and composed total embedding `ι_{0→r}`.
- Explicitly constructs the product basis `{u_i * v_j * ...}` in `L_r` over `K_0`
  in deterministic lexicographic order (innermost/bottom basis varies fastest,
  matching recursive coordinate flattening).
"""
function extension_tower(steps::AbstractVector{<:AlgebraicExtension})::ExtensionTower
    isempty(steps) && throw(ArgumentError("ExtensionTower requires at least one extension step."))
    ext_vec = AlgebraicExtension[s for s in steps]
    r = length(ext_vec)

    domains = CoefficientDomain[ext_vec[1].base_domain]
    step_embs = FieldEmbedding[]
    step_degs = Int[]

    for i in 1:r
        Li = ext_vec[i]
        Li.is_field_verified ||
            throw(ArgumentError("Extension step $(i) ('$(Li.name)') is not a verified field extension."))
        if i > 1
            Li.base_domain == domains[end] ||
                throw(ArgumentError("Tower continuity error at step $(i): base domain '$(coeff_domain_name(Li.base_domain))' does not match previous extension domain '$(coeff_domain_name(domains[end]))'."))
        end
        DLi = effective_coefficient_domain(Li)
        emb_i = canonical_embedding(Li; target_domain=DLi)
        push!(domains, DLi)
        push!(step_embs, emb_i)
        push!(step_degs, Li.degree)
    end

    # Compose total embedding K_0 -> L_r
    total_emb = step_embs[1]
    for i in 2:r
        total_emb = compose_embeddings(step_embs[i], total_emb)
    end

    # Build explicit product basis in L_r over K_0 iteratively
    # At level 1: basis_1 = power_basis(L_1).elements
    # At level i: for each v_j in power_basis(L_i) and each u_k in basis_{i-1}:
    #             push!(basis_i, embed(u_k) * v_j)
    pb1 = power_basis(ext_vec[1])
    cur_basis = Any[e for e in pb1.elements]
    cur_labels = copy(pb1.labels)

    for i in 2:r
        pbi = power_basis(ext_vec[i])
        emb_i = step_embs[i]
        next_basis = Any[]
        next_labels = String[]
        for (j, vj) in enumerate(pbi.elements)
            lv = pbi.labels[j]
            for (k, uk) in enumerate(cur_basis)
                lu = cur_labels[k]
                push!(next_basis, embed_element(emb_i, uk) * vj)
                lbl = if lu == "1" && lv == "1"
                    "1"
                elseif lu == "1"
                    lv
                elseif lv == "1"
                    lu
                else
                    "$(lu)*$(lv)"
                end
                push!(next_labels, lbl)
            end
        end
        cur_basis = next_basis
        cur_labels = next_labels
    end

    tot_deg = prod(step_degs)
    tname = join([coeff_domain_name(dom) for dom in domains], " ⊆ ")
    return ExtensionTower(ext_vec, domains, step_embs, total_emb, step_degs, tot_deg, cur_basis, cur_labels, tname)
end

extension_tower(L1::AlgebraicExtension, Ls::AlgebraicExtension...) =
    extension_tower(AlgebraicExtension[L1, Ls...])

tower_degree(T::ExtensionTower)::Int = T.total_degree
tower_product_basis(T::ExtensionTower) = T.product_basis

"""
    tower_coordinates(T::ExtensionTower, elem) -> Vector

Flattens `elem ∈ K_r` into its exact `K_0`-coordinate vector of length `[K_r : K_0]`
with respect to `T.product_basis` (matching the recursive product-basis ordering).
"""
function tower_coordinates(T::ExtensionTower, elem)
    K0 = T.domains[1]
    C0 = coeff_type(K0)
    top_dom = T.domains[end]
    x = coeff_coerce(top_dom, elem)

    function _flatten(level::Int, val)
        L = T.steps[level]
        pb = power_basis(L)
        cs = ext_coordinates(pb, val)
        if level == 1
            return C0[c for c in cs]
        else
            out = C0[]
            for c in cs
                append!(out, _flatten(level - 1, c))
            end
            return out
        end
    end
    return _flatten(length(T.steps), x)
end

"""
    tower_hierarchical_coordinates(T::ExtensionTower, elem)

Returns the nested/hierarchical coordinate representation of `elem ∈ K_r` across
all levels of the tower `K_0 ⊆ K_1 ⊆ ... ⊆ K_r`.
"""
function tower_hierarchical_coordinates(T::ExtensionTower, elem)
    top_dom = T.domains[end]
    x = coeff_coerce(top_dom, elem)
    function _hier(level::Int, val)
        L = T.steps[level]
        cs = ext_coordinates(power_basis(L), val)
        if level == 1
            return cs
        else
            return [_hier(level - 1, c) for c in cs]
        end
    end
    return _hier(length(T.steps), x)
end

"""
    tower_reconstruct(T::ExtensionTower, flat_coords::AbstractVector)

Reconstructs `elem ∈ K_r` from its flattened `K_0`-coordinate vector of length `T.total_degree`
as `Σ_i ι_{0→r}(flat_coords[i]) * product_basis[i]`.
"""
function tower_reconstruct(T::ExtensionTower, flat_coords::AbstractVector)
    length(flat_coords) == T.total_degree ||
        throw(DimensionMismatch("Expected $(T.total_degree) flattened coordinates, got $(length(flat_coords))."))
    top_dom = T.domains[end]
    acc = coeff_zero(top_dom)
    for i in 1:T.total_degree
        c_top = embed_element(T.total_embedding, flat_coords[i])
        acc = coeff_add(top_dom, acc, coeff_mul(top_dom, c_top, T.product_basis[i]))
    end
    return acc
end

"""
    verify_extension_tower(T::ExtensionTower) -> NamedTuple

Independently verifies an `ExtensionTower`:
- Each step extension passes `verify_extension`.
- Each step embedding and the composed `total_embedding` pass `verify_field_embedding`.
- Tower degree formula `[K_r : K_0] == ∏ [K_i : K_{i-1}]` and `length(product_basis) == total_degree`.
- Every product basis element `b_j` has flattened coordinates equal to the `j`-th unit vector `e_j`
  and round-trips losslessly through `tower_reconstruct(T, tower_coordinates(T, b_j)) == b_j`.
"""
function verify_extension_tower(T::ExtensionTower)
    K0 = T.domains[1]
    top_dom = T.domains[end]
    checks = Dict{Symbol, Bool}()
    checks[:all_steps_verified] = all(L -> verify_extension(L).is_field_verified, T.steps)
    checks[:step_embeddings_verified] = all(e -> verify_field_embedding(e).verified, T.step_embeddings)
    checks[:total_embedding_verified] = verify_field_embedding(T.total_embedding).verified
    checks[:degree_formula] = (T.total_degree == prod(T.step_degrees) && length(T.product_basis) == T.total_degree)

    unit_ok = true
    roundtrip_ok = true
    for j in 1:T.total_degree
        bj = T.product_basis[j]
        cs = tower_coordinates(T, bj)
        for i in 1:T.total_degree
            expected = (i == j) ? coeff_one(K0) : coeff_zero(K0)
            if !coeff_equal(K0, cs[i], expected)
                unit_ok = false
            end
        end
        if !coeff_equal(top_dom, tower_reconstruct(T, cs), bj)
            roundtrip_ok = false
        end
    end
    checks[:product_basis_unit_coordinates] = unit_ok
    checks[:product_basis_roundtrip] = roundtrip_ok

    ok = all(values(checks))
    return (verified = ok, total_degree = T.total_degree, step_degrees = T.step_degrees,
            checks = checks,
            reason = ok ? "Independently verified extension tower $(T.name) of total degree $(T.total_degree)." :
                          "Extension tower verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 4. Generic Minimal Polynomial of Algebraic Elements (Relative to Base Field)
# ---------------------------------------------------------------------------

"""
    AlgebraicMinimalPolyResult{D<:CoefficientDomain, C}

Result of computing the exact minimal polynomial `m_{a, K}(x) ∈ K[x]` of an algebraic
element `a ∈ L` relative to base field `K` (either in a simple extension `L/K` or an
`ExtensionTower` `M/L/K`), via GEN4C exact linear dependence on `1, a, a^2, ...`.
"""
struct AlgebraicMinimalPolyResult{D<:CoefficientDomain, C}
    status::Symbol                              # :SUCCESS, :INVALID_INPUT, :UNSUPPORTED
    element::Any
    extension_name::String
    base_domain::D
    embedding::FieldEmbedding
    polynomial::Union{Nothing, UnivariatePolynomial{D, C}}
    degree::Int
    extension_degree::Int
    verified::Bool
    verification_checks::Dict{Symbol, Bool}
    reason::String
end

function _eval_poly_in_ext(
        p::UnivariatePolynomial{D, C},
        emb::FieldEmbedding,
        a) where {D, C}
    target = emb.target_domain
    return poly_eval_algebra(
        p,
        (u, v) -> coeff_add(target, u, v),
        (u, v) -> coeff_mul(target, u, v),
        coeff_zero(target),
        coeff_one(target),
        c -> embed_element(emb, c),
        a
    )
end

"""
    algebraic_minimal_polynomial(a::AlgebraicExtensionElement;
        tower=nothing, base_field=nothing, var=:x) -> AlgebraicMinimalPolyResult

Computes the exact monic minimal polynomial `m_{a, K}(x) ∈ K[x]` of `a` relative to `K`:
- If `tower === nothing` and `base_field === nothing`: uses `K = a.extension.base_domain`
  (simple extension `L/K`).
- If `base_field == effective_coefficient_domain(a.extension)`: returns `x - a` (degree 1
  over `L` itself!).
- If `tower !== nothing`: uses `K = tower.domains[1]` (or any intermediate domain in `tower`
  matching `base_field`), flattening coordinates via `tower_coordinates`!
- Uses GEN4C `solve_exact_linear_system` on coordinate vectors of `1, a, a^2, ...` to find
  the FIRST `d >= 1` with linear dependence, and independently verifies monicity,
  annihilation `m(a) == 0`, strict linear independence of `{1, a, ..., a^{d-1}}`,
  and `d | [L : K]`.
"""
function algebraic_minimal_polynomial(
        a::AlgebraicExtensionElement;
        tower::Union{Nothing, ExtensionTower} = nothing,
        base_field::Union{Nothing, CoefficientDomain} = nothing,
        var::Symbol = :x)
    L = a.extension
    DL = effective_coefficient_domain(L)

    # Case 1: relative to L itself (m_{a, L}(x) = x - a)
    if base_field !== nothing && base_field == DL
        P = univariate_polynomial_ring(DL, var)
        x = generator(P)
        mp = x - poly_const(P, a)
        emb = identity_embedding(DL)
        checks = Dict{Symbol, Bool}(
            :monic => poly_is_monic(mp),
            :annihilates => coeff_iszero(DL, _eval_poly_in_ext(mp, emb, a)),
            :strict_minimality_basis_independent => true,
            :divides_extension_degree => true,
            :base_field_bound => (mp.ring.domain == DL)
        )
        return AlgebraicMinimalPolyResult{typeof(DL), coeff_type(DL)}(
            :SUCCESS, a, L.name, DL, emb, mp, 1, 1, all(values(checks)), checks,
            "Minimal polynomial of $(a) over $(L.name) itself is $(mp) (degree 1).")
    end

    # Determine effective (K, emb, ext_deg, coord_fn)
    K = nothing
    emb = nothing
    ext_deg = 0
    coord_fn = nothing

    if tower !== nothing
        # Find which level in tower matches base_field (default: bottom domain tower.domains[1])
        target_K = base_field === nothing ? tower.domains[1] : base_field
        idx = findfirst(dom -> dom == target_K, tower.domains)
        idx === nothing &&
            throw(ArgumentError("Specified base_field '$(coeff_domain_name(target_K))' does not appear in tower '$(tower.name)'."))
        tower.domains[end] == DL ||
            throw(ArgumentError("Element belongs to '$(L.name)', which is not the top domain of tower '$(tower.name)'."))
        if idx == length(tower.domains)
            return algebraic_minimal_polynomial(a; base_field=DL, var=var)
        end
        sub_tower = (idx == 1) ? tower : extension_tower(tower.steps[idx:end])
        K = sub_tower.domains[1]
        emb = sub_tower.total_embedding
        ext_deg = sub_tower.total_degree
        coord_fn = v -> tower_coordinates(sub_tower, v)
    else
        K = L.base_domain
        if base_field !== nothing && base_field != K
            throw(ArgumentError("Base field '$(coeff_domain_name(base_field))' is neither '$(coeff_domain_name(K))' nor '$(L.name)'; pass an ExtensionTower for multi-step relative base fields."))
        end
        emb = canonical_embedding(L; target_domain=DL)
        ext_deg = L.degree
        pb = power_basis(L)
        coord_fn = v -> ext_coordinates(pb, v)
    end

    CK = coeff_type(K)
    P = univariate_polynomial_ring(K, var)

    powers = Any[ext_one(L)]
    cols = Vector{Vector{CK}}([CK[coeff_coerce(K, x) for x in coord_fn(powers[1])]])

    for deg in 1:ext_deg
        next_pow = powers[end] * a
        bvec = CK[coeff_coerce(K, x) for x in coord_fn(next_pow)]

        # Solve Σ_{j=0}^{deg-1} c_j * coord(a^j) = coord(a^deg) via GEN4C
        M = Matrix{CK}(undef, ext_deg, deg)
        for j in 1:deg, i in 1:ext_deg
            M[i, j] = cols[j][i]
        end
        unks = [ScalarUnknown("c_$(k)", K; scope_id="alg_minpoly") for k in 0:(deg - 1)]
        sys = ExactLinearSystem{typeof(K), CK}(K, M, bvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres = solve_exact_linear_system(sys)

        if lres.status == :UNIQUE_SOLUTION
            # a^deg - Σ c_j a^j = 0 => m(x) = x^deg + Σ (-c_j) x^j
            cs = CK[coeff_neg(K, lres.solution_space.particular[j]) for j in 1:deg]
            push!(cs, coeff_one(K))
            mp = univariate_poly(P, cs)

            # Independent verification
            checks = Dict{Symbol, Bool}()
            checks[:monic] = poly_is_monic(mp)
            checks[:base_field_bound] = (mp.ring.domain == K)
            checks[:annihilates] = coeff_iszero(DL, _eval_poly_in_ext(mp, emb, a))
            checks[:strict_minimality_basis_independent] = (lres.solution_space.rank == deg)
            checks[:divides_extension_degree] = (mod(ext_deg, deg) == 0)
            all_ok = all(values(checks))
            return AlgebraicMinimalPolyResult{typeof(K), CK}(
                :SUCCESS, a, L.name, K, emb, mp, deg, ext_deg, all_ok, checks,
                all_ok ? "Exact minimal polynomial of $(a) over $(coeff_domain_name(K)) is $(mp) (deg=$(deg), [L:K]=$(ext_deg))." :
                         "Minimal polynomial verification failed: $(checks)")
        end

        push!(powers, next_pow)
        push!(cols, bvec)
    end

    return AlgebraicMinimalPolyResult{typeof(K), CK}(
        :INVALID_INPUT, a, L.name, K, emb, nothing, -1, ext_deg, false, Dict{Symbol, Bool}(),
        "Unexpected: no linear dependence found up to extension degree $(ext_deg).")
end

"""
    verify_algebraic_minimal_polynomial(res::AlgebraicMinimalPolyResult; tower=nothing) -> NamedTuple

Independently verifies an `AlgebraicMinimalPolyResult` WITHOUT trusting `res.verified`:
1. Checks `m` is monic over `res.base_domain` of degree `d >= 1` with `d | res.extension_degree`.
2. Re-evaluates `m(a)` in `L` via `res.embedding` and confirms `m(a) == 0`.
3. Independently checks strict linear independence of `1, a, ..., a^{d-1}` over `K`
   via GEN4C `solve_exact_linear_system` on the homogeneous system `M * c = 0` (must have
   trivial nullspace, i.e., `rank == d`).
"""
function verify_algebraic_minimal_polynomial(
        res::AlgebraicMinimalPolyResult{D, C};
        tower::Union{Nothing, ExtensionTower} = nothing) where {D, C}
    checks = Dict{Symbol, Bool}()
    if res.status != :SUCCESS || res.polynomial === nothing
        return (verified = false, checks = checks, reason = "Result status is $(res.status).")
    end
    mp = res.polynomial
    K = res.base_domain
    a = res.element
    L = a.extension
    DL = effective_coefficient_domain(L)
    d = poly_degree(mp)

    checks[:monic] = poly_is_monic(mp)
    checks[:positive_degree] = (d >= 1 && d == res.degree)
    checks[:base_field_bound] = (mp.ring.domain == K)
    checks[:divides_extension_degree] = (res.extension_degree >= d && mod(res.extension_degree, d) == 0)
    checks[:annihilates] = coeff_iszero(DL, _eval_poly_in_ext(mp, res.embedding, a))

    # Independently check linear independence of {1, a, ..., a^{d-1}}
    if K == DL
        checks[:strict_minimality_basis_independent] = (d == 1)
    else
        coord_fn = if tower !== nothing
            idx = findfirst(dom -> dom == K, tower.domains)
            sub_t = (idx == 1) ? tower : extension_tower(tower.steps[idx:end])
            v -> tower_coordinates(sub_t, v)
        else
            pb = power_basis(L)
            v -> ext_coordinates(pb, v)
        end
        n = res.extension_degree
        M = Matrix{C}(undef, n, d)
        pw = ext_one(L)
        for j in 1:d
            cs = coord_fn(pw)
            for i in 1:n
                M[i, j] = coeff_coerce(K, cs[i])
            end
            if j < d
                pw = pw * a
            end
        end
        bzero = C[coeff_zero(K) for _ in 1:n]
        unks = [ScalarUnknown("v_$(k)", K; scope_id="verify_minpoly") for k in 1:d]
        sys = ExactLinearSystem{D, C}(K, M, bzero, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres = solve_exact_linear_system(sys)
        checks[:strict_minimality_basis_independent] = (lres.status == :UNIQUE_SOLUTION && lres.solution_space.rank == d)
    end

    ok = all(values(checks))
    return (verified = ok, checks = checks,
            reason = ok ? "Independently verified minimal polynomial $(mp) of degree $(d) over $(coeff_domain_name(K))." :
                          "Minimal polynomial independent verification failed: $(checks)")
end
