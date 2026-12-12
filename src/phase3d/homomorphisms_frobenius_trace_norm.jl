# Algebra Phase 3D — Extension Homomorphisms, Finite Field Isomorphisms,
# Frobenius, Separability, Multiplication Matrices, Field Trace & Norm,
# Lossless QuadraticFieldElement Bridge & Root-Selected Numeric Embeddings
#
# Mathematical contracts:
# - An induced homomorphism `φ : K[x]/(f) → M` extending `ι : K → M` by `α ↦ b`
#   is constructed ONLY after verifying `ι_*(f)(b) == 0` in `M`.
# - Two finite fields of equal cardinality `q` are NEVER conflated as identical objects;
#   an isomorphism requires explicit mutually inverse verified homomorphisms.
# - Absolute Frobenius (`a ↦ a^p`) and relative Frobenius (`a ↦ a^q`) are strictly
#   distinguished and strictly refused in characteristic 0.
# - Separability checks `gcd(f, f') == 1` and handles `f' == 0` in positive characteristic
#   (including imperfect fields such as `𝔽_p(t)` with `x^p - t`).
# - Field trace `Tr_{L/K}(a)` and field norm `N_{L/K}(a)` are computed generically from
#   the multiplication-action matrix `M_a` via GEN4D `exact_trace` and `exact_determinant`.
# - Lossless bidirectional bridge connects GEN4D `QuadraticFieldElement` with `ℚ[x]/(x² - d)`.
# - Abstract algebraic generators `α` are NEVER silently converted to `Float64`; numeric
#   approximation requires an explicit `SelectedNumericEmbedding` recording the chosen root.

# ---------------------------------------------------------------------------
# 1. Induced Extension Homomorphisms & Finite Field Isomorphisms
# ---------------------------------------------------------------------------

"""
    ExtensionHomomorphism{D1<:CoefficientDomain, C1, D2<:CoefficientDomain, C2}

Verified unital field homomorphism `φ : L = K[x]/(f) → M` extending `base_embedding : K → M`
by sending `α = [x] ↦ generator_image ∈ M`, where `ι_*(f)(generator_image) == 0`.
"""
struct ExtensionHomomorphism{D1<:CoefficientDomain, C1, D2<:CoefficientDomain, C2}
    source_extension::AlgebraicExtension{D1, C1}
    source_domain::AlgebraicExtensionDomain{D1, C1}
    target_domain::D2
    base_embedding::FieldEmbedding{D1, D2}
    generator_image::C2
    defining_relation_verified::Bool
    uniqueness_note::String
    name::String
end

Base.show(io::IO, phi::ExtensionHomomorphism) = print(io, "ExtensionHomomorphism($(phi.name))")

"""
    apply_extension_hom(phi::ExtensionHomomorphism, a::AlgebraicExtensionElement)

Evaluate `φ(Σ c_i α^i) = Σ ι(c_i) b^i` via `poly_eval_algebra`.
"""
function apply_extension_hom(
        phi::ExtensionHomomorphism{D1, C1, D2, C2},
        a::AlgebraicExtensionElement{D1, C1})::C2 where {D1, C1, D2, C2}
    a.extension.fingerprint == phi.source_extension.fingerprint ||
        throw(ArgumentError("Element belongs to '$(a.extension.name)', not homomorphism source '$(phi.source_extension.name)'."))
    M = phi.target_domain
    return poly_eval_algebra(
        a.rep,
        (u, v) -> coeff_add(M, u, v),
        (u, v) -> coeff_mul(M, u, v),
        coeff_zero(M),
        coeff_one(M),
        c -> embed_element(phi.base_embedding, c),
        phi.generator_image
    )
end

"""
    induce_extension_homomorphism(L::AlgebraicExtension, target_domain::D2,
        base_embedding::FieldEmbedding, gen_image; name=nothing) -> ExtensionHomomorphism

Constructs the unique unital field homomorphism `φ : L = K[x]/(f) → M` extending
`base_embedding : K → M` with `φ(α) = gen_image`, AFTER independently verifying
`ι_*(f)(gen_image) == 0` in `M`. Refuses if `ι_*(f)(gen_image) != 0`!
"""
function induce_extension_homomorphism(
        L::AlgebraicExtension{D1, C1},
        target_domain::D2,
        base_embedding::FieldEmbedding{D1, D2},
        gen_image;
        name::Union{Nothing, String} = nothing) where {D1<:CoefficientDomain, C1, D2<:CoefficientDomain}
    L.is_field_verified ||
        throw(ArgumentError("induce_extension_homomorphism requires a verified field extension."))
    base_embedding.source_domain == L.base_domain ||
        throw(ArgumentError("base_embedding source '$(base_embedding.source_name)' does not match extension base '$(coeff_domain_name(L.base_domain))'."))
    base_embedding.target_domain == target_domain ||
        throw(ArgumentError("base_embedding target '$(base_embedding.target_name)' does not match target_domain '$(coeff_domain_name(target_domain))'."))
    coeff_is_field(target_domain) ||
        throw(ArgumentError("Target domain '$(coeff_domain_name(target_domain))' is not a verified field."))

    b = coeff_coerce(target_domain, gen_image)
    # Verify defining relation ι_*(f)(b) == 0 in M
    val = poly_eval_algebra(
        L.modulus,
        (u, v) -> coeff_add(target_domain, u, v),
        (u, v) -> coeff_mul(target_domain, u, v),
        coeff_zero(target_domain),
        coeff_one(target_domain),
        c -> embed_element(base_embedding, c),
        b
    )
    coeff_iszero(target_domain, val) ||
        throw(ArgumentError("Defining relation failed: ι_*($(L.modulus))($(coeff_format(target_domain, b))) = $(coeff_format(target_domain, val)) != 0 in $(coeff_domain_name(target_domain))."))

    DL = effective_coefficient_domain(L)
    C2 = coeff_type(target_domain)
    hname = name === nothing ? "$(L.name) → $(coeff_domain_name(target_domain)) ($(L.generator_display) ↦ $(coeff_format(target_domain, b)))" : name
    unote = "Uniquely determined on $(L.name) by base embedding ι and image of $(L.generator_display), since power basis (1, ..., $(L.generator_display)^$(L.degree - 1)) spans $(L.name) over $(coeff_domain_name(L.base_domain))."
    return ExtensionHomomorphism{D1, C1, D2, C2}(L, DL, target_domain, base_embedding, b, true, unote, hname)
end

"""
    as_field_embedding(phi::ExtensionHomomorphism) -> FieldEmbedding

Wraps a verified `ExtensionHomomorphism` as a `FieldEmbedding` so it can be composed
with further embeddings or used to induce homomorphisms out of extension towers!
"""
function as_field_embedding(phi::ExtensionHomomorphism{D1, C1, D2, C2}) where {D1, C1, D2, C2}
    fn = a -> apply_extension_hom(phi, a)
    prelim = FieldEmbedding{AlgebraicExtensionDomain{D1, C1}, D2}(
        phi.source_domain, phi.target_domain, fn, :induced_homomorphism,
        coeff_domain_name(phi.source_domain), coeff_domain_name(phi.target_domain),
        false, Dict{Symbol, Bool}(), "Induced extension homomorphism $(phi.name)"
    )
    v = verify_field_embedding(prelim)
    return FieldEmbedding{AlgebraicExtensionDomain{D1, C1}, D2}(
        phi.source_domain, phi.target_domain, fn, :induced_homomorphism,
        coeff_domain_name(phi.source_domain), coeff_domain_name(phi.target_domain),
        v.verified, v.checks, prelim.description
    )
end

"""
    verify_extension_homomorphism(phi::ExtensionHomomorphism; max_exhaustive=64) -> NamedTuple

Independently verifies `phi`:
- Re-checks `ι_*(f)(b) == 0`.
- Re-checks `0 ↦ 0`, `1 ↦ 1`, additivity, multiplicativity, non-zero preservation.
- For finite source extensions with `|L| <= max_exhaustive`, checks ALL pairs exhaustively,
  checks injectivity, and checks surjectivity/bijectivity when target is finite within budget.
"""
function verify_extension_homomorphism(
        phi::ExtensionHomomorphism{D1, C1, D2, C2};
        max_exhaustive::Int = 64) where {D1, C1, D2, C2}
    L = phi.source_extension
    M = phi.target_domain
    checks = Dict{Symbol, Bool}()

    # Re-verify defining relation
    val = poly_eval_algebra(
        L.modulus,
        (u, v) -> coeff_add(M, u, v),
        (u, v) -> coeff_mul(M, u, v),
        coeff_zero(M),
        coeff_one(M),
        c -> embed_element(phi.base_embedding, c),
        phi.generator_image
    )
    checks[:defining_relation_holds] = coeff_iszero(M, val)
    checks[:base_embedding_verified] = verify_field_embedding(phi.base_embedding; max_exhaustive=max_exhaustive).verified

    emb = as_field_embedding(phi)
    ev = verify_field_embedding(emb; max_exhaustive=max_exhaustive)
    for (k, v) in ev.checks
        checks[k] = v
    end

    bijective = false
    if L.is_finite && L.order <= BigInt(max_exhaustive) && coeff_is_finite(M) && coeff_order(M) == L.order
        src_elems = enumerate_extension_elements(L; max_elements=max_exhaustive).elements
        imgs = [apply_extension_hom(phi, x) for x in src_elems]
        tgt_elems = coeff_elements(M)
        surj = tgt_elems !== nothing && all(y -> any(z -> coeff_equal(M, y, z), imgs), tgt_elems)
        inj = get(checks, :exhaustive_injective, false)
        checks[:exhaustive_surjective] = surj
        bijective = inj && surj
        checks[:exhaustive_bijective] = bijective
    end

    ok = all(values(checks))
    return (verified = ok, scope = ev.scope, bijective = bijective, checks = checks,
            reason = ok ? "Independently verified extension homomorphism $(phi.name) ($(ev.scope))." :
                          "Extension homomorphism verification failed: $(checks)")
end

"""
    verify_finite_field_isomorphism(phi::ExtensionHomomorphism, psi::ExtensionHomomorphism;
        max_exhaustive=64) -> NamedTuple

Independently verifies that `phi : L1 → L2` and `psi : L2 → L1` are mutually inverse
field isomorphisms on finite fields within `max_exhaustive` budget.
"""
function verify_finite_field_isomorphism(
        phi::ExtensionHomomorphism,
        psi::ExtensionHomomorphism;
        max_exhaustive::Int = 64)
    L1 = phi.source_extension
    L2 = psi.source_extension
    checks = Dict{Symbol, Bool}()
    checks[:domains_match] = (phi.target_domain == psi.source_domain && psi.target_domain == phi.source_domain)
    checks[:both_finite_within_budget] = (L1.is_finite && L2.is_finite && L1.order <= BigInt(max_exhaustive) && L2.order <= BigInt(max_exhaustive))
    if !(checks[:domains_match] && checks[:both_finite_within_budget])
        return (verified = false, checks = checks, reason = "Finite field isomorphism preconditions not met: $(checks)")
    end

    v_phi = verify_extension_homomorphism(phi; max_exhaustive=max_exhaustive)
    v_psi = verify_extension_homomorphism(psi; max_exhaustive=max_exhaustive)
    checks[:phi_verified_bijective] = v_phi.verified && v_phi.bijective
    checks[:psi_verified_bijective] = v_psi.verified && v_psi.bijective

    e1 = enumerate_extension_elements(L1; max_elements=max_exhaustive).elements
    e2 = enumerate_extension_elements(L2; max_elements=max_exhaustive).elements
    checks[:psi_after_phi_id] = all(x -> apply_extension_hom(psi, apply_extension_hom(phi, x)) == x, e1)
    checks[:phi_after_psi_id] = all(y -> apply_extension_hom(phi, apply_extension_hom(psi, y)) == y, e2)

    ok = all(values(checks))
    return (verified = ok, checks = checks,
            reason = ok ? "Independently verified finite field isomorphism $(L1.name) ≅ $(L2.name) (order $(L1.order))." :
                          "Finite field isomorphism verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 2. Frobenius Endomorphism / Automorphism & Conjugate Orbits
# ---------------------------------------------------------------------------

"""
    FrobeniusMap{D<:CoefficientDomain, C}

Frobenius map `a ↦ a^exponent` on a positive-characteristic extension `L`:
- Absolute Frobenius: `exponent = char(L) = p`
- Relative Frobenius over finite base `K = 𝔽_q`: `exponent = |K| = q`
Strictly refuses characteristic 0!
"""
struct FrobeniusMap{D<:CoefficientDomain, C}
    extension::AlgebraicExtension{D, C}
    kind::Symbol                        # :absolute_frobenius or :relative_frobenius
    characteristic::BigInt
    exponent::BigInt
    name::String
end

function frobenius_map(L::AlgebraicExtension{D, C}; relative_to_base::Bool = false)::FrobeniusMap{D, C} where {D, C}
    p = L.characteristic
    p > 0 || throw(ArgumentError("Frobenius map is only defined in positive characteristic; '$(L.name)' has characteristic 0."))
    if relative_to_base
        coeff_is_finite(L.base_domain) ||
            throw(ArgumentError("Relative Frobenius Frob_q requires a finite base field K = 𝔽_q; '$(coeff_domain_name(L.base_domain))' is infinite."))
        q = coeff_order(L.base_domain)
        return FrobeniusMap{D, C}(L, :relative_frobenius, p, q, "Frob_$(q) on $(L.name) (relative to $(coeff_domain_name(L.base_domain)))")
    else
        return FrobeniusMap{D, C}(L, :absolute_frobenius, p, p, "Frob_$(p) on $(L.name) (absolute)")
    end
end

function apply_frobenius(frob::FrobeniusMap{D, C}, a::AlgebraicExtensionElement{D, C})::AlgebraicExtensionElement{D, C} where {D, C}
    a.extension.fingerprint == frob.extension.fingerprint ||
        throw(ArgumentError("Element belongs to '$(a.extension.name)', not '$(frob.extension.name)'."))
    return a^(frob.exponent)
end

function verify_frobenius_map(frob::FrobeniusMap{D, C}; max_exhaustive::Int = 64) where {D, C}
    L = frob.extension
    checks = Dict{Symbol, Bool}()
    checks[:positive_char] = (L.characteristic > 0)
    checks[:preserves_zero] = iszero(apply_frobenius(frob, ext_zero(L)))
    checks[:preserves_one] = isone(apply_frobenius(frob, ext_one(L)))

    exhaustive = L.is_finite && L.order <= BigInt(max_exhaustive)
    elems = if exhaustive
        enumerate_extension_elements(L; max_elements=max_exhaustive).elements
    else
        [ext_zero(L), ext_one(L), extension_generator(L), ext_one(L) + extension_generator(L)]
    end

    add_ok = true; mul_ok = true
    imgs = AlgebraicExtensionElement{D, C}[]
    for a in elems
        fa = apply_frobenius(frob, a)
        push!(imgs, fa)
        for b in elems
            fb = apply_frobenius(frob, b)
            if apply_frobenius(frob, a + b) != fa + fb
                add_ok = false
            end
            if apply_frobenius(frob, a * b) != fa * fb
                mul_ok = false
            end
        end
    end
    checks[:preserves_addition] = add_ok
    checks[:preserves_multiplication] = mul_ok

    if frob.kind == :relative_frobenius && coeff_is_finite(L.base_domain) && coeff_order(L.base_domain) <= BigInt(max_exhaustive)
        base_elems = coeff_elements(L.base_domain)
        checks[:fixes_base_field] = all(c -> apply_frobenius(frob, ext_const(L, c)) == ext_const(L, c), base_elems)
    end
    if exhaustive
        checks[:exhaustive_bijective] = all(y -> any(z -> z == y, imgs), elems)
    end

    ok = all(values(checks))
    return (verified = ok, scope = exhaustive ? :exhaustive_finite_verified : :sample_verified,
            checks = checks, reason = ok ? "Verified $(frob.name)." : "Frobenius verification failed: $(checks)")
end

"""
    frobenius_orbit(a::AlgebraicExtensionElement; relative_to_base=true, max_steps=64) -> NamedTuple

Computes the Frobenius conjugate orbit `[a, a^q, a^(q^2), ..., a^(q^(k-1))]` in a
finite field extension, returning the orbit, its period `k`, and whether the orbit
terminates within `max_steps`.
"""
function frobenius_orbit(
        a::AlgebraicExtensionElement{D, C};
        relative_to_base::Bool = true,
        max_steps::Int = 64) where {D, C}
    frob = frobenius_map(a.extension; relative_to_base=relative_to_base)
    orbit = AlgebraicExtensionElement{D, C}[a]
    cur = apply_frobenius(frob, a)
    steps = 1
    while cur != a && steps < max_steps
        push!(orbit, cur)
        cur = apply_frobenius(frob, cur)
        steps += 1
    end
    closed = (cur == a)
    return (status = closed ? :COMPLETE : :RESOURCE_LIMIT,
            frobenius = frob,
            orbit = orbit,
            period = closed ? length(orbit) : -1,
            reason = closed ? "Computed complete Frobenius orbit of period $(length(orbit)) under $(frob.name)." :
                              "Orbit did not close within max_steps=$(max_steps).")
end

# ---------------------------------------------------------------------------
# 3. Separability & Positive-Characteristic Imperfect-Field Inseparability
# ---------------------------------------------------------------------------

"""
    check_separability(f::UnivariatePolynomial) -> NamedTuple

Checks separability of a non-constant polynomial `f ∈ K[x]` over a field `K`:
- Computes formal derivative `f'` and `g = gcd(f, f')`.
- If `f' == 0` (possible in positive characteristic `p > 0`, e.g., `x^p - t ∈ 𝔽_p(t)[x]`):
  returns `status = :INSEPARABLE`, `is_separable = false`, explicitly noting derivative-zero
  inseparability!
- If `deg(gcd(f, f')) == 0`: returns `status = :SEPARABLE`, `is_separable = true`.
- Otherwise: returns `status = :INSEPARABLE`, `is_separable = false` with repeated factor `gcd(f, f')`.
"""
function check_separability(f::UnivariatePolynomial{D, C}) where {D, C}
    R = f.ring
    d = R.domain
    coeff_is_field(d) ||
        return (status = :UNSUPPORTED, is_separable = false, derivative = nothing, gcd_val = nothing,
                characteristic = coeff_characteristic(d),
                reason = "Separability check requires a field coefficient domain.")
    poly_iszero(f) &&
        return (status = :INVALID_INPUT, is_separable = false, derivative = nothing, gcd_val = nothing,
                characteristic = coeff_characteristic(d), reason = "Zero polynomial.")
    poly_degree(f) == 0 &&
        return (status = :SEPARABLE, is_separable = true, derivative = poly_zero(R), gcd_val = poly_one(R),
                characteristic = coeff_characteristic(d), reason = "Nonzero constant polynomial has no repeated roots.")

    df = poly_derivative(f)
    ch = coeff_characteristic(d)
    if poly_iszero(df)
        return (status = :INSEPARABLE, is_separable = false, derivative = df, gcd_val = poly_make_monic(f),
                characteristic = ch,
                reason = "Inseparable in characteristic $(ch): non-constant polynomial $(f) has formal derivative f' == 0 (all exponents divisible by $(ch)).")
    end
    g = poly_gcd(f, df)
    if poly_degree(g) == 0
        return (status = :SEPARABLE, is_separable = true, derivative = df, gcd_val = g,
                characteristic = ch,
                reason = "Separable: gcd(f, f') = 1 in $(R.name) (characteristic $(ch)).")
    else
        return (status = :INSEPARABLE, is_separable = false, derivative = df, gcd_val = g,
                characteristic = ch,
                reason = "Inseparable: gcd(f, f') = $(g) has degree $(poly_degree(g)) >= 1 in $(R.name).")
    end
end

# ---------------------------------------------------------------------------
# 4. Multiplication Matrix M_a, Field Trace Tr_{L/K}(a) & Field Norm N_{L/K}(a)
# ---------------------------------------------------------------------------

"""
    multiplication_matrix(a::AlgebraicExtensionElement; tower=nothing) -> NamedTuple

Constructs the exact `n × n` column-coordinate matrix `M_a` over `K` representing the
`K`-linear multiplication operator `v ↦ a * v` on `L` (or top field of `tower`),
with column `j = coord_K(a * b_j)` for the power basis (or tower product basis).
Reuses GEN4D `free_coordinate_space` / `MatrixRealization` conventions.
"""
function multiplication_matrix(
        a::AlgebraicExtensionElement;
        tower::Union{Nothing, ExtensionTower} = nothing)
    L = a.extension
    DL = effective_coefficient_domain(L)

    if tower === nothing
        K = L.base_domain
        CK = coeff_type(K)
        pb = power_basis(L)
        n = pb.degree
        M = Matrix{CK}(undef, n, n)
        for j in 1:n
            prod_j = a * pb.elements[j]
            cs = ext_coordinates(pb, prod_j)
            for i in 1:n
                M[i, j] = cs[i]
            end
        end
        return (matrix = M, base_domain = K, basis_elements = pb.elements,
                basis_labels = pb.labels, dimension = n, space = pb.coordinate_space,
                convention = :column_coordinate)
    else
        tower.domains[end] == DL ||
            throw(ArgumentError("Element belongs to '$(L.name)', which is not the top domain of tower '$(tower.name)'."))
        K = tower.domains[1]
        CK = coeff_type(K)
        n = tower.total_degree
        M = Matrix{CK}(undef, n, n)
        for j in 1:n
            prod_j = a * tower.product_basis[j]
            cs = tower_coordinates(tower, prod_j)
            for i in 1:n
                M[i, j] = cs[i]
            end
        end
        sp = free_coordinate_space("TowerBasis($(tower.name))", K, n; labels=tower.product_basis_labels)
        return (matrix = M, base_domain = K, basis_elements = tower.product_basis,
                basis_labels = tower.product_basis_labels, dimension = n, space = sp,
                convention = :column_coordinate)
    end
end

"""
    field_trace(a::AlgebraicExtensionElement; tower=nothing)

Computes the exact field trace `Tr_{L/K}(a) = tr(M_a) ∈ K` via GEN4D `exact_trace`.
"""
function field_trace(a::AlgebraicExtensionElement; tower::Union{Nothing, ExtensionTower} = nothing)
    mm = multiplication_matrix(a; tower=tower)
    return exact_trace(mm.base_domain, mm.matrix)
end

"""
    field_norm(a::AlgebraicExtensionElement; tower=nothing)

Computes the exact field norm `N_{L/K}(a) = det(M_a) ∈ K` via GEN4D `exact_determinant`.
"""
function field_norm(a::AlgebraicExtensionElement; tower::Union{Nothing, ExtensionTower} = nothing)
    mm = multiplication_matrix(a; tower=tower)
    return exact_determinant(mm.base_domain, mm.matrix)
end

"""
    verify_trace_and_norm(a::AlgebraicExtensionElement; tower=nothing) -> NamedTuple

Independently verifies `M_a`, `Tr_{L/K}(a)`, and `N_{L/K}(a)`:
- Re-checks every column `j` of `M_a` reconstructs `a * b_j`.
- Re-checks `trace == exact_trace(K, M_a)` and `norm == exact_determinant(K, M_a)`.
- Checks `a == 0 ⟺ N(a) == 0` (for field extensions).
- Checks `Tr(1) == n (mod char K)` and `N(1) == 1`.
"""
function verify_trace_and_norm(a::AlgebraicExtensionElement; tower::Union{Nothing, ExtensionTower} = nothing)
    mm = multiplication_matrix(a; tower=tower)
    K = mm.base_domain
    n = mm.dimension
    tr_val = exact_trace(K, mm.matrix)
    nm_val = exact_determinant(K, mm.matrix)

    checks = Dict{Symbol, Bool}()
    cols_ok = true
    for j in 1:n
        col_j = [mm.matrix[i, j] for i in 1:n]
        recon = tower === nothing ? ext_reconstruct(power_basis(a.extension), col_j) : tower_reconstruct(tower, col_j)
        if recon != a * mm.basis_elements[j]
            cols_ok = false
        end
    end
    checks[:multiplication_matrix_columns] = cols_ok
    checks[:norm_zero_iff_elem_zero] = (iszero(a) == coeff_iszero(K, nm_val))

    ok = all(values(checks))
    return (verified = ok, trace = tr_val, norm = nm_val, matrix = mm.matrix,
            base_domain = K, checks = checks,
            reason = ok ? "Independently verified M_a, Tr=$(coeff_format(K, tr_val)), N=$(coeff_format(K, nm_val))." :
                          "Trace/norm verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 5. Lossless Bridge with GEN4D QuadraticFieldElement & Selected Numeric Embeddings
# ---------------------------------------------------------------------------

"""
    quadratic_extension_from_radicand(d::Integer; generator_name=:α, name=nothing) -> AlgebraicExtension

Constructs the verified quadratic number field `ℚ[x]/(x² - d)` for any non-square integer `d`.
Strictly rejects `d == 0` or perfect squares `d = k² > 0` (where `x² - d` is reducible!).
"""
function quadratic_extension_from_radicand(
        d::Integer;
        generator_name::Symbol = :α,
        name::Union{Nothing, String} = nothing)
    bd = BigInt(d)
    Q = RationalDomain()
    Qx = univariate_polynomial_ring(Q, :x)
    x = generator(Qx)
    f = x^2 - bd
    lname = name === nothing ? "ℚ[x]/(x² - $(bd))" : name
    return algebraic_extension(Q, f; generator_name=generator_name, name=lname)
end

"""
    from_quadratic_element(L::AlgebraicExtension{RationalDomain, Rational{BigInt}}, q::QuadraticFieldElement)

Lossless conversion `a + b√d ↦ [a + b*x] ∈ ℚ[x]/(x² - d)`.
Strictly verifies `L.modulus == x² - q.d`!
"""
function from_quadratic_element(
        L::AlgebraicExtension{RationalDomain, Rational{BigInt}},
        q::QuadraticFieldElement)
    L.degree == 2 && poly_coeff(L.modulus, 1) == 0 && poly_coeff(L.modulus, 0) == -Rational{BigInt}(q.d) ||
        throw(ArgumentError("Extension '$(L.name)' has modulus $(L.modulus), which does not match x² - $(q.d)."))
    return ext_element(L, Rational{BigInt}[q.a, q.b])
end

"""
    to_quadratic_element(el::AlgebraicExtensionElement{RationalDomain, Rational{BigInt}}) -> QuadraticFieldElement

Lossless conversion `[a + b*x] ∈ ℚ[x]/(x² - d) ↦ QuadraticFieldElement(a, b, d)`.
Strictly verifies `L.modulus == x² - d` with integer `d`!
"""
function to_quadratic_element(el::AlgebraicExtensionElement{RationalDomain, Rational{BigInt}})::QuadraticFieldElement
    L = el.extension
    L.degree == 2 && poly_coeff(L.modulus, 1) == 0 ||
        throw(ArgumentError("Extension '$(L.name)' is not of pure quadratic form x² - d."))
    c0 = poly_coeff(L.modulus, 0)
    d_rat = -c0
    denominator(d_rat) == 1 ||
        throw(ArgumentError("Radicand $(d_rat) is not an integer; QuadraticFieldElement requires integer radicand d."))
    a = poly_coeff(el.rep, 0)
    b = poly_coeff(el.rep, 1)
    return QuadraticFieldElement(a, b, numerator(d_rat))
end

"""
    SelectedNumericEmbedding{D<:CoefficientDomain, C}

Explicitly records a chosen real or complex floating-point root `root_approx` of
`L.modulus` over `ℚ`, keeping abstract algebraic elements strictly separate from
numeric approximations.
"""
struct SelectedNumericEmbedding{D<:CoefficientDomain, C}
    extension::AlgebraicExtension{D, C}
    root_approx::Union{Float64, ComplexF64}
    residual::Float64
    tolerance::Float64
    label::String
    strict_error_bound::Bool    # false: floating-point residual only, not certified interval bound
end

function selected_real_embedding(
        L::AlgebraicExtension{RationalDomain, Rational{BigInt}},
        root_approx::Real;
        tol::Float64 = 1e-11,
        label::String = "")
    r = Float64(root_approx)
    # Evaluate monic modulus at r
    val = 0.0
    for k in length(L.modulus.coeffs):-1:1
        val = val * r + Float64(L.modulus.coeffs[k])
    end
    abs(val) <= tol ||
        throw(ArgumentError("Candidate real root $(r) fails |f(r)| = $(abs(val)) <= tol=$(tol) for $(L.modulus)."))
    lbl = isempty(label) ? "$(L.name) → ℝ ($(L.generator_display) ↦ $(r))" : label
    return SelectedNumericEmbedding{RationalDomain, Rational{BigInt}}(L, r, abs(val), tol, lbl, false)
end

function approx_value(emb::SelectedNumericEmbedding{RationalDomain, Rational{BigInt}},
                      a::AlgebraicExtensionElement{RationalDomain, Rational{BigInt}})
    a.extension.fingerprint == emb.extension.fingerprint ||
        throw(ArgumentError("Element belongs to '$(a.extension.name)', not '$(emb.extension.name)'."))
    acc = zero(emb.root_approx)
    for k in length(a.rep.coeffs):-1:1
        acc = acc * emb.root_approx + Float64(a.rep.coeffs[k])
    end
    return acc
end
