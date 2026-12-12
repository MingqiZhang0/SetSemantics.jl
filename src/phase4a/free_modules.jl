# Algebra Phase 4A — Finite-Rank Free Modules R^n (including R^0), Standard Bases,
# Coordinate Uniqueness, IBN Boundary, Universal Extension Property & Non-Free Obstructions.
#
# Mathematical contracts:
# - Left free module R^n: r · (a_1, ..., a_n) = (r*a_1, ..., r*a_n)
# - Right free module R^n: (a_1, ..., a_n) · r = (a_1*r, ..., a_n*r)
#   (Multiplication order is strictly preserved for noncommutative rings!)
# - R^0 is the singleton zero module {Any[]}, NEVER an empty carrier.
# - Explicitly distinguishes basis length `n` from invariant rank (IBN):
#     * nontrivial commutative unital ring -> :VERIFIED_IBN
#     * zero ring (0_R = 1_R) -> :REFUTED_ZERO_RING (R^m ≅ R^n ≅ 0 for all m, n!)
#     * general noncommutative ring -> :UNKNOWN_NONCOMMUTATIVE_IBN
# - Universal extension `extend_generator_map(F, M, images)` does NOT require `M`
#   to be free, does NOT require `images` to be linearly independent, and does NOT
#   require the resulting homomorphism to be injective.

"""
    FreeModuleBasisEvidence

Evidence record for a free module's basis, coordinate uniqueness, and IBN rank qualification.
"""
struct FreeModuleBasisEvidence
    module_id::UInt64
    side::Symbol
    basis::Vector{Any}
    basis_length::Int
    rank_uniqueness_status::Symbol      # :VERIFIED_IBN | :REFUTED_ZERO_RING | :UNKNOWN_NONCOMMUTATIVE_IBN
    coordinates_unique::Bool
    spanning_verified::Bool
    verified::Bool
    explanation::String
end

"""
    FreeModuleExtensionEvidence

Evidence record for the universal extension `f : F → M` of a generator map `e_i ↦ m_i`.
"""
struct FreeModuleExtensionEvidence
    hom::EffectiveModuleHom
    free_module::EffectiveModule
    target_module::EffectiveModule
    generator_images::Vector{Any}
    basis_agreement_verified::Bool
    hom_verification::Union{Nothing, ModuleHomomorphismEvidence}
    uniqueness_basis::String
    explanation::String
end

function _ibn_status(R::EffectiveScalarRing)::Symbol
    if R.is_zero_ring == :VERIFIED
        return :REFUTED_ZERO_RING
    elseif R.has_ibn == :VERIFIED
        return :VERIFIED_IBN
    elseif R.is_unital && R.is_commutative == :VERIFIED && R.is_zero_ring == :REFUTED
        return :VERIFIED_IBN
    else
        return :UNKNOWN_NONCOMMUTATIVE_IBN
    end
end

"""
    free_module(R::EffectiveScalarRing, n::Int; side=:left, name=nothing,
        enumerate_limit=4096, verify=false) -> EffectiveModule

Construct the finite-rank free `R`-module `R^n` (`side = :left` or `:right`, `n >= 0`).
- Elements are exact `Vector{Any}` of length `n` with entries valid in `R`.
- For `n == 0`, returns the singleton zero module with element `Any[]` (never empty!).
- If `R` is complete finite and `|R|^n <= enumerate_limit`, populates complete finite
  enumeration `elements`; otherwise sets `is_complete_finite = false` (avoiding blowup!).
"""
function free_module(
        R::EffectiveScalarRing,
        n::Int;
        side::Symbol = :left,
        name::Union{Nothing, String} = nothing,
        enumerate_limit::Int = 4096,
        verify::Bool = false)::EffectiveModule
    n >= 0 || throw(ArgumentError("Free module rank n must be >= 0, got $(n)"))
    side in (:left, :right) || throw(ArgumentError("free_module side must be :left or :right, got $(side)"))
    R.is_unital || throw(ArgumentError("Standard free module R^n requires a unital scalar ring R (got $(R.name))"))

    mname = name === nothing ? "$(R.name)^$(n)_$(side)" : name
    zero_vec = Any[R.zero for _ in 1:n]

    _valid(v) = (v isa AbstractVector && length(v) == n && all(x -> R.is_valid(x), v))
    function _eq(u, v)::Symbol
        for i in 1:n
            d = scalar_eq(R, u[i], v[i])
            d == :EQUAL || return d
        end
        return :EQUAL
    end
    _add(u, v) = Any[R.add(u[i], v[i]) for i in 1:n]
    _neg(u) = Any[R.neg(u[i]) for i in 1:n]
    _lsmul(r, u) = Any[R.mul(r, u[i]) for i in 1:n]
    _rsmul(u, r) = Any[R.mul(u[i], r) for i in 1:n]

    # Enumerate only when finite and |R|^n <= enumerate_limit
    elems = nothing
    is_comp = false
    if n == 0
        elems = Any[Any[]]
        is_comp = true
    elseif R.is_complete_finite && R.elements !== nothing
        rlen = BigInt(length(R.elements))
        total = rlen^n
        if total <= BigInt(enumerate_limit)
            tuples = _cartesian_tuples([R.elements for _ in 1:n])
            elems = Any[Any[t...] for t in tuples]
            is_comp = true
        end
    end

    # Standard basis e_1, ..., e_n
    std_basis = Any[]
    for i in 1:n
        ei = Any[j == i ? R.one : R.zero for j in 1:n]
        push!(std_basis, ei)
    end
    basis_labels = String["e_$(i)" for i in 1:n]

    meta = Dict{Symbol, Any}(
        :free_rank => n,
        :standard_basis => std_basis,
        :basis_labels => basis_labels,
        :ibn_status => _ibn_status(R),
        :is_free => true,
    )

    if side == :left
        return effective_left_module(R, mname;
            elements=elems, is_complete_finite=is_comp,
            is_valid=_valid, eq_decider=_eq,
            add=_add, neg=_neg, zero=zero_vec, action=_lsmul,
            kind=:free, metadata=meta, verify=verify)
    else
        return effective_right_module(R, mname;
            elements=elems, is_complete_finite=is_comp,
            is_valid=_valid, eq_decider=_eq,
            add=_add, neg=_neg, zero=zero_vec, action=_rsmul,
            kind=:free, metadata=meta, verify=verify)
    end
end

free_left_module(R::EffectiveScalarRing, n::Int; kwargs...) = free_module(R, n; side=:left, kwargs...)
free_right_module(R::EffectiveScalarRing, n::Int; kwargs...) = free_module(R, n; side=:right, kwargs...)

function _assert_free_module(F::EffectiveModule, label::String)
    (F.kind == :free || F.kind == :extension_module) && haskey(F.metadata, :standard_basis) ||
        throw(ArgumentError("$(label): module '$(F.name)' (kind=$(F.kind)) is NOT a qualified finite-rank free module."))
    return nothing
end

"""
    standard_basis(F::EffectiveModule) -> Vector{Any}

Return the ordered standard basis `[e₁, ..., e_n]` of a finite-rank free module `F`.
Refuses non-free modules!
"""
function standard_basis(F::EffectiveModule)::Vector{Any}
    _assert_free_module(F, "standard_basis")
    return copy(F.metadata[:standard_basis]::Vector{Any})
end

function free_basis_length(F::EffectiveModule)::Int
    _assert_free_module(F, "free_basis_length")
    return F.metadata[:free_rank]::Int
end

"""
    module_element(F::EffectiveModule, coords::AbstractVector)

Construct the element `Σ_i coords[i] · e_i` (left) or `Σ_i e_i · coords[i]` (right)
of free module `F`, validating coordinate length and scalar ring membership.
"""
function module_element(F::EffectiveModule, coords::AbstractVector)
    _assert_free_module(F, "module_element")
    n = free_basis_length(F)
    length(coords) == n ||
        throw(DimensionMismatch("Expected $(n) coordinates for $(F.name), got $(length(coords))"))
    R = module_scalar_ring(F)
    for (i, c) in enumerate(coords)
        R.is_valid(c) || throw(ArgumentError("Coordinate $(i) ($(repr(c))) is not valid in scalar ring $(R.name)"))
    end
    if F.kind == :extension_module && haskey(F.metadata, :reconstruct_fn)
        return F.metadata[:reconstruct_fn](coords)
    end
    return Any[c for c in coords]
end

"""
    coordinates(F::EffectiveModule, v) -> Vector{Any}

Extract the exact coordinates of `v ∈ F` with respect to `standard_basis(F)`.
"""
function coordinates(F::EffectiveModule, v)::Vector{Any}
    _assert_free_module(F, "coordinates")
    F.is_valid(v) || throw(ArgumentError("Element $(repr(v)) is not valid in $(F.name)"))
    if F.kind == :extension_module && haskey(F.metadata, :coord_fn)
        return Any[c for c in F.metadata[:coord_fn](v)]
    end
    return Any[c for c in v]
end

"""
    reconstruct_from_coordinates(F::EffectiveModule, coords::AbstractVector)

Explicitly reconstruct `Σ_i r_i e_i` (left) or `Σ_i e_i r_i` (right) using `F`'s module
addition and scalar action, independent of direct tuple/vector storage.
"""
function reconstruct_from_coordinates(F::EffectiveModule, coords::AbstractVector)
    _assert_free_module(F, "reconstruct_from_coordinates")
    basis = standard_basis(F)
    n = length(basis)
    length(coords) == n || throw(DimensionMismatch("Expected $(n) coordinates, got $(length(coords))"))
    R = module_scalar_ring(F)
    acc = F.zero
    for i in 1:n
        R.is_valid(coords[i]) || throw(ArgumentError("Coordinate $(i) invalid in $(R.name)"))
        term = F.side == :left ? mod_smul_left(F, coords[i], basis[i]) : mod_smul_right(F, basis[i], coords[i])
        acc = mod_add(F, acc, term)
    end
    return acc
end

"""
    verify_basis(F::EffectiveModule, basis::AbstractVector; budget=100_000) -> FreeModuleBasisEvidence

Verify that `basis` is a valid free basis of `F`:
1. Every basis element belongs to `F`.
2. For `standard_basis(F)` on `R^n`: verifies reconstruction `v = Σ c_i e_i` and coordinate
   uniqueness (modulo zero-ring degeneracy!).
3. For a general candidate basis on a complete finite module `F` over complete finite `R`:
   exhaustively checks that the linear combination map `R^k → F` is a bijection
   (both spanning AND unique coordinates!).
4. Explicitly records `rank_uniqueness_status` (`:VERIFIED_IBN`, `:REFUTED_ZERO_RING`,
   or `:UNKNOWN_NONCOMMUTATIVE_IBN`).
"""
function verify_basis(F::EffectiveModule, basis::AbstractVector; budget::Int = 100_000)::FreeModuleBasisEvidence
    F.side in (:left, :right) ||
        throw(ArgumentError("verify_basis requires a :left or :right module, got $(F.side)"))
    R = module_scalar_ring(F)
    k = length(basis)
    bvec = Any[b for b in basis]
    ibn = _ibn_status(R)

    for (i, b) in enumerate(bvec)
        if !F.is_valid(b)
            return FreeModuleBasisEvidence(F.module_id, F.side, bvec, k, ibn, false, false, false,
                "Candidate basis element $(i) ($(repr(b))) is not a valid element of $(F.name).")
        end
    end

    # Check if this is literally the standard basis of a free module R^n
    is_std = false
    if (F.kind == :free || F.kind == :extension_module) && haskey(F.metadata, :standard_basis)
        sb = F.metadata[:standard_basis]
        if length(sb) == k && all(i -> mod_eq(F, bvec[i], sb[i]) == :EQUAL, 1:k)
            is_std = true
        end
    end

    if is_std
        # Verify reconstruction of each standard basis vector and zero vector
        recon_ok = true
        for i in 1:k
            cs = coordinates(F, bvec[i])
            r_i = reconstruct_from_coordinates(F, cs)
            if mod_eq(F, r_i, bvec[i]) != :EQUAL
                recon_ok = false; break
            end
        end
        # On complete finite free module, also check every element reconstructs uniquely
        if recon_ok && F.is_complete_finite && F.elements !== nothing && length(F.elements) <= budget
            for v in F.elements
                cs = coordinates(F, v)
                if mod_eq(F, reconstruct_from_coordinates(F, cs), v) != :EQUAL
                    recon_ok = false; break
                end
            end
        end
        return FreeModuleBasisEvidence(
            F.module_id, F.side, bvec, k, ibn, recon_ok, recon_ok, recon_ok,
            recon_ok ? "Verified standard free basis of length $(k) for $(F.name) (rank_uniqueness=$(ibn))." :
                       "Standard basis reconstruction failed for $(F.name)."
        )
    end

    # General candidate basis on finite module: exhaustively test map R^k → F for bijection
    if F.is_complete_finite && F.elements !== nothing && R.is_complete_finite && R.elements !== nothing
        total_combos = BigInt(length(R.elements))^k
        if total_combos > BigInt(budget)
            return FreeModuleBasisEvidence(F.module_id, F.side, bvec, k, ibn, false, false, false,
                "Coordinate combination count $(total_combos) exceeds budget $(budget).")
        end
        combos = k == 0 ? [()] : _cartesian_tuples([R.elements for _ in 1:k])
        images = Any[]
        unique_ok = true
        for tup in combos
            acc = F.zero
            for i in 1:k
                term = F.side == :left ? mod_smul_left(F, tup[i], bvec[i]) : mod_smul_right(F, bvec[i], tup[i])
                acc = mod_add(F, acc, term)
            end
            # Check for duplicate image (non-unique coordinates!)
            for (prev_tup, prev_img) in images
                if mod_eq(F, acc, prev_img) == :EQUAL
                    # Check if tuples are equal in R^k
                    same_tup = all(i -> scalar_eq(R, tup[i], prev_tup[i]) == :EQUAL, 1:k)
                    if !same_tup
                        unique_ok = false
                        break
                    end
                end
            end
            unique_ok || break
            push!(images, (tup, acc))
        end
        if !unique_ok
            return FreeModuleBasisEvidence(F.module_id, F.side, bvec, k, ibn, false, false, false,
                "Candidate basis of length $(k) fails coordinate uniqueness (linearly dependent over $(R.name)).")
        end
        # Check spanning
        span_ok = all(m -> any(pair -> mod_eq(F, pair[2], m) == :EQUAL, images), F.elements)
        return FreeModuleBasisEvidence(
            F.module_id, F.side, bvec, k, ibn, true, span_ok, span_ok,
            span_ok ? "Verified free basis of length $(k) for $(F.name) via exhaustive bijection R^$(k) → $(F.name) (rank_uniqueness=$(ibn))." :
                      "Candidate basis of length $(k) has unique coordinates but does not span $(F.name)."
        )
    end

    return FreeModuleBasisEvidence(F.module_id, F.side, bvec, k, ibn, false, false, false,
        "Cannot exhaustively verify non-standard basis on incomplete/infinite module $(F.name).")
end

# ---------------------------------------------------------------------------
# Universal Property of Free Modules: Generator Map Extension
# ---------------------------------------------------------------------------

"""
    extend_generator_map(F::EffectiveModule, M::EffectiveModule, images::AbstractVector;
        name=nothing, verify_finite=true, budget=200_000) -> FreeModuleExtensionEvidence

Universal property of finite-rank free modules:
Given a free `R`-module `F` with standard basis `(e₁, ..., e_n)`, ANY `R`-module `M`
(on the same side and same scalar ring `R`, NOT required to be free!), and ANY target
elements `[m₁, ..., m_n] ∈ M`, constructs the unique `R`-module homomorphism `f : F → M`
satisfying `f(e_i) = m_i`:
- Left:  `f(Σ_i r_i e_i) = Σ_i r_i · m_i`
- Right: `f(Σ_i e_i r_i) = Σ_i m_i · r_i`
"""
function extend_generator_map(
        F::EffectiveModule,
        M::EffectiveModule,
        images::AbstractVector;
        name::Union{Nothing, String} = nothing,
        verify_finite::Bool = true,
        budget::Int = 200_000)::FreeModuleExtensionEvidence
    _assert_free_module(F, "extend_generator_map")
    _assert_compatible_module_pair(F, M, "extend_generator_map")
    n = free_basis_length(F)
    length(images) == n ||
        throw(DimensionMismatch("Expected $(n) generator images for $(F.name), got $(length(images))"))
    imgs = Any[m for m in images]
    for (i, m) in enumerate(imgs)
        M.is_valid(m) || throw(ArgumentError("Target image $(i) ($(repr(m))) is not valid in $(M.name)"))
    end

    hname = name === nothing ? "ext($(F.name)→$(M.name))" : name
    apply_fn = function(v)
        cs = coordinates(F, v)
        acc = M.zero
        for i in 1:n
            term = F.side == :left ? mod_smul_left(M, cs[i], imgs[i]) : mod_smul_right(M, imgs[i], cs[i])
            acc = mod_add(M, acc, term)
        end
        return acc
    end

    should_ver = verify_finite && F.is_complete_finite && F.elements !== nothing &&
                 module_scalar_ring(F).is_complete_finite
    hom = effective_module_hom(F, M, apply_fn;
        name=hname, qualification=:free_extension, verify=should_ver, budget=budget,
        metadata=Dict{Symbol, Any}(:generator_images => imgs, :source_free_rank => n))

    # Independently verify f(e_i) = m_i
    sb = standard_basis(F)
    agree_ok = all(i -> mod_eq(M, evaluate_hom(hom, sb[i]), imgs[i]) == :EQUAL, 1:n)
    agree_ok || throw(ErrorException("Internal error: free extension failed f(e_i) = m_i"))

    return FreeModuleExtensionEvidence(
        hom, F, M, imgs, agree_ok, hom.evidence,
        "Any R-module homomorphism f : F → M is uniquely determined on finite linear combinations Σ r_i e_i by its values f(e_i) = m_i.",
        "Constructed unique free-module extension $(hname): $(F.name) → $(M.name) with $(n) generator images."
    )
end

# ---------------------------------------------------------------------------
# Non-Free Obstruction Check (Finite Cardinality & Annihilator Obstructions)
# ---------------------------------------------------------------------------

"""
    check_is_free_of_finite_rank(M::EffectiveModule) -> NamedTuple

Checks whether a finite `R`-module `M` can be isomorphic to a finite-rank free `R`-module `R^n`:
- If `|M|` is NOT a power `|R|^n` (for `|R| > 1`), returns `status=:REFUTED` with cardinality
  obstruction witness (e.g., `|ℤ/2ℤ| = 2` is not `4^n` over `ℤ/4ℤ`; `|R ⊕ 𝔽₂| = 8` is not `4^n`
  over `𝔽₂[ε]/(ε²)`).
- If `M` is already `kind == :free`, returns `status=:VERIFIED`.
- Otherwise, checks if every nonzero element is annihilated by a nonzero scalar or returns
  `:UNKNOWN` (never falsely claims a finitely generated module is free!).
"""
function check_is_free_of_finite_rank(M::EffectiveModule)
    M.side in (:left, :right) ||
        return (status=:UNSUPPORTED, is_free=nothing, rank=nothing, reason="Only :left or :right modules supported.")
    R = module_scalar_ring(M)
    if M.kind == :free || M.kind == :extension_module
        return (status=:VERIFIED, is_free=true, rank=free_basis_length(M),
                reason="Module $(M.name) is constructed as a finite-rank free $(R.name)-module of basis length $(free_basis_length(M)).")
    end
    if !(M.is_complete_finite && M.elements !== nothing && R.is_complete_finite && R.elements !== nothing)
        return (status=:UNKNOWN, is_free=nothing, rank=nothing,
                reason="Incomplete/infinite module or ring; cannot test finite-rank freeness.")
    end

    # Count distinct equivalence classes in M and R
    m_classes = Any[]
    for x in M.elements
        any(y -> mod_eq(M, x, y) == :EQUAL, m_classes) || push!(m_classes, x)
    end
    r_classes = Any[]
    for x in R.elements
        any(y -> scalar_eq(R, x, y) == :EQUAL, r_classes) || push!(r_classes, x)
    end
    m_card = length(m_classes)
    r_card = length(r_classes)

    if r_card == 1
        # Zero ring: every unital module is the zero module (m_card == 1)
        return (status=:VERIFIED, is_free=(m_card == 1), rank=0,
                reason="Over zero ring $(R.name), every unital module is trivial (rank not unique!).")
    end
    if m_card == 1
        return (status=:VERIFIED, is_free=true, rank=0,
                reason="Trivial 1-element module is isomorphic to R^0.")
    end

    # Check if m_card == r_card^n for some integer n >= 1
    pw = r_card
    n = 1
    while pw < m_card
        pw *= r_card
        n += 1
    end
    if pw != m_card
        return (status=:REFUTED, is_free=false, rank=nothing,
                reason="Cardinality obstruction: |$(M.name)| = $(m_card) is NOT a power of |$(R.name)| = $(r_card) (|R^n| = $(r_card)^n), so $(M.name) cannot be a finite-rank free $(R.name)-module.")
    end

    # Even if |M| == |R|^n, check if every element is annihilated by a common nonzero scalar r
    # (in R^n for n >= 1, r · e_1 = 0 implies r = 0!)
    for r in r_classes
        scalar_iszero(R, r) && continue
        kills_all = all(m -> begin
            prod = M.side == :left ? mod_smul_left(M, r, m) : mod_smul_right(M, m, r)
            mod_iszero(M, prod)
        end, m_classes)
        if kills_all
            return (status=:REFUTED, is_free=false, rank=nothing,
                    reason="Annihilator obstruction: nonzero scalar $(repr(r)) ∈ $(R.name) annihilates all of $(M.name), whereas in R^$(n) (n>=1) only 0_R annihilates e_1.")
        end
    end

    return (status=:UNKNOWN, is_free=nothing, rank=nothing,
            reason="Cardinality |M|=$(m_card)=|R|^$(n) passes necessary check, but no basis has been certified.")
end

# ---------------------------------------------------------------------------
# P2: Effective Finitely-Supported Free Module on Infinite/Arbitrary Index Set
#     (Explicitly marked effective-only; does NOT claim formal carrier existence!)
# ---------------------------------------------------------------------------

"""
    effective_free_infinite_module(R::EffectiveScalarRing; side=:left, name=nothing) -> EffectiveModule

Effective representation of finitely-supported formal linear combinations `Σ_x r_x e_x`
(stored as `Dict{Any, Any}` with non-zero coefficients).
Explicitly sets `is_complete_finite = false` and `kind = :free_infinite`, preserving the
Phase 2C ADR-001 boundary (does NOT claim formal SetSemantics carrier existence for
infinite free objects).
"""
function effective_free_infinite_module(
        R::EffectiveScalarRing;
        side::Symbol = :left,
        name::Union{Nothing, String} = nothing)::EffectiveModule
    side in (:left, :right) || throw(ArgumentError("side must be :left or :right"))
    mname = name === nothing ? "$(R.name)^(∞)_$(side)" : name

    function _clean(d::AbstractDict)
        out = Dict{Any, Any}()
        for (k, v) in d
            R.is_valid(v) || throw(ArgumentError("Coefficient $(repr(v)) invalid in $(R.name)"))
            if !scalar_iszero(R, v)
                out[k] = v
            end
        end
        return out
    end
    _valid(d) = (d isa AbstractDict && all(v -> R.is_valid(v), values(d)))
    function _eq(a, b)::Symbol
        keys_all = union(keys(a), keys(b))
        for k in keys_all
            va = get(a, k, R.zero)
            vb = get(b, k, R.zero)
            d = scalar_eq(R, va, vb)
            d == :EQUAL || return d
        end
        return :EQUAL
    end
    function _add(a, b)
        out = Dict{Any, Any}()
        for k in union(keys(a), keys(b))
            s = R.add(get(a, k, R.zero), get(b, k, R.zero))
            if !scalar_iszero(R, s)
                out[k] = s
            end
        end
        return out
    end
    _neg(a) = _clean(Dict{Any, Any}(k => R.neg(v) for (k, v) in a))
    _lsmul(r, a) = _clean(Dict{Any, Any}(k => R.mul(r, v) for (k, v) in a))
    _rsmul(a, r) = _clean(Dict{Any, Any}(k => R.mul(v, r) for (k, v) in a))

    meta = Dict{Symbol, Any}(
        :representation_boundary => :effective_finitely_supported_only,
        :formal_carrier_constructed => false,
    )
    if side == :left
        return effective_left_module(R, mname;
            elements=nothing, is_complete_finite=false,
            is_valid=_valid, eq_decider=_eq,
            add=_add, neg=_neg, zero=Dict{Any, Any}(), action=_lsmul,
            kind=:free_infinite, metadata=meta, verify=false)
    else
        return effective_right_module(R, mname;
            elements=nothing, is_complete_finite=false,
            is_valid=_valid, eq_decider=_eq,
            add=_add, neg=_neg, zero=Dict{Any, Any}(), action=_rsmul,
            kind=:free_infinite, metadata=meta, verify=false)
    end
end
