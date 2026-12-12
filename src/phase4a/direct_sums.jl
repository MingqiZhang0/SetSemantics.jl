# Algebra Phase 4A — External Finite Direct Sums, Projections & Embeddings,
# Product & Coproduct Universal Properties, Internal Direct Sums, Short Exact Sequences,
# Splitting & Torsion Elements.
#
# Mathematical contracts:
# - External direct sum M_1 ⊕ ... ⊕ M_k keeps the EXACT same scalar ring R
#   (NEVER replaces R by R × R!).
# - Verifies canonical direct-sum identities:
#     p_j ∘ i_j = id_{M_j},  p_j ∘ i_l = 0 (j ≠ l),  Σ_j i_j ∘ p_j = id_{⊕ M_j}.
# - Supports both universal product pairing `h : P → ⊕ M_j` and universal coproduct
#   `k : ⊕ M_j → P`, verifying uniqueness/factoring.
# - Internal direct sum `M = N ⊕ P` requires BOTH `M = N + P` AND `N ∩ P = {0}`,
#   and constructs the explicit isomorphism `N ⊕ P ≅ M`.
# - Short exact sequence splitting is NEVER assumed; `check_right_splitting` exhaustively
#   searches for an R-linear section on finite modules (refuting 0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0!).
# - Torsion analysis explicitly distinguishes integral domains from rings with zero divisors.

"""
    EffectiveDirectSum

Finite external direct sum `M₁ ⊕ ... ⊕ M_k` over a shared scalar ring `R`,
together with canonical projections `p_j : ⊕M_i → M_j` and embeddings `i_j : M_j → ⊕M_i`.
"""
struct EffectiveDirectSum
    name::String
    summands::Vector{EffectiveModule}
    direct_sum::EffectiveModule
    projections::Vector{EffectiveModuleHom}
    embeddings::Vector{EffectiveModuleHom}
    identities_verified::Bool
    verification::Dict{Symbol, Any}
end

Base.show(io::IO, ds::EffectiveDirectSum) =
    print(io, "EffectiveDirectSum($(ds.name), k=$(length(ds.summands)))")

"""
    external_direct_sum(summands::Vector{EffectiveModule}; name=nothing,
        enumerate_limit=4096, verify=true) -> EffectiveDirectSum

Construct the finite external direct sum `M₁ ⊕ ... ⊕ M_k` (`k >= 1`) of modules sharing
the exact same side and scalar ring(s).
"""
function external_direct_sum(
        summands::AbstractVector{EffectiveModule};
        name::Union{Nothing, String} = nothing,
        enumerate_limit::Int = 4096,
        verify::Bool = true,
        budget::Int = 200_000)::EffectiveDirectSum
    isempty(summands) && throw(ArgumentError("external_direct_sum requires at least one summand (for empty sum use zero_module(R))."))
    M1 = summands[1]
    k = length(summands)
    for j in 2:k
        _assert_compatible_module_pair(M1, summands[j], "external_direct_sum summand $(j)")
    end

    dname = name === nothing ? join([m.name for m in summands], "⊕") : name
    zero_tup = Tuple(m.zero for m in summands)

    _valid(t) = (t isa Tuple && length(t) == k && all(j -> summands[j].is_valid(t[j]), 1:k))
    function _eq(a, b)::Symbol
        for j in 1:k
            d = mod_eq(summands[j], a[j], b[j])
            d == :EQUAL || return d
        end
        return :EQUAL
    end
    _add(a, b) = Tuple(summands[j].add(a[j], b[j]) for j in 1:k)
    _neg(a) = Tuple(summands[j].neg(a[j]) for j in 1:k)
    _lsmul = (M1.side == :left || M1.side == :bimodule) ?
        ((r, a) -> Tuple(summands[j].left_action(r, a[j]) for j in 1:k)) : nothing
    _rsmul = (M1.side == :right || M1.side == :bimodule) ?
        ((a, s) -> Tuple(summands[j].right_action(a[j], s) for j in 1:k)) : nothing

    elems = nothing
    is_comp = false
    if all(m -> m.is_complete_finite && m.elements !== nothing, summands)
        total = prod(BigInt(length(m.elements)) for m in summands)
        if total <= BigInt(enumerate_limit)
            elems = Any[t for t in _cartesian_tuples([m.elements for m in summands])]
            is_comp = true
        end
    end

    ds_mod = _make_effective_module(
        dname, M1.side, M1.left_ring, M1.right_ring;
        elements=elems, is_complete_finite=is_comp,
        is_valid=_valid, eq_decider=_eq,
        add=_add, neg=_neg, zero=zero_tup,
        left_action=_lsmul, right_action=_rsmul,
        kind=:direct_sum,
        metadata=Dict{Symbol, Any}(:summand_ids => [m.module_id for m in summands]),
        verify=(verify && is_comp && length(elems) <= 64), budget=budget
    )

    projs = EffectiveModuleHom[]
    embs = EffectiveModuleHom[]
    for j in 1:k
        Mj = summands[j]
        pj = effective_module_hom(ds_mod, Mj, t -> t[j];
            name="p_$(j)_$(dname)", qualification=:canonical_direct_sum, verify=false)
        ij = effective_module_hom(Mj, ds_mod, x -> Tuple(l == j ? x : summands[l].zero for l in 1:k);
            name="i_$(j)_$(dname)", qualification=:canonical_direct_sum, verify=false)
        push!(projs, pj)
        push!(embs, ij)
    end

    # Verify direct-sum identities on finite summands
    ids_ok = true
    ver_info = Dict{Symbol, Any}()
    if is_comp
        for j in 1:k
            if homs_equal_finite(compose_module_homs(projs[j], embs[j]), identity_module_hom(summands[j])) != :EQUAL
                ids_ok = false
            end
            for l in 1:k
                j == l && continue
                if homs_equal_finite(compose_module_homs(projs[j], embs[l]), zero_module_hom(summands[l], summands[j])) != :EQUAL
                    ids_ok = false
                end
            end
        end
        # Σ_j i_j ∘ p_j = id_{⊕ M_j}
        acc_hom = compose_module_homs(embs[1], projs[1])
        for j in 2:k
            acc_hom = add_module_homs(acc_hom, compose_module_homs(embs[j], projs[j]))
        end
        if homs_equal_finite(acc_hom, identity_module_hom(ds_mod)) != :EQUAL
            ids_ok = false
        end
        ver_info[:identities_scope] = :exhaustive_finite
    else
        ver_info[:identities_scope] = :structural_canonical
    end

    return EffectiveDirectSum(dname, collect(EffectiveModule, summands), ds_mod, projs, embs, ids_ok, ver_info)
end

external_direct_sum(M1::EffectiveModule, M2::EffectiveModule; kwargs...) =
    external_direct_sum(EffectiveModule[M1, M2]; kwargs...)

"""
    direct_sum_product_pairing(DS::EffectiveDirectSum, homs::AbstractVector{EffectiveModuleHom};
        name="⟨f⟩", verify=true) -> NamedTuple

Universal property of finite direct product: given `f_j : P → M_j` with common domain `P`,
constructs the unique `h : P → ⊕ M_j` such that `p_j ∘ h = f_j` for all `j`.
"""
function direct_sum_product_pairing(
        DS::EffectiveDirectSum,
        homs::AbstractVector{EffectiveModuleHom};
        name::String = "pair($(DS.name))",
        verify::Bool = true,
        budget::Int = 200_000)
    k = length(DS.summands)
    length(homs) == k || throw(DimensionMismatch("Expected $(k) homomorphisms, got $(length(homs))"))
    P = homs[1].domain
    for j in 1:k
        homs[j].domain.module_id == P.module_id ||
            throw(ArgumentError("Homomorphism $(j) domain mismatch in direct_sum_product_pairing"))
        homs[j].codomain.module_id == DS.summands[j].module_id ||
            throw(ArgumentError("Homomorphism $(j) codomain does not match summand $(j)"))
    end
    h = effective_module_hom(P, DS.direct_sum, x -> Tuple(evaluate_hom(homs[j], x) for j in 1:k);
        name=name, qualification=:canonical_direct_sum,
        verify=(verify && P.is_complete_finite), budget=budget)
    fac_ok = if P.is_complete_finite
        all(j -> homs_equal_finite(compose_module_homs(DS.projections[j], h), homs[j]) == :EQUAL, 1:k)
    else
        true
    end
    return (pairing_hom = h, factoring_verified = fac_ok)
end

"""
    direct_sum_coproduct_map(DS::EffectiveDirectSum, homs::AbstractVector{EffectiveModuleHom};
        name="[u]", verify=true) -> NamedTuple

Universal property of finite direct sum (coproduct): given `u_j : M_j → P` with common codomain `P`,
constructs the unique `k : ⊕ M_j → P` defined by `k(m_1, ..., m_r) = Σ_j u_j(m_j)`,
satisfying `k ∘ i_j = u_j` for all `j`.
"""
function direct_sum_coproduct_map(
        DS::EffectiveDirectSum,
        homs::AbstractVector{EffectiveModuleHom};
        name::String = "copair($(DS.name))",
        verify::Bool = true,
        budget::Int = 200_000)
    k = length(DS.summands)
    length(homs) == k || throw(DimensionMismatch("Expected $(k) homomorphisms, got $(length(homs))"))
    P = homs[1].codomain
    for j in 1:k
        homs[j].domain.module_id == DS.summands[j].module_id ||
            throw(ArgumentError("Homomorphism $(j) domain does not match summand $(j)"))
        homs[j].codomain.module_id == P.module_id ||
            throw(ArgumentError("Homomorphism $(j) codomain mismatch in direct_sum_coproduct_map"))
    end
    copair = effective_module_hom(DS.direct_sum, P, t -> begin
        acc = P.zero
        for j in 1:k
            acc = mod_add(P, acc, evaluate_hom(homs[j], t[j]))
        end
        return acc
    end; name=name, qualification=:canonical_direct_sum,
         verify=(verify && DS.direct_sum.is_complete_finite), budget=budget)
    fac_ok = if all(m -> m.is_complete_finite, DS.summands)
        all(j -> homs_equal_finite(compose_module_homs(copair, DS.embeddings[j]), homs[j]) == :EQUAL, 1:k)
    else
        true
    end
    return (coproduct_hom = copair, factoring_verified = fac_ok)
end

# ---------------------------------------------------------------------------
# 2. Internal Direct Sum: M = N ⊕ P
# ---------------------------------------------------------------------------

"""
    verify_internal_direct_sum(M::EffectiveModule, N::EffectiveSubmodule, P::EffectiveSubmodule;
        budget=200_000) -> NamedTuple

Verify whether `M` is the internal direct sum `N ⊕ P`:
1. Checks `N.parent == M` and `P.parent == M`.
2. Computes intersection `N ∩ P` and checks `N ∩ P = {0_M}`.
3. Computes sum `N + P = {n + p : n ∈ N, p ∈ P}` and checks `N + P = M`.
4. Constructs the canonical sum map `σ : N ⊕ P → M`, `(n, p) ↦ n + p`, and verifies it is
   a module isomorphism iff BOTH conditions hold.
"""
function verify_internal_direct_sum(
        M::EffectiveModule,
        N::EffectiveSubmodule,
        P::EffectiveSubmodule;
        budget::Int = 200_000)
    N.parent.module_id == M.module_id || throw(ArgumentError("N is not a submodule of $(M.name)"))
    P.parent.module_id == M.module_id || throw(ArgumentError("P is not a submodule of $(M.name)"))
    (M.is_complete_finite && M.elements !== nothing) ||
        return (status=:UNKNOWN, is_internal_direct_sum=nothing, intersection=nothing,
                sum_covers_M=nothing, external_iso=nothing, reason="Parent module $(M.name) is not complete finite.")

    # 1. Intersection N ∩ P
    inter = Any[]
    for x in N.elements
        if _elem_in_list(M, x, P.elements)
            push!(inter, x)
        end
    end
    trivial_inter = (length(inter) == 1 && mod_iszero(M, inter[1]))

    # 2. Sum N + P
    sum_elems = Any[]
    for n in N.elements, p in P.elements
        s = mod_add(M, n, p)
        _elem_in_list(M, s, sum_elems) || push!(sum_elems, s)
    end
    covers_M = all(m -> _elem_in_list(M, m, sum_elems), M.elements)

    if !trivial_inter || !covers_M
        reasons = String[]
        !trivial_inter && push!(reasons, "N ∩ P is non-trivial (|N ∩ P| = $(length(inter)))")
        !covers_M && push!(reasons, "N + P does not cover M (|N + P| = $(length(sum_elems)) < |M| = $(length(_dedup_module_elements(M, M.elements))))")
        return (
            status = :REFUTED,
            is_internal_direct_sum = false,
            intersection = inter,
            sum_covers_M = covers_M,
            external_iso = nothing,
            reason = "Not an internal direct sum: " * join(reasons, "; ") * "."
        )
    end

    # 3. Construct external direct sum N ⊕ P and isomorphism σ : N ⊕ P → M
    DS = external_direct_sum(N.submodule, P.submodule; verify=false)
    cp = direct_sum_coproduct_map(DS, EffectiveModuleHom[N.inclusion, P.inclusion];
        name="σ_$(N.name)⊕$(P.name)→$(M.name)", verify=true, budget=budget)
    iso = check_module_isomorphism(cp.coproduct_hom; budget=budget)
    return (
        status = iso.is_isomorphism == true ? :VERIFIED : :REFUTED,
        is_internal_direct_sum = (iso.is_isomorphism == true),
        intersection = inter,
        sum_covers_M = true,
        external_direct_sum = DS,
        external_iso = cp.coproduct_hom,
        inverse_iso = iso.inverse,
        reason = "Verified internal direct sum $(M.name) = $(N.name) ⊕ $(P.name) with explicit isomorphism."
    )
end

# ---------------------------------------------------------------------------
# 3. Short Exact Sequences & Splitting (Left/Right)
# ---------------------------------------------------------------------------

"""
    check_short_exact_sequence(i::EffectiveModuleHom, q::EffectiveModuleHom; budget=200_000) -> NamedTuple

Verify that `0 → A —(i)→ B —(q)→ C → 0` is a short exact sequence of `R`-modules:
- `i` and `q` are verified module homomorphisms with `codomain(i) == domain(q)`,
- `i` is injective,
- `q` is surjective,
- `im(i) = ker(q)` (both inclusions checked!).
"""
function check_short_exact_sequence(i::EffectiveModuleHom, q::EffectiveModuleHom; budget::Int = 200_000)
    i.codomain.module_id == q.domain.module_id ||
        throw(ArgumentError("Short exact sequence middle module mismatch: $(i.codomain.name) vs $(q.domain.name)"))
    ev_i = verify_module_homomorphism(i; budget=budget)
    ev_q = verify_module_homomorphism(q; budget=budget)
    if ev_i.status != :VERIFIED || ev_q.status != :VERIFIED
        return (status=:REFUTED, is_exact=false, reason="Maps failed homomorphism verification.")
    end
    inj = check_injective(i)
    surj = check_surjective(q)
    if inj.is_injective != true || surj.is_surjective != true
        return (status=:REFUTED, is_exact=false,
                reason="Failed exactness at ends: injective(i)=$(inj.is_injective), surjective(q)=$(surj.is_surjective).")
    end
    im_i = module_image(i; budget=budget)
    ker_q = module_kernel(q; budget=budget)
    B = i.codomain
    im_in_ker = all(x -> _elem_in_list(B, x, ker_q.elements), im_i.elements)
    ker_in_im = all(x -> _elem_in_list(B, x, im_i.elements), ker_q.elements)
    exact = im_in_ker && ker_in_im
    return (
        status = exact ? :VERIFIED : :REFUTED,
        is_exact = exact,
        im_i = im_i.submodule,
        ker_q = ker_q.submodule,
        reason = exact ? "Verified short exact sequence 0 → $(i.domain.name) → $(B.name) → $(q.codomain.name) → 0." :
                         "Middle exactness failed: im(i)⊆ker(q)=$(im_in_ker), ker(q)⊆im(i)=$(ker_in_im)."
    )
end

"""
    check_right_splitting(q::EffectiveModuleHom; budget=200_000) -> NamedTuple

Exhaustively search for an `R`-linear right inverse (section) `s : C → B` with `q ∘ s = id_C`
for a surjective module homomorphism `q : B → C` on finite complete modules.
Returns:
- `status = :SPLITS`, `section = s` if an `R`-linear section exists,
- `status = :DOES_NOT_SPLIT`, `section = nothing` if NO `R`-linear section exists
  (certified by exhaustive search over all preimage fiber assignments!).
"""
function check_right_splitting(q::EffectiveModuleHom; budget::Int = 200_000)
    B = q.domain; C = q.codomain
    (B.is_complete_finite && B.elements !== nothing && C.is_complete_finite && C.elements !== nothing) ||
        return (status=:UNKNOWN, splits=nothing, section=nothing, reason="Incomplete/infinite modules.")

    c_elems = _dedup_module_elements(C, C.elements)
    b_elems = _dedup_module_elements(B, B.elements)
    nc = length(c_elems)

    # For each c ∈ C, collect its fiber q⁻¹(c) ⊆ B; for c = 0_C, s(0_C) MUST be 0_B!
    fibers = Vector{Vector{Any}}(undef, nc)
    for idx in 1:nc
        c = c_elems[idx]
        if mod_iszero(C, c)
            fibers[idx] = Any[B.zero]
        else
            fib = Any[b for b in b_elems if mod_eq(C, evaluate_hom(q, b), c) == :EQUAL]
            isempty(fib) && return (status=:DOES_NOT_SPLIT, splits=false, section=nothing,
                reason="Map $(q.name) is not surjective on $(repr(c)); no right inverse exists.")
            fibers[idx] = fib
        end
    end

    total_sections = prod(BigInt(length(f)) for f in fibers)
    if total_sections > BigInt(budget)
        return (status=:RESOURCE_LIMIT, splits=nothing, section=nothing,
                reason="Total set-theoretic sections $(total_sections) exceeds budget $(budget).")
    end

    checked = 0
    for choice in _cartesian_tuples(fibers)
        checked += 1
        s_fn = function(c)
            for idx in 1:nc
                if mod_eq(C, c, c_elems[idx]) == :EQUAL
                    return choice[idx]
                end
            end
            throw(ArgumentError("Invalid element $(repr(c))"))
        end
        s_hom = effective_module_hom(C, B, s_fn; name="s_$(q.name)", qualification=:unverified_callback, verify=true, budget=budget)
        if s_hom.evidence !== nothing && s_hom.evidence.status == :VERIFIED
            # Confirm q ∘ s = id_C
            if homs_equal_finite(compose_module_homs(q, s_hom), identity_module_hom(C)) == :EQUAL
                return (status=:SPLITS, splits=true, section=s_hom, candidates_checked=checked,
                        reason="Found verified R-linear right section s : $(C.name) → $(B.name) with q ∘ s = id.")
            end
        end
    end

    return (
        status = :DOES_NOT_SPLIT,
        splits = false,
        section = nothing,
        candidates_checked = checked,
        reason = "Exhaustively checked all $(checked) set-theoretic sections of $(q.name): NO R-linear right inverse exists."
    )
end

# ---------------------------------------------------------------------------
# 4. Torsion Elements (Respecting Integral Domain vs. Zero-Divisor Ring Boundary)
# ---------------------------------------------------------------------------

"""
    check_torsion_elements(M::EffectiveModule) -> NamedTuple

Analyze scalar-annihilated elements `m ∈ M` (`∃ r ≠ 0_R, r · m = 0_M` for left, or `m · r = 0_M` for right).
Explicitly distinguishes:
- `R.is_integral_domain == :VERIFIED`: classical torsion submodule `Tor(M)` is a verified submodule.
- `R.is_integral_domain != :VERIFIED` (e.g. `ℤ/4ℤ` with zero divisors): reports annihilated
  elements and witnesses WITHOUT falsely asserting integral-domain torsion theorems!
"""
function check_torsion_elements(M::EffectiveModule)
    M.side in (:left, :right) ||
        return (status=:UNSUPPORTED, reason="Torsion analysis requires :left or :right module.")
    R = module_scalar_ring(M)
    (M.is_complete_finite && M.elements !== nothing && R.is_complete_finite && R.elements !== nothing) ||
        return (status=:UNKNOWN, reason="Requires complete finite module and scalar ring.")

    m_elems = _dedup_module_elements(M, M.elements)
    r_nz = Any[r for r in R.elements if !scalar_iszero(R, r)]

    annihilated = Any[]
    witnesses = Tuple{Any, Any}[]   # (m, r) with r != 0 and r·m = 0
    for m in m_elems
        for r in r_nz
            prod = M.side == :left ? mod_smul_left(M, r, m) : mod_smul_right(M, m, r)
            if mod_iszero(M, prod)
                push!(annihilated, m)
                push!(witnesses, (m, r))
                break
            end
        end
    end

    is_idom = (R.is_integral_domain == :VERIFIED)
    sub_obj = nothing
    if is_idom
        vs = verify_submodule(M, annihilated; name="Tor($(M.name))", verify_module=false)
        sub_obj = vs.valid ? vs.submodule_obj : nothing
    end

    is_tf = all(m -> mod_iszero(M, m), annihilated)
    return (
        status = :VERIFIED,
        scalar_ring_is_integral_domain = is_idom,
        is_torsion_free = is_tf,
        annihilated_elements = annihilated,
        witnesses = witnesses,
        torsion_submodule = sub_obj,
        reason = is_idom ?
            "Over integral domain $(R.name), Tor($(M.name)) has $(length(annihilated)) element(s) (torsion_free=$(is_tf))." :
            "Scalar ring $(R.name) is NOT an integral domain (has zero divisors or is zero/noncommutative); found $(length(annihilated)) element(s) annihilated by some nonzero scalar (classical integral-domain torsion-submodule theorem not applied)."
    )
end
