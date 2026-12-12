# Algebra Phase 3B — Universal Property of Localization (Induced Homomorphisms).
#
# Mathematical contract:
# Given a commutative unital ring R, multiplicative set S ⊆ R, localization ι : R → S⁻¹R,
# commutative unital target ring B, and unital ring homomorphism f : R → B such that
# ∀s ∈ S, f(s) ∈ B×:
# there exists a unique unital ring homomorphism f̄ : S⁻¹R → B satisfying f̄ ∘ ι = f,
# given by f̄(a/s) = f(a) · f(s)⁻¹.

"""
    LocalizationHomomorphismEvidence

Structured evidence for an induced localization homomorphism `f̄ : S⁻¹R → B`.
Explicitly separates:
- original map unital homomorphism verification
- invertibility of every `f(s)` for `s ∈ S` (with failing denominator witness on failure)
- representative independence of `f̄`
- homomorphism preservation (`+`, `*`, `1`) of `f̄`
- factorization `f̄ ∘ ι = f`
- uniqueness justification scope (general algebraic argument vs exhaustive finite check)
"""
struct LocalizationHomomorphismEvidence
    status::Symbol                  # :VERIFIED, :REFUTED, :UNKNOWN, :UNSUPPORTED
    original_hom_verified::Symbol
    denominators_inverted::Symbol
    failed_denominator::Any
    rep_independent::Symbol
    induced_hom_verified::Symbol
    factorization_verified::Symbol
    uniqueness_scope::String
    source_loc_fp::UInt64
    target_ring_fp::UInt64
    explanation::String
end

"""
    InducedLocalizationHomomorphism

The induced unital ring homomorphism `f̄ : S⁻¹R → B` satisfying `f̄(a/s) = f(a) · f(s)⁻¹`
and `f̄ ∘ ι = f`.
"""
struct InducedLocalizationHomomorphism
    localization::LocalizedRing
    target_bindings::RingRoleBindings
    original_map::Function
    denom_inverse_fn::Function      # s -> f(s)⁻¹ in B
    evidence::LocalizationHomomorphismEvidence
end

"""
    evaluate_localization_hom(h::InducedLocalizationHomomorphism, x::LocalizedElement)

Evaluate `f̄(a/s) = f(a) · f(s)⁻¹` in `h.target_bindings`.
Strictly validates that `x` belongs to `h.localization` (fingerprint check).
"""
function evaluate_localization_hom(h::InducedLocalizationHomomorphism, x::LocalizedElement)
    x.loc.fingerprint == h.localization.fingerprint ||
        throw(ArgumentError("LocalizedElement belongs to '$(x.loc.name)', not '$(h.localization.name)'"))
    B = h.target_bindings
    fa = h.original_map(x.num)
    fs_inv = h.denom_inverse_fn(x.den)
    return _r_mul(B, fa, fs_inv)
end

"""
    induce_localization_homomorphism(L::LocalizedRing, target::RingRoleBindings, f::Function;
        denom_inverse_fn=nothing, budget=200_000) -> InducedLocalizationHomomorphism

Construct the unique induced unital ring homomorphism `f̄ : S⁻¹R → B` from `f : R → B`.
- Rejects non-unital or noncommutative target rings.
- On complete finite `R`: verifies `f` is a genuine unital ring homomorphism (`+`, `*`, `1`).
- On complete finite `S`: verifies EVERY `s ∈ S` maps to a two-sided unit `f(s) ∈ B×`
  using `check_unit`, refusing with the exact failing denominator if any `f(s)` is non-invertible.
- On finite quotient `L`: verifies representative independence, homomorphism preservation of `f̄`,
  and factorization `f̄(ι(a)) = f(a)` for all `a ∈ R`.
- On infinite `S`: refuses to fabricate exhaustive verification; requires explicit `denom_inverse_fn`
  and records honest `:UNKNOWN` / external-argument scope where exhaustive checks are impossible.
"""
function induce_localization_homomorphism(
        L::LocalizedRing,
        target::RingRoleBindings,
        f::Function;
        denom_inverse_fn::Union{Nothing, Function} = nothing,
        budget::Int = 200_000)::InducedLocalizationHomomorphism
    R = L.base_bindings
    S = L.mset
    target.has_one ||
        throw(ArgumentError("Target ring '$(target.ring_name)' must be unital (has_one=true)"))

    # Verify target ring axioms & commutativity when complete finite
    if _r_is_complete_decidable(target)
        tax = verify_finite_ring_axioms(target; budget=budget)
        tax.status == :VERIFIED ||
            throw(ArgumentError("Target ring '$(target.ring_name)' failed ring axioms: $(tax.explanation)"))
        for x in target.carrier.elements, y in target.carrier.elements
            if _r_eq(target, _r_mul(target, x, y), _r_mul(target, y, x)) != :EQUAL
                throw(ArgumentError("Target ring '$(target.ring_name)' must be commutative for commutative localization universal property"))
            end
        end
    end

    # 1. Verify f : R → B is a unital ring homomorphism (if R is complete finite)
    orig_hom_status = :UNKNOWN
    if _r_is_complete_decidable(R)
        # Validate all images lie in target
        for a in R.carrier.elements
            fa = f(a)
            target.carrier.is_valid_element(fa) ||
                throw(ArgumentError("f($(repr(a))) = $(repr(fa)) is not a valid element of target ring '$(target.ring_name)'"))
        end
        if _r_eq(target, f(R.one_val), target.one_val) != :EQUAL
            throw(ArgumentError("Map f is not a unital ring homomorphism: f(1) = $(repr(f(R.one_val))) ≠ 1_B"))
        end
        for a in R.carrier.elements, b_el in R.carrier.elements
            if _r_eq(target, f(_r_add(R, a, b_el)), _r_add(target, f(a), f(b_el))) != :EQUAL
                throw(ArgumentError("Map f does not preserve addition on ($(repr(a)), $(repr(b_el)))"))
            end
            if _r_eq(target, f(_r_mul(R, a, b_el)), _r_mul(target, f(a), f(b_el))) != :EQUAL
                throw(ArgumentError("Map f does not preserve multiplication on ($(repr(a)), $(repr(b_el)))"))
            end
        end
        orig_hom_status = :VERIFIED
    end

    # 2. Verify invertibility of f(s) for every s ∈ S
    inv_table = Tuple{Any, Any}[]
    denom_status = :UNKNOWN
    actual_inv_fn = denom_inverse_fn

    if S.is_complete_enumeration && S.elements !== nothing
        if _r_is_complete_decidable(target)
            for s in S.elements
                fs = f(s)
                uw = check_unit(target, fs; budget=budget)
                if uw.status != :UNIT
                    ev = LocalizationHomomorphismEvidence(:REFUTED, orig_hom_status, :REFUTED, s,
                        :UNKNOWN, :UNKNOWN, :UNKNOWN,
                        "Failed denominator invertibility", L.fingerprint, target.fingerprint,
                        "Universal property failed: f($(repr(s))) = $(repr(fs)) is not a two-sided unit in '$(target.ring_name)'.")
                    throw(ArgumentError(ev.explanation))
                end
                push!(inv_table, (s, uw.two_sided_inverse))
            end
            denom_status = :VERIFIED
            actual_inv_fn = s -> begin
                for (si, inv_si) in inv_table
                    if _r_eq(R, s, si) == :EQUAL
                        return inv_si
                    end
                end
                throw(ArgumentError("Denominator $(repr(s)) not in inverse table for $(S.name)"))
            end
        elseif denom_inverse_fn !== nothing
            # Verify provided inverse on every finite s ∈ S
            for s in S.elements
                fs = f(s)
                inv_fs = denom_inverse_fn(s)
                if _r_eq(target, _r_mul(target, fs, inv_fs), target.one_val) != :EQUAL ||
                   _r_eq(target, _r_mul(target, inv_fs, fs), target.one_val) != :EQUAL
                    throw(ArgumentError("Provided inverse for f($(repr(s))) failed two-sided unit equation in '$(target.ring_name)'"))
                end
            end
            denom_status = :VERIFIED
        else
            throw(ArgumentError("Cannot verify unit inverses in non-finite target ring '$(target.ring_name)' without denom_inverse_fn"))
        end
    else
        # Infinite S: must provide denom_inverse_fn; verify on generators if available
        denom_inverse_fn !== nothing ||
            throw(ArgumentError("Infinite multiplicative set '$(S.name)' requires explicit denom_inverse_fn(s) = f(s)⁻¹"))
        for g in S.generators
            fg = f(g)
            inv_fg = denom_inverse_fn(g)
            if _r_eq(target, _r_mul(target, fg, inv_fg), target.one_val) != :EQUAL ||
               _r_eq(target, _r_mul(target, inv_fg, fg), target.one_val) != :EQUAL
                throw(ArgumentError("Provided inverse for generator f($(repr(g))) failed two-sided unit equation"))
            end
        end
        denom_status = :UNKNOWN
    end

    # 3. Verify representative independence, induced homomorphism preservation, and factorization
    rep_status = :UNKNOWN
    ind_hom_status = :UNKNOWN
    fact_status = :UNKNOWN

    if L.is_finite_quotient && L.equivalence_classes !== nothing && L.quotient_bindings !== nothing
        eval_pair(a, s) = _r_mul(target, f(a), actual_inv_fn(s))
        cls_vals = Vector{Any}(undef, length(L.equivalence_classes))
        for c in L.equivalence_classes
            r = c.representative
            v = eval_pair(r[1], r[2])
            cls_vals[c.class_index] = v
            for m in c.members
                vm = eval_pair(m[1], m[2])
                if _r_eq(target, vm, v) != :EQUAL
                    throw(ErrorException("Induced map failed representative independence on class $(c.class_index)"))
                end
            end
        end
        rep_status = :VERIFIED

        # Homomorphism preservation on quotient classes
        qb = L.quotient_bindings
        if _r_eq(target, cls_vals[qb.one_val], target.one_val) != :EQUAL
            throw(ErrorException("Induced map failed f̄(1) = 1"))
        end
        for ci in 1:length(cls_vals), cj in 1:length(cls_vals)
            if _r_eq(target, cls_vals[_r_add(qb, ci, cj)], _r_add(target, cls_vals[ci], cls_vals[cj])) != :EQUAL
                throw(ErrorException("Induced map failed additive preservation"))
            end
            if _r_eq(target, cls_vals[_r_mul(qb, ci, cj)], _r_mul(target, cls_vals[ci], cls_vals[cj])) != :EQUAL
                throw(ErrorException("Induced map failed multiplicative preservation"))
            end
        end
        ind_hom_status = :VERIFIED

        # Factorization f̄(ι(a)) = f(a) for all a ∈ R
        for a in R.carrier.elements
            cidx = canonical_map(L, a).class_index
            if _r_eq(target, cls_vals[cidx], f(a)) != :EQUAL
                throw(ErrorException("Induced map failed factorization f̄(ι($(repr(a)))) = f($(repr(a)))"))
            end
        end
        fact_status = :VERIFIED
    end

    overall_status = (orig_hom_status == :VERIFIED && denom_status == :VERIFIED &&
                      rep_status == :VERIFIED && ind_hom_status == :VERIFIED &&
                      fact_status == :VERIFIED) ? :VERIFIED : :UNKNOWN
    uniq_scope = overall_status == :VERIFIED ?
        "Unique by algebraic universal property (any g with g∘ι = f satisfies g(a/s) = g(a/1)g(1/s) = f(a)f(s)⁻¹); verified exhaustively on finite quotient." :
        "External algebraic uniqueness argument; finite verification incomplete on infinite domain/codomain."

    ev = LocalizationHomomorphismEvidence(
        overall_status, orig_hom_status, denom_status, nothing,
        rep_status, ind_hom_status, fact_status, uniq_scope,
        L.fingerprint, target.fingerprint,
        overall_status == :VERIFIED ?
            "Constructed and exhaustively verified unique induced unital ring homomorphism $(L.name) → $(target.ring_name)." :
            "Constructed induced map $(L.name) → $(target.ring_name) with partial/infinite verification scope.")

    return InducedLocalizationHomomorphism(L, target, f, actual_inv_fn, ev)
end
