# Algebra Phase 4A — Effective Module Homomorphisms, Hom Abelian Group Structure,
# Kernels, Images, Factorization & Isomorphism Verification.
#
# Mathematical contracts:
# - Source and target modules MUST share the exact same scalar ring identity (`ring_id`)
#   and the same side (`:left`, `:right`, or `:bimodule`).
# - Arbitrary unverified Julia callbacks are NOT silently accepted as verified homomorphisms.
# - Pointwise addition `f + g` and negation `-f` form the abelian group `Hom_R(M, N)`
#   for ANY scalar ring `R`; scalar multiplication `r · f` is permitted ONLY when `R` is
#   verified commutative (refused on noncommutative rings!).
# - Kernels and images are returned with explicit submodule qualification, inclusion maps,
#   and independent verification.

const VALID_HOM_QUALIFICATIONS = (
    :verified_finite,
    :free_extension,
    :canonical_inclusion,
    :canonical_projection,
    :canonical_direct_sum,
    :canonical_quotient_descent,
    :zero_map,
    :identity_map,
    :composed,
    :pointwise_combination,
    :algebraic_derivation,
    :unverified_callback,
)

"""
    ModuleHomomorphismEvidence

Independent verification evidence for an `EffectiveModuleHom`.
"""
struct ModuleHomomorphismEvidence
    hom_id::UInt64
    status::Symbol                  # :VERIFIED | :REFUTED | :PARTIAL_SAMPLE | :UNKNOWN | :INCONCLUSIVE | :RESOURCE_LIMIT
    scope::String
    checks::Dict{Symbol, Symbol}
    counterexample::Any
    metrics::Dict{Symbol, Any}
    explanation::String
end

"""
    EffectiveModuleHom

Effective `R`-module homomorphism `f : domain → codomain` (left, right, or bimodule).
Preserves exact domain/codomain/scalar-ring identities and qualification provenance.
"""
struct EffectiveModuleHom
    name::String
    hom_id::UInt64
    domain::EffectiveModule
    codomain::EffectiveModule
    side::Symbol
    apply_fn::Function
    qualification::Symbol
    evidence::Union{Nothing, ModuleHomomorphismEvidence}
    metadata::Dict{Symbol, Any}
end

Base.show(io::IO, f::EffectiveModuleHom) =
    print(io, "EffectiveModuleHom($(f.name): $(f.domain.name) → $(f.codomain.name), qual=$(f.qualification))")

function _assert_compatible_module_pair(M::EffectiveModule, N::EffectiveModule, label::String)
    M.side == N.side ||
        throw(ArgumentError("$(label): module side mismatch ($(M.side) vs $(N.side)). Cannot treat left and right modules as the same."))
    if M.side == :left || M.side == :bimodule
        M.left_ring.ring_id == N.left_ring.ring_id ||
            throw(ArgumentError("$(label): left scalar ring mismatch ('$(M.left_ring.name)' vs '$(N.left_ring.name)')."))
    end
    if M.side == :right || M.side == :bimodule
        M.right_ring.ring_id == N.right_ring.ring_id ||
            throw(ArgumentError("$(label): right scalar ring mismatch ('$(M.right_ring.name)' vs '$(N.right_ring.name)')."))
    end
    return nothing
end

"""
    evaluate_hom(f::EffectiveModuleHom, m)

Evaluate module homomorphism `f` at `m ∈ domain(f)`, validating input and output membership.
"""
function evaluate_hom(f::EffectiveModuleHom, m)
    f.domain.is_valid(m) ||
        throw(ArgumentError("Input $(repr(m)) is not a valid element of domain $(f.domain.name)"))
    out = f.apply_fn(m)
    f.codomain.is_valid(out) ||
        throw(ArgumentError("Homomorphism $(f.name) returned invalid element $(repr(out)) for codomain $(f.codomain.name)"))
    return out
end

"""
    verify_module_homomorphism(f::EffectiveModuleHom; budget=200_000) -> ModuleHomomorphismEvidence

Independently verifies that `f : M → N` is a genuine module homomorphism on a complete
finite domain `M` and complete finite scalar ring(s):
1. Totality and output validity in `N`.
2. Setoid respectfulness: `m₁ =_M m₂ ⇒ f(m₁) =_N f(m₂)`.
3. Zero preservation: `f(0_M) =_N 0_N`.
4. Additivity: `f(m₁ + m₂) =_N f(m₁) + f(m₂)`.
5. Left scalar preservation: `f(r · m) =_N r · f(m)`.
6. Right scalar preservation: `f(m · s) =_N f(m) · s`.

Never upgrades a partial sample to `:VERIFIED`.
"""
function verify_module_homomorphism(f::EffectiveModuleHom; budget::Int = 200_000)::ModuleHomomorphismEvidence
    M = f.domain
    N = f.codomain
    checks = Dict{Symbol, Symbol}()
    metrics = Dict{Symbol, Any}()
    eval_count = 0

    has_left = (f.side == :left || f.side == :bimodule)
    has_right = (f.side == :right || f.side == :bimodule)
    left_fin = !has_left || (M.left_ring.is_complete_finite && M.left_ring.elements !== nothing)
    right_fin = !has_right || (M.right_ring.is_complete_finite && M.right_ring.elements !== nothing)
    dom_fin = M.is_complete_finite && M.elements !== nothing

    if !(dom_fin && left_fin && right_fin)
        return ModuleHomomorphismEvidence(
            f.hom_id, :UNKNOWN, "incomplete_or_infinite_domain",
            checks, nothing,
            Dict{Symbol, Any}(:domain_complete_finite => dom_fin,
                              :qualification => f.qualification),
            "Domain $(M.name) or scalar ring lacks complete finite enumeration; exhaustive finite homomorphism verification unavailable."
        )
    end

    elems = M.elements
    metrics[:domain_size] = length(elems)

    # 1. Totality & output validity
    vals = Dict{Int, Any}()
    for (i, m) in enumerate(elems)
        eval_count += 1
        y = f.apply_fn(m)
        if !N.is_valid(y)
            checks[:output_valid] = :REFUTED
            return ModuleHomomorphismEvidence(f.hom_id, :REFUTED, "complete_finite_model",
                checks, (m, y), metrics, "Output $(repr(y)) for input $(repr(m)) is not valid in $(N.name).")
        end
        vals[i] = y
    end
    checks[:output_valid] = :VERIFIED

    # 2. Zero preservation
    eval_count += 1
    fz = f.apply_fn(M.zero)
    dz = mod_eq(N, fz, N.zero)
    if dz == :UNKNOWN
        return ModuleHomomorphismEvidence(f.hom_id, :INCONCLUSIVE, "complete_finite_model",
            checks, M.zero, metrics, "Codomain equality undecided for f(0_M) vs 0_N.")
    elseif dz != :EQUAL
        checks[:preserves_zero] = :REFUTED
        return ModuleHomomorphismEvidence(f.hom_id, :REFUTED, "complete_finite_model",
            checks, (M.zero, fz), metrics, "Zero preservation failed: f(0_M) = $(repr(fz)) != 0_N.")
    end
    checks[:preserves_zero] = :VERIFIED

    # 3. Setoid respectfulness & additivity
    for i in eachindex(elems), j in eachindex(elems)
        m1 = elems[i]; m2 = elems[j]
        eval_count += 1
        eval_count > budget && return ModuleHomomorphismEvidence(f.hom_id, :RESOURCE_LIMIT,
            "complete_finite_model", checks, nothing, metrics, "Budget exceeded during additivity check.")
        if mod_eq(M, m1, m2) == :EQUAL
            if mod_eq(N, vals[i], vals[j]) != :EQUAL
                checks[:eq_respectful] = :REFUTED
                return ModuleHomomorphismEvidence(f.hom_id, :REFUTED, "complete_finite_model",
                    checks, (m1, m2), metrics, "Map failed setoid respectfulness on ($(repr(m1)), $(repr(m2))).")
            end
        end
        lhs = f.apply_fn(M.add(m1, m2))
        rhs = N.add(vals[i], vals[j])
        da = mod_eq(N, lhs, rhs)
        if da == :UNKNOWN
            return ModuleHomomorphismEvidence(f.hom_id, :INCONCLUSIVE, "complete_finite_model",
                checks, (m1, m2), metrics, "Codomain equality undecided during additivity check.")
        elseif da != :EQUAL
            checks[:preserves_add] = :REFUTED
            return ModuleHomomorphismEvidence(f.hom_id, :REFUTED, "complete_finite_model",
                checks, (m1, m2, lhs, rhs), metrics,
                "Additivity failed on ($(repr(m1)), $(repr(m2))): f(m1+m2)=$(repr(lhs)) != f(m1)+f(m2)=$(repr(rhs)).")
        end
    end
    checks[:eq_respectful] = :VERIFIED
    checks[:preserves_add] = :VERIFIED

    # 4. Left scalar preservation: f(r · m) = r · f(m)
    if has_left
        R = M.left_ring
        for r in R.elements, (i, m) in enumerate(elems)
            eval_count += 1
            eval_count > budget && return ModuleHomomorphismEvidence(f.hom_id, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during left scalar check.")
            lhs = f.apply_fn(M.left_action(r, m))
            rhs = N.left_action(r, vals[i])
            ds = mod_eq(N, lhs, rhs)
            if ds == :UNKNOWN
                return ModuleHomomorphismEvidence(f.hom_id, :INCONCLUSIVE, "complete_finite_model",
                    checks, (r, m), metrics, "Codomain equality undecided during left scalar check.")
            elseif ds != :EQUAL
                checks[:preserves_left_scalar] = :REFUTED
                return ModuleHomomorphismEvidence(f.hom_id, :REFUTED, "complete_finite_model",
                    checks, (r, m, lhs, rhs), metrics,
                    "Left scalar preservation failed on (r=$(repr(r)), m=$(repr(m))): f(r·m)=$(repr(lhs)) != r·f(m)=$(repr(rhs)).")
            end
        end
        checks[:preserves_left_scalar] = :VERIFIED
    end

    # 5. Right scalar preservation: f(m · s) = f(m) · s
    if has_right
        S = M.right_ring
        for (i, m) in enumerate(elems), s in S.elements
            eval_count += 1
            eval_count > budget && return ModuleHomomorphismEvidence(f.hom_id, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during right scalar check.")
            lhs = f.apply_fn(M.right_action(m, s))
            rhs = N.right_action(vals[i], s)
            ds = mod_eq(N, lhs, rhs)
            if ds == :UNKNOWN
                return ModuleHomomorphismEvidence(f.hom_id, :INCONCLUSIVE, "complete_finite_model",
                    checks, (m, s), metrics, "Codomain equality undecided during right scalar check.")
            elseif ds != :EQUAL
                checks[:preserves_right_scalar] = :REFUTED
                return ModuleHomomorphismEvidence(f.hom_id, :REFUTED, "complete_finite_model",
                    checks, (m, s, lhs, rhs), metrics,
                    "Right scalar preservation failed on (m=$(repr(m)), s=$(repr(s))): f(m·s)=$(repr(lhs)) != f(m)·s=$(repr(rhs)).")
            end
        end
        checks[:preserves_right_scalar] = :VERIFIED
    end

    metrics[:eval_count] = eval_count
    return ModuleHomomorphismEvidence(
        f.hom_id, :VERIFIED, "complete_finite_model", checks, nothing, metrics,
        "Homomorphism $(f.name): $(M.name) → $(N.name) exhaustively verified ($(eval_count) checks)."
    )
end

"""
    effective_module_hom(M::EffectiveModule, N::EffectiveModule, apply_fn::Function;
        name="f", qualification=:unverified_callback, verify=true, require_verified=false,
        budget=200_000, metadata=Dict{Symbol,Any}()) -> EffectiveModuleHom

Construct an `EffectiveModuleHom` between compatible modules `M` and `N`.
If `verify=true` and `M` is complete finite, exhaustively checks homomorphism laws;
if `require_verified=true` and verification fails, throws `ArgumentError`.
"""
function effective_module_hom(
        M::EffectiveModule,
        N::EffectiveModule,
        apply_fn::Function;
        name::String = "f",
        qualification::Symbol = :unverified_callback,
        verify::Bool = true,
        require_verified::Bool = false,
        budget::Int = 200_000,
        metadata::Dict{Symbol, Any} = Dict{Symbol, Any}())::EffectiveModuleHom
    _assert_compatible_module_pair(M, N, "effective_module_hom($(name))")
    qualification in VALID_HOM_QUALIFICATIONS ||
        throw(ArgumentError("Invalid homomorphism qualification: $(qualification)"))
    hid = hash((:EffectiveModuleHom, name, M.module_id, N.module_id, objectid(apply_fn)))
    prelim = EffectiveModuleHom(name, hid, M, N, M.side, apply_fn, qualification, nothing, metadata)
    ev = verify ? verify_module_homomorphism(prelim; budget=budget) : nothing
    final_qual = if ev !== nothing && ev.status == :VERIFIED
        qualification == :unverified_callback ? :verified_finite : qualification
    else
        qualification
    end
    if require_verified && (ev === nothing || ev.status != :VERIFIED)
        reason = ev === nothing ? "verification skipped" : ev.explanation
        throw(ArgumentError("Module homomorphism $(name) failed verification: $(reason)"))
    end
    return EffectiveModuleHom(name, hid, M, N, M.side, apply_fn, final_qual, ev, metadata)
end

# ---------------------------------------------------------------------------
# 2. Canonical Homomorphisms, Composition & Hom Abelian Group Structure
# ---------------------------------------------------------------------------

function identity_module_hom(M::EffectiveModule; name::String = "id_$(M.name)")
    return effective_module_hom(M, M, x -> x; name=name, qualification=:identity_map, verify=false)
end

function zero_module_hom(M::EffectiveModule, N::EffectiveModule; name::String = "0_$(M.name)→$(N.name)")
    _assert_compatible_module_pair(M, N, "zero_module_hom")
    return effective_module_hom(M, N, _ -> N.zero; name=name, qualification=:zero_map, verify=false)
end

"""
    compose_module_homs(g::EffectiveModuleHom, f::EffectiveModuleHom; name=..., verify=false)

Compose `g ∘ f : domain(f) → codomain(g)`. Strictly checks `f.codomain.module_id == g.domain.module_id`.
"""
function compose_module_homs(
        g::EffectiveModuleHom,
        f::EffectiveModuleHom;
        name::String = "$(g.name)∘$(f.name)",
        verify::Bool = false)
    f.codomain.module_id == g.domain.module_id ||
        throw(ArgumentError("Cannot compose $(g.name) ∘ $(f.name): intermediate module mismatch ('$(f.codomain.name)' vs '$(g.domain.name)')."))
    _assert_compatible_module_pair(f.domain, g.codomain, "compose_module_homs")
    qual = (f.qualification == :unverified_callback || g.qualification == :unverified_callback) ?
           :unverified_callback : :composed
    return effective_module_hom(f.domain, g.codomain, x -> g.apply_fn(f.apply_fn(x));
        name=name, qualification=qual, verify=verify,
        metadata=Dict{Symbol, Any}(:composed_from => (g.hom_id, f.hom_id)))
end

"""
    add_module_homs(f::EffectiveModuleHom, g::EffectiveModuleHom; name=..., verify=false)

Pointwise sum `(f + g)(m) = f(m) + g(m)` in the abelian group `Hom_R(M, N)`.
"""
function add_module_homs(
        f::EffectiveModuleHom,
        g::EffectiveModuleHom;
        name::String = "($(f.name)+$(g.name))",
        verify::Bool = false)
    f.domain.module_id == g.domain.module_id ||
        throw(ArgumentError("add_module_homs: domain mismatch ('$(f.domain.name)' vs '$(g.domain.name)')."))
    f.codomain.module_id == g.codomain.module_id ||
        throw(ArgumentError("add_module_homs: codomain mismatch ('$(f.codomain.name)' vs '$(g.codomain.name)')."))
    N = f.codomain
    qual = (f.qualification == :unverified_callback || g.qualification == :unverified_callback) ?
           :unverified_callback : :pointwise_combination
    return effective_module_hom(f.domain, N, x -> N.add(f.apply_fn(x), g.apply_fn(x));
        name=name, qualification=qual, verify=verify)
end

function neg_module_hom(f::EffectiveModuleHom; name::String = "(-$(f.name))", verify::Bool = false)
    N = f.codomain
    qual = f.qualification == :unverified_callback ? :unverified_callback : :pointwise_combination
    return effective_module_hom(f.domain, N, x -> N.neg(f.apply_fn(x));
        name=name, qualification=qual, verify=verify)
end

sub_module_homs(f::EffectiveModuleHom, g::EffectiveModuleHom; name::String = "($(f.name)-$(g.name))", verify::Bool = false) =
    add_module_homs(f, neg_module_hom(g); name=name, verify=verify)

"""
    scale_module_hom(r, f::EffectiveModuleHom; name=..., verify=false)

Scalar multiple `(r · f)(m) = r · f(m)` in `Hom_R(M, N)`.
Permitted ONLY when the scalar ring `R` is verified commutative (`R.is_commutative == :VERIFIED`);
throws `ArgumentError` for noncommutative rings (where `r · f` fails `R`-linearity in general).
"""
function scale_module_hom(r, f::EffectiveModuleHom; name::String = "($(r)·$(f.name))", verify::Bool = false)
    f.side in (:left, :right) ||
        throw(ArgumentError("scale_module_hom requires a :left or :right module homomorphism."))
    R = module_scalar_ring(f.domain)
    R.is_commutative == :VERIFIED ||
        throw(ArgumentError("Cannot endow Hom_R(M, N) with R-module scaling: ring '$(R.name)' is not verified commutative (is_commutative=$(R.is_commutative))."))
    R.is_valid(r) || throw(ArgumentError("Scalar $(repr(r)) is not valid in $(R.name)"))
    N = f.codomain
    fn = f.side == :left ? (x -> N.left_action(r, f.apply_fn(x))) : (x -> N.right_action(f.apply_fn(x), r))
    qual = f.qualification == :unverified_callback ? :unverified_callback : :pointwise_combination
    return effective_module_hom(f.domain, N, fn; name=name, qualification=qual, verify=verify)
end

"""
    homs_equal_finite(f::EffectiveModuleHom, g::EffectiveModuleHom) -> Symbol

Decide mathematical equality of two homomorphisms `f, g : M → N` on a complete finite domain `M`.
Returns `:EQUAL`, `:NOT_EQUAL`, or `:UNKNOWN`.
"""
function homs_equal_finite(f::EffectiveModuleHom, g::EffectiveModuleHom)::Symbol
    f.domain.module_id == g.domain.module_id ||
        throw(ArgumentError("Domain mismatch in homs_equal_finite"))
    f.codomain.module_id == g.codomain.module_id ||
        throw(ArgumentError("Codomain mismatch in homs_equal_finite"))
    M = f.domain; N = f.codomain
    (M.is_complete_finite && M.elements !== nothing) || return :UNKNOWN
    for m in M.elements
        d = mod_eq(N, f.apply_fn(m), g.apply_fn(m))
        d == :EQUAL || return d
    end
    return :EQUAL
end

# ---------------------------------------------------------------------------
# 3. Injectivity, Surjectivity, Bijectivity & Module Isomorphism Checks
# ---------------------------------------------------------------------------

function check_injective(f::EffectiveModuleHom)
    M = f.domain; N = f.codomain
    (M.is_complete_finite && M.elements !== nothing) ||
        return (status=:UNKNOWN, is_injective=nothing, witness=nothing, reason="Domain $(M.name) is not complete finite.")
    elems = M.elements
    for i in 1:length(elems), j in (i+1):length(elems)
        mod_eq(M, elems[i], elems[j]) == :EQUAL && continue
        d = mod_eq(N, f.apply_fn(elems[i]), f.apply_fn(elems[j]))
        d == :UNKNOWN && return (status=:INCONCLUSIVE, is_injective=nothing, witness=(elems[i], elems[j]), reason="Codomain equality undecided.")
        if d == :EQUAL
            return (status=:VERIFIED, is_injective=false, witness=(elems[i], elems[j]),
                    reason="Not injective: distinct elements $(repr(elems[i])) and $(repr(elems[j])) have equal image.")
        end
    end
    return (status=:VERIFIED, is_injective=true, witness=nothing,
            reason="Exhaustively verified injective on $(length(elems)) elements.")
end

function check_surjective(f::EffectiveModuleHom)
    M = f.domain; N = f.codomain
    (M.is_complete_finite && M.elements !== nothing && N.is_complete_finite && N.elements !== nothing) ||
        return (status=:UNKNOWN, is_surjective=nothing, witness=nothing, reason="Domain or codomain is not complete finite.")
    imgs = [f.apply_fn(m) for m in M.elements]
    for n in N.elements
        found = false
        for y in imgs
            d = mod_eq(N, y, n)
            d == :UNKNOWN && return (status=:INCONCLUSIVE, is_surjective=nothing, witness=n, reason="Codomain equality undecided.")
            if d == :EQUAL
                found = true; break
            end
        end
        if !found
            return (status=:VERIFIED, is_surjective=false, witness=n,
                    reason="Not surjective: $(repr(n)) ∈ $(N.name) has no preimage.")
        end
    end
    return (status=:VERIFIED, is_surjective=true, witness=nothing,
            reason="Exhaustively verified surjective onto $(length(N.elements)) elements.")
end

"""
    check_module_isomorphism(f::EffectiveModuleHom; inverse=nothing, budget=200_000) -> NamedTuple

Verify that `f : M → N` is a genuine module isomorphism (NOT merely an additive group
isomorphism!): checks homomorphism laws (including scalar action!), injectivity,
surjectivity, and constructs/verifies the two-sided inverse module homomorphism `f⁻¹ : N → M`.
"""
function check_module_isomorphism(
        f::EffectiveModuleHom;
        inverse::Union{Nothing, EffectiveModuleHom} = nothing,
        budget::Int = 200_000)
    ev = verify_module_homomorphism(f; budget=budget)
    if ev.status != :VERIFIED
        return (status=ev.status, is_isomorphism=(ev.status == :REFUTED ? false : nothing),
                inverse=nothing, reason="Forward map failed module homomorphism verification: $(ev.explanation)")
    end
    inj = check_injective(f)
    surj = check_surjective(f)
    if inj.status != :VERIFIED || surj.status != :VERIFIED
        return (status=:UNKNOWN, is_isomorphism=nothing, inverse=nothing,
                reason="Bijectivity could not be exhaustively verified.")
    end
    if !inj.is_injective || !surj.is_surjective
        return (status=:VERIFIED, is_isomorphism=false, inverse=nothing,
                reason="Not bijective: injective=$(inj.is_injective), surjective=$(surj.is_surjective).")
    end

    M = f.domain; N = f.codomain
    inv_hom = if inverse !== nothing
        inverse
    else
        # Construct explicit inverse map on finite complete carrier
        pairs = Tuple{Any, Any}[(f.apply_fn(m), m) for m in M.elements]
        inv_fn = function(n)
            for (y, m) in pairs
                if mod_eq(N, y, n) == :EQUAL
                    return m
                end
            end
            throw(ArgumentError("No preimage found for $(repr(n))"))
        end
        effective_module_hom(N, M, inv_fn; name="($(f.name))⁻¹", qualification=:verified_finite, verify=true, budget=budget)
    end

    inv_ev = verify_module_homomorphism(inv_hom; budget=budget)
    if inv_ev.status != :VERIFIED
        return (status=:REFUTED, is_isomorphism=false, inverse=inv_hom,
                reason="Inverse map failed module homomorphism verification: $(inv_ev.explanation)")
    end
    rt1 = homs_equal_finite(compose_module_homs(inv_hom, f), identity_module_hom(M))
    rt2 = homs_equal_finite(compose_module_homs(f, inv_hom), identity_module_hom(N))
    if rt1 != :EQUAL || rt2 != :EQUAL
        return (status=:REFUTED, is_isomorphism=false, inverse=inv_hom,
                reason="Roundtrip identity failed: f⁻¹∘f=$(rt1), f∘f⁻¹=$(rt2).")
    end

    return (status=:VERIFIED, is_isomorphism=true, inverse=inv_hom,
            reason="Verified module isomorphism $(M.name) ≅ $(N.name) preserving addition and scalar action with two-sided inverse.")
end
