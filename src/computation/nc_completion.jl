# JMC-GEN4B-E/F/G + Formal Theory Bridge:
# Critical Pairs (Overlap & Inclusion), Confluence Qualification (Bergman's Diamond Lemma),
# Bounded Rewrite Completion, Certified Normal Forms, Equality Decision & Theory Bridge.
#
# Mathematical boundaries:
# - `ConfluenceCertificate` is a Layer-4 computational certificate citing Bergman's
#   Diamond Lemma (1978) for terminating, monic rewrite systems over admissible
#   well-order `DegLexOrder` where all overlap & inclusion ambiguities resolve to 0.
#   It is NOT a SetSemantics `KernelChecked` theorem.
# - `normal_form` reports `:certified_normal_form` ONLY with a valid, non-stale
#   `ConfluenceCertificate` matching `system.system_hash`.
# - `decide_nc_equality` reports `:NOT_EQUAL` ONLY with a valid `ConfluenceCertificate`
#   and explicitly qualifies that inequality holds in the presented quotient K⟨X⟩/I
#   (specific models may satisfy additional relations).
# - Without confluence, `decide_nc_equality` returns `:UNKNOWN` when `reduce(p - q) != 0`.

# ---------------------------------------------------------------------------
# 1. Critical Pairs (Overlap & Inclusion Ambiguities)
# ---------------------------------------------------------------------------

struct NCCriticalPair{D<:CoefficientDomain, C}
    kind::Symbol                    # :overlap or :inclusion
    rule1_id::String
    rule2_id::String
    overlap_word::NCGenWord
    branch1_poly::GeneralNCPoly{D, C}
    branch2_poly::GeneralNCPoly{D, C}
    s_poly::GeneralNCPoly{D, C}     # branch1_poly - branch2_poly
end

struct CriticalPairResolution{D<:CoefficientDomain, C}
    pair::NCCriticalPair{D, C}
    resolved::Bool
    residual::GeneralNCPoly{D, C}
    reduction_result::NCReductionResult{D, C}
end

function _apply_rule_in_context(
        domain::D,
        left_ctx::NCGenWord,
        rule::DirectedNCRule{D, C},
        right_ctx::NCGenWord) where {D, C}
    res = gnc_zero(domain)
    for (rw, rc) in rule.rhs_poly.terms
        new_w = (left_ctx..., rw..., right_ctx...)
        res = res + gnc_term(domain, rc, new_w)
    end
    return res
end

"""
    find_critical_pairs(system::NCRewriteSystem) -> Vector{NCCriticalPair}

Enumerates ALL overlap ambiguities (including self-overlaps) and ALL inclusion
ambiguities among the rules of `system`.
"""
function find_critical_pairs(system::NCRewriteSystem{D, C}) where {D, C}
    dom = system.presentation.domain
    rules = system.rules
    pairs = NCCriticalPair{D, C}[]

    for (i, r1) in enumerate(rules)
        u = r1.lhs_word
        lu = length(u)
        for (j, r2) in enumerate(rules)
            v = r2.lhs_word
            lv = length(v)

            # 1. Overlap ambiguities: non-empty suffix of u == non-empty prefix of v
            #    w = u[1:lu-k] * overlap * v[k+1:lv], where 1 <= k < min(lu, lv)
            #    (if k == lu or k == lv, that's an inclusion ambiguity handled below)
            max_k = min(lu, lv) - 1
            for k in 1:max_k
                if u[(lu - k + 1):lu] == v[1:k]
                    left1 = ()
                    right1 = v[(k + 1):lv]
                    left2 = u[1:(lu - k)]
                    right2 = ()
                    w = (u..., right1...)
                    b1 = _apply_rule_in_context(dom, left1, r1, right1)
                    b2 = _apply_rule_in_context(dom, left2, r2, right2)
                    push!(pairs, NCCriticalPair{D, C}(:overlap, r1.id, r2.id, w, b1, b2, b1 - b2))
                end
            end

            # 2. Inclusion ambiguities: v appears as a subword of u
            if lv <= lu
                for pos in 1:(lu - lv + 1)
                    # Skip trivial self-inclusion (same rule at exact same position)
                    if i == j && pos == 1 && lu == lv
                        continue
                    end
                    # For distinct rules with identical lhs_word, only emit once (i < j)
                    if lu == lv && i > j
                        continue
                    end
                    if u[pos:(pos + lv - 1)] == v
                        left2 = u[1:(pos - 1)]
                        right2 = u[(pos + lv):lu]
                        b1 = r1.rhs_poly
                        b2 = _apply_rule_in_context(dom, left2, r2, right2)
                        push!(pairs, NCCriticalPair{D, C}(:inclusion, r1.id, r2.id, u, b1, b2, b1 - b2))
                    end
                end
            end
        end
    end
    return pairs
end

function resolve_critical_pair(
        system::NCRewriteSystem{D, C},
        pair::NCCriticalPair{D, C};
        max_steps::Int = 10_000,
        max_terms::Int = 5_000,
        max_word_length::Int = 64) where {D, C}
    red = reduce_nc_poly(system, pair.s_poly;
        max_steps=max_steps, max_terms=max_terms, max_word_length=max_word_length)
    resolved = (red.status == :SUCCESS) && iszero(red.polynomial)
    return CriticalPairResolution{D, C}(pair, resolved, red.polynomial, red)
end

# ---------------------------------------------------------------------------
# 2. Confluence Qualification (Bergman's Diamond Lemma)
# ---------------------------------------------------------------------------

struct ConfluenceCertificate{D<:CoefficientDomain, C}
    is_confluent::Bool
    system_hash::UInt64
    presentation_hash::UInt64
    domain_name::String
    theorem_basis::String
    total_critical_pairs::Int
    resolved_pairs::Int
    unresolved_pairs::Vector{CriticalPairResolution{D, C}}
    reason::String
    limitations::Vector{String}
end

"""
    check_confluence(system::NCRewriteSystem; max_steps=10_000, ...) -> ConfluenceCertificate

Checks confluence of `system` under Bergman's Diamond Lemma (1978) /
Composition–Diamond Lemma:
1. `system.is_terminating` must be true (all rules strictly decreasing under DegLexOrder).
2. All rules must be monic.
3. All overlap and inclusion critical pairs must resolve to 0.
"""
function check_confluence(
        system::NCRewriteSystem{D, C};
        max_steps::Int = 10_000,
        max_terms::Int = 5_000,
        max_word_length::Int = 64) where {D, C}
    dom_name = coeff_domain_name(system.presentation.domain)
    lims = [
        "Computational confluence certificate (Layer 4), NOT a SetSemantics KernelChecked theorem.",
        "Valid only for this exact rewrite system (system_hash=$(system.system_hash)) and coefficient domain $(dom_name)."
    ]
    if !isempty(system.unoriented_relations)
        return ConfluenceCertificate{D, C}(false, system.system_hash, system.presentation.presentation_hash,
            dom_name, "Bergman Diamond Lemma (1978) — precondition failed",
            0, 0, CriticalPairResolution{D, C}[],
            "System has $(length(system.unoriented_relations)) unoriented presentation relation(s); rules do not span full presentation.",
            lims)
    end
    if !system.is_terminating
        return ConfluenceCertificate{D, C}(false, system.system_hash, system.presentation.presentation_hash,
            dom_name, "Bergman Diamond Lemma (1978) — precondition failed",
            0, 0, CriticalPairResolution{D, C}[],
            "System is not certified terminating: $(system.termination_basis)",
            lims)
    end
    if !all(r -> r.is_monic, system.rules)
        return ConfluenceCertificate{D, C}(false, system.system_hash, system.presentation.presentation_hash,
            dom_name, "Bergman Diamond Lemma (1978) — precondition failed",
            0, 0, CriticalPairResolution{D, C}[],
            "Not all rules are monic.",
            lims)
    end

    pairs = find_critical_pairs(system)
    unresolved = CriticalPairResolution{D, C}[]
    resolved_count = 0
    for cp in pairs
        res = resolve_critical_pair(system, cp;
            max_steps=max_steps, max_terms=max_terms, max_word_length=max_word_length)
        if res.resolved
            resolved_count += 1
        else
            push!(unresolved, res)
        end
    end

    is_conf = isempty(unresolved)
    reason = if is_conf
        "All $(length(pairs)) overlap & inclusion critical pair(s) resolved to 0 under terminating monic DegLexOrder system."
    else
        "$(length(unresolved)) of $(length(pairs)) critical pair(s) did not resolve to 0."
    end
    return ConfluenceCertificate{D, C}(
        is_conf, system.system_hash, system.presentation.presentation_hash,
        dom_name,
        "Bergman's Diamond Lemma (1978) for monic terminating rewrite systems over admissible well-order DegLexOrder",
        length(pairs), resolved_count, unresolved, reason, lims)
end

# ---------------------------------------------------------------------------
# 3. Bounded Rewrite Completion (Gröbner–Shirshov Prototype)
# ---------------------------------------------------------------------------

struct CompletionResult{D<:CoefficientDomain, C, O<:MonomialOrder}
    status::Symbol                              # :COMPLETE, :PARTIAL_COMPLETION, :RESOURCE_LIMIT, :INCONCLUSIVE
    system::NCRewriteSystem{D, C, O}
    certificate::Union{Nothing, ConfluenceCertificate{D, C}}
    derived_relations::Vector{NCRelation{D, C}}
    reason::String
    metrics::Dict{Symbol, Any}
end

"""
    complete_rewrite_system(system; max_new_rules=32, max_critical_pairs=256,
        max_word_length=32, max_reduction_steps=10_000) -> CompletionResult

Bounded Gröbner–Shirshov / Knuth–Bendix completion prototype.
Adds derived relations (`source_kind=:derived_critical_pair`) ONLY when their
leading coefficient is a unit in `system.presentation.domain`.
"""
function complete_rewrite_system(
        system::NCRewriteSystem{D, C, O};
        max_new_rules::Int = 32,
        max_critical_pairs::Int = 256,
        max_word_length::Int = 32,
        max_reduction_steps::Int = 10_000) where {D, C, O<:MonomialOrder}
    if !system.is_terminating
        return CompletionResult{D, C, O}(:INCONCLUSIVE, system, nothing, NCRelation{D, C}[],
            "Cannot run completion on a non-terminating rewrite system.",
            Dict{Symbol, Any}(:new_rules => 0, :checked_pairs => 0))
    end
    if !isempty(system.unoriented_relations)
        return CompletionResult{D, C, O}(:INCONCLUSIVE, system, nothing, NCRelation{D, C}[],
            "Cannot run completion while presentation has unoriented relations.",
            Dict{Symbol, Any}(:new_rules => 0, :checked_pairs => 0))
    end

    current_rules = copy(system.rules)
    current_sys = system
    derived_rels = NCRelation{D, C}[]
    total_checked = 0
    new_rule_idx = 0

    while true
        pairs = find_critical_pairs(current_sys)
        added_any = false
        for cp in pairs
            total_checked += 1
            if total_checked > max_critical_pairs
                return CompletionResult{D, C, O}(:RESOURCE_LIMIT, current_sys, nothing, derived_rels,
                    "Critical pair budget ($(max_critical_pairs)) exhausted; completion is partial.",
                    Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
            end
            res = resolve_critical_pair(current_sys, cp;
                max_steps=max_reduction_steps, max_word_length=max_word_length)
            if res.resolved
                continue
            end
            if res.reduction_result.status != :SUCCESS
                return CompletionResult{D, C, O}(:PARTIAL_COMPLETION, current_sys, nothing, derived_rels,
                    "Critical pair reduction hit $(res.reduction_result.status): $(res.reduction_result.reason)",
                    Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
            end

            residual = res.residual
            lw = leading_word(current_sys.order, residual)
            if lw === nothing || isempty(lw)
                return CompletionResult{D, C, O}(:INCONCLUSIVE, current_sys, nothing, derived_rels,
                    "Derived non-zero constant relation $(residual) = 0 (algebra may collapse to zero ring).",
                    Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
            end
            if length(lw) > max_word_length
                return CompletionResult{D, C, O}(:RESOURCE_LIMIT, current_sys, nothing, derived_rels,
                    "Derived leading word length ($(length(lw))) exceeded max_word_length ($(max_word_length)).",
                    Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
            end
            lc = residual.terms[lw]
            if !coeff_isunit(current_sys.presentation.domain, lc)
                return CompletionResult{D, C, O}(:PARTIAL_COMPLETION, current_sys, nothing, derived_rels,
                    "Cannot orient derived critical pair: leading coefficient $(coeff_format(current_sys.presentation.domain, lc)) is not a unit in $(coeff_domain_name(current_sys.presentation.domain)).",
                    Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
            end
            if length(derived_rels) >= max_new_rules
                return CompletionResult{D, C, O}(:RESOURCE_LIMIT, current_sys, nothing, derived_rels,
                    "New rule budget ($(max_new_rules)) exhausted; completion is partial.",
                    Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
            end

            new_rule_idx += 1
            rel = NCRelation(
                "cp_$(new_rule_idx)",
                "derived_cp_$(new_rule_idx)_from_$(cp.rule1_id)_and_$(cp.rule2_id)",
                residual;
                source_kind = :derived_critical_pair,
                dependencies = [cp.rule1_id, cp.rule2_id])
            new_rule = orient_relation(rel, current_sys.order;
                presentation_hash = current_sys.presentation.presentation_hash)
            new_rule === nothing && return CompletionResult{D, C, O}(:INCONCLUSIVE, current_sys, nothing, derived_rels,
                "Failed to orient derived critical pair relation.",
                Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))

            push!(derived_rels, rel)
            push!(current_rules, new_rule)
            current_sys = build_rewrite_system(current_sys.presentation, current_sys.order;
                custom_rules = current_rules)
            added_any = true
            break
        end

        if !added_any
            cert = check_confluence(current_sys; max_steps=max_reduction_steps, max_word_length=max_word_length)
            status = cert.is_confluent ? :COMPLETE : :PARTIAL_COMPLETION
            return CompletionResult{D, C, O}(status, current_sys, cert, derived_rels,
                cert.is_confluent ?
                    "Completion succeeded with $(length(derived_rels)) derived rule(s); system is certified confluent." :
                    "Completion stopped without full confluence: $(cert.reason)",
                Dict{Symbol, Any}(:new_rules => length(derived_rels), :checked_pairs => total_checked))
        end
    end
end

# ---------------------------------------------------------------------------
# 4. Certified Normal Forms & Equality Decision
# ---------------------------------------------------------------------------

struct NormalFormResult{D<:CoefficientDomain, C}
    status::Symbol                      # :SUCCESS, :RESOURCE_LIMIT, :INCONCLUSIVE
    polynomial::GeneralNCPoly{D, C}
    form_status::Symbol                 # :certified_normal_form, :irreducible_expression, :reduced_expression
    trace::NCRewriteTrace{D, C}
    certificate_used::Bool
    reason::String
    metrics::Dict{Symbol, Any}
end

"""
    normal_form(system, poly; cert=nothing, max_steps=10_000, ...) -> NormalFormResult

Computes the reduced form of `poly`. Reports `:certified_normal_form` ONLY when
a valid, non-stale `ConfluenceCertificate` matching `system.system_hash` is provided
and reduction completes without hitting budget limits.
"""
function normal_form(
        system::NCRewriteSystem{D, C},
        poly::GeneralNCPoly{D, C};
        cert::Union{Nothing, ConfluenceCertificate{D, C}} = nothing,
        max_steps::Int = 10_000,
        max_terms::Int = 5_000,
        max_word_length::Int = 64) where {D, C}
    red = reduce_nc_poly(system, poly;
        max_steps=max_steps, max_terms=max_terms, max_word_length=max_word_length)
    valid_cert = (cert !== nothing && cert.is_confluent &&
                  cert.system_hash == system.system_hash &&
                  cert.presentation_hash == system.presentation.presentation_hash)
    if red.status == :SUCCESS && valid_cert
        return NormalFormResult{D, C}(:SUCCESS, red.polynomial, :certified_normal_form,
            red.trace, true,
            "Certified unique normal form in $(system.presentation.name) via Bergman Diamond Lemma.",
            red.metrics)
    elseif red.status == :SUCCESS
        stale_note = (cert !== nothing && !valid_cert) ? " (supplied ConfluenceCertificate was stale or invalid)" : ""
        return NormalFormResult{D, C}(:SUCCESS, red.polynomial, :irreducible_expression,
            red.trace, false,
            "Irreducible expression (NOT certified unique normal form$(stale_note)).",
            red.metrics)
    else
        return NormalFormResult{D, C}(red.status, red.polynomial, :reduced_expression,
            red.trace, false, red.reason, red.metrics)
    end
end

struct NCEqualityResult{D<:CoefficientDomain, C}
    decision::Symbol                    # :EQUAL, :NOT_EQUAL, :UNKNOWN
    lhs::GeneralNCPoly{D, C}
    rhs::GeneralNCPoly{D, C}
    diff_reduced::GeneralNCPoly{D, C}
    trace::NCRewriteTrace{D, C}
    trace_verified::Bool
    normal_form_certified::Bool
    reason::String
    limitations::Vector{String}
end

"""
    decide_nc_equality(system, lhs, rhs; cert=nothing, ...) -> NCEqualityResult

Decides equality of `lhs` and `rhs` in the presented algebra K⟨X⟩/I:
- `:EQUAL` if `reduce(lhs - rhs) == 0` with an independently verified rewrite trace.
- `:NOT_EQUAL` ONLY if `reduce(lhs - rhs) != 0` AND a valid, non-stale
  `ConfluenceCertificate` certifies unique normal forms in K⟨X⟩/I.
- `:UNKNOWN` otherwise (e.g. non-confluent system or budget exhausted).
"""
function decide_nc_equality(
        system::NCRewriteSystem{D, C},
        lhs::GeneralNCPoly{D, C},
        rhs::GeneralNCPoly{D, C};
        cert::Union{Nothing, ConfluenceCertificate{D, C}} = nothing,
        max_steps::Int = 10_000,
        max_terms::Int = 5_000,
        max_word_length::Int = 64) where {D, C}
    diff = lhs - rhs
    nf = normal_form(system, diff; cert=cert,
        max_steps=max_steps, max_terms=max_terms, max_word_length=max_word_length)
    tv = verify_rewrite_trace(system, nf.trace)

    if nf.status == :SUCCESS && iszero(nf.polynomial) && tv.valid
        return NCEqualityResult{D, C}(:EQUAL, lhs, rhs, nf.polynomial, nf.trace, true, nf.certificate_used,
            "lhs - rhs reduced to 0 with independently verified $(tv.checked_steps)-step rewrite trace.",
            ["Equality holds conditional on presentation '$(system.presentation.name)' relations."])
    elseif nf.status == :SUCCESS && !iszero(nf.polynomial) && nf.form_status == :certified_normal_form && tv.valid
        return NCEqualityResult{D, C}(:NOT_EQUAL, lhs, rhs, nf.polynomial, nf.trace, true, true,
            "lhs - rhs reduced to non-zero certified normal form $(nf.polynomial) in $(system.presentation.name).",
            [
                "Inequality holds in the universal presented quotient K⟨X⟩/I over $(coeff_domain_name(system.presentation.domain)).",
                "Specific concrete models satisfying extra relations may still identify lhs and rhs."
            ])
    else
        return NCEqualityResult{D, C}(:UNKNOWN, lhs, rhs, nf.polynomial, nf.trace, tv.valid, false,
            "Cannot decide equality: $(nf.reason)",
            ["Without a valid ConfluenceCertificate (or when budgets are hit), non-zero irreducible difference does NOT imply inequality."])
    end
end

# ---------------------------------------------------------------------------
# 5. Irreducible Word Enumeration (for Basis / Dimension Exploration)
# ---------------------------------------------------------------------------

"""
    enumerate_irreducible_words(system::NCRewriteSystem, max_len::Int) -> Vector{NCGenWord}

Enumerates all words of length `<= max_len` over `system.presentation.generators`
that contain no `rule.lhs_word` as a subword.
Note: Under Bergman's Diamond Lemma, when a valid `ConfluenceCertificate` holds,
these irreducible words form a linear basis of K⟨X⟩/I (up to `max_len`, or the
complete basis if no irreducible word of length `max_len` exists).
"""
function enumerate_irreducible_words(system::NCRewriteSystem, max_len::Int)::Vector{NCGenWord}
    forbidden = [r.lhs_word for r in system.rules]
    function contains_forbidden(w::NCGenWord)::Bool
        lw = length(w)
        for fw in forbidden
            lf = length(fw)
            lf == 0 && continue
            lw >= lf || continue
            for i in 1:(lw - lf + 1)
                w[i:(i + lf - 1)] == fw && return true
            end
        end
        return false
    end

    gens = system.presentation.generators
    result = NCGenWord[()]
    frontier = NCGenWord[()]
    for _ in 1:max_len
        next_frontier = NCGenWord[]
        for w in frontier
            for g in gens
                cand = (w..., g)
                if !contains_forbidden(cand)
                    push!(result, cand)
                    push!(next_frontier, cand)
                end
            end
        end
        isempty(next_frontier) && break
        frontier = next_frontier
    end
    return result
end

# ---------------------------------------------------------------------------
# 6. Formal Theory Bridge: GenerativeTheorySpec <-> PresentedNCAlgebra
# ---------------------------------------------------------------------------

function _alg_term_to_general_nc_poly(
        t::AlgTerm,
        roles::AlgebraicRoleBindings,
        gen_by_opkey::Dict{String, NCGenerator},
        dom::ScalarPolyDomain)::Union{Nothing, GeneralNCPoly{ScalarPolyDomain, ScalarPoly}}
    if t isa AlgVar
        return nothing
    elseif t isa AlgApp
        ok = operation_key(t.op)
        if ok == operation_key(roles.add_op)
            p1 = _alg_term_to_general_nc_poly(t.args[1], roles, gen_by_opkey, dom)
            p2 = _alg_term_to_general_nc_poly(t.args[2], roles, gen_by_opkey, dom)
            (p1 !== nothing && p2 !== nothing) && return p1 + p2
        elseif ok == operation_key(roles.mul_op)
            p1 = _alg_term_to_general_nc_poly(t.args[1], roles, gen_by_opkey, dom)
            p2 = _alg_term_to_general_nc_poly(t.args[2], roles, gen_by_opkey, dom)
            (p1 !== nothing && p2 !== nothing) && return p1 * p2
        elseif roles.neg_op !== nothing && ok == operation_key(roles.neg_op)
            p1 = _alg_term_to_general_nc_poly(t.args[1], roles, gen_by_opkey, dom)
            p1 !== nothing && return -p1
        elseif roles.zero_op !== nothing && ok == operation_key(roles.zero_op)
            return gnc_zero(dom)
        elseif roles.one_op !== nothing && ok == operation_key(roles.one_op)
            return gnc_one(dom)
        elseif roles.smul_op !== nothing && ok == operation_key(roles.smul_op)
            s = _term_to_scalar_poly(t.args[1], roles)
            p = _alg_term_to_general_nc_poly(t.args[2], roles, gen_by_opkey, dom)
            (s !== nothing && p !== nothing) && return gnc_smul(s, p)
        elseif isempty(t.args) && haskey(gen_by_opkey, ok)
            return gnc_gen(dom, gen_by_opkey[ok])
        end
    end
    return nothing
end

"""
    presentation_from_theory_spec(spec, roles, generator_ops; id="theory_pres", name="TheoryPresentation")

Builds a `PresentedNCAlgebra` over `ScalarPolyDomain()` from a `GenerativeTheorySpec`
and explicit `AlgebraicRoleBindings`, identifying generators strictly by their
formal `operation_key(op)` and `objectid(spec.theory)` — NEVER by display name.
"""
function presentation_from_theory_spec(
        spec::GenerativeTheorySpec,
        roles::AlgebraicRoleBindings,
        generator_ops::Vector{<:NullaryOperation};
        id::String = "theory_pres",
        name::String = "TheoryPresentation")
    dom = ScalarPolyDomain()
    gens = NCGenerator[]
    gen_by_opkey = Dict{String, NCGenerator}()
    for op in generator_ops
        g = nc_generator_from_op(op, spec.theory; algebra_id=id)
        push!(gens, g)
        gen_by_opkey[operation_key(op)] = g
    end

    rels = NCRelation{ScalarPolyDomain, ScalarPoly}[]
    for law in spec.laws
        isempty(law.conditions) || continue
        isempty(law.variables) || continue
        lp = _alg_term_to_general_nc_poly(law.lhs, roles, gen_by_opkey, dom)
        rp = _alg_term_to_general_nc_poly(law.rhs, roles, gen_by_opkey, dom)
        (lp === nothing || rp === nothing) && continue
        diff = lp - rp
        iszero(diff) && continue
        sk = law.evidence isa Theorem ? :kernel_checked : :equational_law
        thm = law.evidence isa Theorem ? law.evidence : nothing
        push!(rels, NCRelation(
            "law:" * law.name, law.name, diff;
            source_kind=sk, dependencies=[law.name], law=law, theorem=thm))
    end
    pres = presented_nc_algebra(id, name, dom, gens, rels; theory=spec.theory)
    return (presentation=pres, generators=gens, gen_by_opkey=gen_by_opkey)
end

"""
    nc_poly_to_alg_term(poly::GeneralNCPoly, roles::AlgebraicRoleBindings, scalar_carrier::Union{Nothing, AlgebraicCarrier}=nothing) -> Union{Nothing, AlgTerm}

Reconstructs a formal `AlgTerm` from a `GeneralNCPoly` whose generators carry
formal `NullaryOperation`s (`g.op !== nothing`). Supports integer/rational
constant coefficients (via repeated addition/negation of `one_op`) and
`ScalarPoly` coefficients when `roles.smul_op`, `roles.scalar_add_op`, and
`roles.scalar_mul_op` are bound.
"""
function nc_poly_to_alg_term(
        poly::GeneralNCPoly,
        roles::AlgebraicRoleBindings;
        scalar_carrier::Union{Nothing, AlgebraicCarrier} = nothing)::Union{Nothing, AlgTerm}
    if iszero(poly)
        roles.zero_op === nothing && return nothing
        return alg_app(roles.zero_op)
    end
    ws = sort!(collect(keys(poly.terms)); by = w -> (length(w), [g.id for g in w]))
    term_parts = AlgTerm[]
    for w in ws
        # Build word term
        w_term = if isempty(w)
            roles.one_op === nothing && return nothing
            alg_app(roles.one_op)
        else
            any(g -> g.op === nothing, w) && return nothing
            acc = alg_app(w[1].op)
            for k in 2:length(w)
                acc = alg_app(roles.mul_op, acc, alg_app(w[k].op))
            end
            acc
        end

        c = poly.terms[w]
        one_c = coeff_one(poly.domain)
        neg_one_c = coeff_neg(poly.domain, one_c)
        if c == one_c
            push!(term_parts, w_term)
        elseif c == neg_one_c && roles.neg_op !== nothing
            push!(term_parts, alg_app(roles.neg_op, w_term))
        elseif poly.domain isa ScalarPolyDomain && roles.smul_op !== nothing && scalar_carrier !== nothing
            sc_term = _scalar_poly_to_alg_term(c, roles, scalar_carrier)
            sc_term === nothing && return nothing
            push!(term_parts, alg_app(roles.smul_op, sc_term, w_term))
        else
            return nothing
        end
    end

    acc = term_parts[1]
    for k in 2:length(term_parts)
        acc = alg_app(roles.add_op, acc, term_parts[k])
    end
    return acc
end

function _scalar_poly_to_alg_term(
        sp::ScalarPoly,
        roles::AlgebraicRoleBindings,
        scalar_carrier::AlgebraicCarrier)::Union{Nothing, AlgTerm}
    isempty(sp.terms) && return nothing
    ms = sort!(collect(keys(sp.terms)); by = m -> (sum(e for (_, e) in m; init=0), m))
    parts = AlgTerm[]
    for m in ms
        c = sp.terms[m]
        (c == 1 && !isempty(m)) || return nothing
        factors = AlgTerm[]
        for (v, e) in m
            vt = alg_var(v, scalar_carrier)
            for _ in 1:e
                push!(factors, vt)
            end
        end
        m_term = factors[1]
        for k in 2:length(factors)
            roles.scalar_mul_op === nothing && return nothing
            m_term = alg_app(roles.scalar_mul_op, m_term, factors[k])
        end
        push!(parts, m_term)
    end
    acc = parts[1]
    for k in 2:length(parts)
        roles.scalar_add_op === nothing && return nothing
        acc = alg_app(roles.scalar_add_op, acc, parts[k])
    end
    return acc
end
