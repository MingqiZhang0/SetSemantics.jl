# JMC-GEN4B-B/C/D/H: Algebra Presentations, Monomial Orders, Directed Rewrite Rules,
# Generic Contextual Reduction & Independently Checkable Rewrite Traces.
#
# Mathematical boundaries:
# - `PresentedNCAlgebra` is a computational presentation K⟨X⟩/I, NOT a SetSemantics
#   constructed quotient algebra (ST3).
# - Equality in K⟨X⟩ is NOT automatically equality in K⟨X⟩/I.
# - Relations with `source_kind == :finite_model_only` are rejected from abstract
#   presentation rewriting.
# - Rule orientation checks `coeff_isunit(domain, lc)` — never silently divides in Z
#   or by symbolic parameters in Q[params].
# - `reduce_nc_poly` reports `:irreducible_expression` or `:reduced_expression`
#   (NEVER `:certified_normal_form` without a valid ConfluenceCertificate).
# - `verify_rewrite_trace` independently recomputes every single rewrite step from
#   the frozen rules and rejects stale `system_hash`es.

# ---------------------------------------------------------------------------
# 1. Admissible Monomial Orders
# ---------------------------------------------------------------------------

abstract type MonomialOrder end

"""
    DegLexOrder

Degree-lexicographic monomial order on words over a finite ordered generator set:
shorter words are smaller; words of equal length are compared lexicographically
according to `rank[g]`.
Admissible well-order: total, well-founded, and compatible with left and right
multiplication (`u ≺ v => xuy ≺ xvy`).
"""
struct DegLexOrder <: MonomialOrder
    generators::Vector{NCGenerator}
    rank::Dict{NCGenerator, Int}

    function DegLexOrder(generators::Vector{NCGenerator})
        rank = Dict{NCGenerator, Int}()
        for (i, g) in enumerate(generators)
            haskey(rank, g) && throw(ArgumentError("Duplicate generator in DegLexOrder: $(g.id)"))
            rank[g] = i
        end
        return new(copy(generators), rank)
    end
end

function compare_words(ord::DegLexOrder, w1::NCGenWord, w2::NCGenWord)::Int
    l1 = length(w1); l2 = length(w2)
    l1 < l2 && return -1
    l1 > l2 && return 1
    for i in 1:l1
        g1 = w1[i]; g2 = w2[i]
        haskey(ord.rank, g1) || throw(ArgumentError("Generator '$(g1.id)' not in DegLexOrder"))
        haskey(ord.rank, g2) || throw(ArgumentError("Generator '$(g2.id)' not in DegLexOrder"))
        r1 = ord.rank[g1]; r2 = ord.rank[g2]
        r1 < r2 && return -1
        r1 > r2 && return 1
    end
    return 0
end

word_lt(ord::MonomialOrder, w1::NCGenWord, w2::NCGenWord)::Bool = compare_words(ord, w1, w2) < 0
word_gt(ord::MonomialOrder, w1::NCGenWord, w2::NCGenWord)::Bool = compare_words(ord, w1, w2) > 0

function sort_words_desc(ord::MonomialOrder, ws::Vector{NCGenWord})::Vector{NCGenWord}
    return sort(ws; lt = (a, b) -> word_gt(ord, a, b))
end

function leading_word(ord::MonomialOrder, p::GeneralNCPoly)::Union{Nothing, NCGenWord}
    iszero(p) && return nothing
    best = nothing
    for w in keys(p.terms)
        if best === nothing || word_gt(ord, w, best)
            best = w
        end
    end
    return best
end

function leading_coeff(ord::MonomialOrder, p::GeneralNCPoly)
    lw = leading_word(ord, p)
    lw === nothing && return nothing
    return p.terms[lw]
end

# ---------------------------------------------------------------------------
# 2. Algebraic Relations & Presented Noncommutative Algebra
# ---------------------------------------------------------------------------

const VALID_RELATION_SOURCES = (
    :user_axiom,
    :equational_law,
    :kernel_checked,
    :derived_critical_pair,
    :derived_characteristic_zero,
    :finite_model_only,
)

"""
    NCRelation

A polynomial relation `poly = 0` in K⟨X⟩ with explicit provenance.
"""
struct NCRelation{D<:CoefficientDomain, C}
    id::String
    name::String
    poly::GeneralNCPoly{D, C}
    source_kind::Symbol
    dependencies::Vector{String}
    law::Union{Nothing, EquationalLaw}
    theorem::Union{Nothing, Theorem}

    function NCRelation(
            id::String,
            name::String,
            poly::GeneralNCPoly{D, C};
            source_kind::Symbol = :user_axiom,
            dependencies::Vector{String} = String[],
            law::Union{Nothing, EquationalLaw} = nothing,
            theorem::Union{Nothing, Theorem} = nothing) where {D<:CoefficientDomain, C}
        source_kind in VALID_RELATION_SOURCES ||
            throw(ArgumentError("Invalid relation source_kind: $(source_kind)"))
        if source_kind == :kernel_checked && theorem === nothing
            throw(ArgumentError("Relation with source_kind=:kernel_checked requires an actual SetSemantics Theorem"))
        end
        return new{D, C}(id, name, poly, source_kind, copy(dependencies), law, theorem)
    end
end

nc_relation(id::String, name::String, poly::GeneralNCPoly; kwargs...) =
    NCRelation(id, name, poly; kwargs...)

nc_relation_eq(id::String, name::String, lhs::GeneralNCPoly, rhs::GeneralNCPoly; kwargs...) =
    NCRelation(id, name, lhs - rhs; kwargs...)

"""
    PresentedNCAlgebra

Computational presentation A = K⟨X⟩ / I of a noncommutative associative unital
algebra over coefficient domain `D`. Explicitly distinct from a SetSemantics
constructed quotient algebra (ST3).
"""
struct PresentedNCAlgebra{D<:CoefficientDomain, C}
    id::String
    name::String
    domain::D
    generators::Vector{NCGenerator}
    relations::Vector{NCRelation{D, C}}
    theory::Union{Nothing, TheorySnapshot}
    presentation_hash::UInt64
end

function _compute_presentation_hash(
        id::String,
        domain::CoefficientDomain,
        generators::Vector{NCGenerator},
        relations::Vector{<:NCRelation})::UInt64
    h = hash((:PresentedNCAlgebra, id, domain))
    for g in generators
        h = hash(g, h)
    end
    for r in relations
        h = hash((r.id, r.poly, r.source_kind), h)
    end
    return UInt64(h)
end

function presented_nc_algebra(
        id::String,
        name::String,
        domain::D,
        generators::Vector{NCGenerator},
        relations::Vector{NCRelation{D, C}};
        theory::Union{Nothing, TheorySnapshot} = nothing) where {D<:CoefficientDomain, C}
    gen_set = Set{NCGenerator}(generators)
    length(gen_set) == length(generators) ||
        throw(ArgumentError("Duplicate generators in PresentedNCAlgebra '$(id)'"))
    for rel in relations
        rel.source_kind == :finite_model_only &&
            throw(ArgumentError("Relation '$(rel.name)' is :finite_model_only and cannot be used as a universal presentation relation"))
        rel.poly.domain == domain ||
            throw(ArgumentError("Relation '$(rel.name)' domain does not match presentation domain"))
        for w in keys(rel.poly.terms), g in w
            g in gen_set || throw(ArgumentError(
                "Relation '$(rel.name)' references generator '$(g.id)' not declared in presentation '$(id)'"))
        end
    end
    ph = _compute_presentation_hash(id, domain, generators, relations)
    return PresentedNCAlgebra{D, C}(id, name, domain, copy(generators), copy(relations), theory, ph)
end

function presented_nc_algebra(
        id::String,
        name::String,
        domain::D,
        generators::Vector{NCGenerator},
        relations::Vector{Any} = Any[];
        theory::Union{Nothing, TheorySnapshot} = nothing) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    typed_rels = NCRelation{D, C}[r for r in relations]
    return presented_nc_algebra(id, name, domain, generators, typed_rels; theory=theory)
end

# ---------------------------------------------------------------------------
# 3. Directed Rewrite Rules & Rewrite Systems
# ---------------------------------------------------------------------------

"""
    DirectedNCRule

An oriented polynomial rewrite rule `lhs_word -> rhs_poly` derived from an
`NCRelation` `rel` such that `lhs_word - rhs_poly` is a unit multiple of `rel.poly`.
"""
struct DirectedNCRule{D<:CoefficientDomain, C}
    id::String
    name::String
    lhs_word::NCGenWord
    rhs_poly::GeneralNCPoly{D, C}
    source_relation::NCRelation{D, C}
    orientation::Symbol          # :order_oriented or :manual_oriented
    is_monic::Bool
    is_order_decreasing::Bool
    presentation_hash::UInt64
end

function _is_strictly_decreasing(ord::MonomialOrder, lhs_word::NCGenWord, rhs_poly::GeneralNCPoly)::Bool
    for w in keys(rhs_poly.terms)
        word_lt(ord, w, lhs_word) || return false
    end
    return true
end

"""
    orient_relation(rel, ord; presentation_hash=UInt64(0)) -> Union{Nothing, DirectedNCRule}

Orient `rel.poly = 0` into `lead_word -> rhs_poly` using `ord`.
Returns `nothing` if `rel.poly` is zero, has empty leading word, or if the leading
coefficient is NOT a unit in `rel.poly.domain` (e.g., `2u + p = 0` in Z or `λu + p = 0` in Q[λ]).
"""
function orient_relation(
        rel::NCRelation{D, C},
        ord::MonomialOrder;
        presentation_hash::UInt64 = UInt64(0)) where {D<:CoefficientDomain, C}
    p = rel.poly
    iszero(p) && return nothing
    lw = leading_word(ord, p)
    (lw === nothing || isempty(lw)) && return nothing
    lc = p.terms[lw]
    coeff_isunit(p.domain, lc) || return nothing
    inv_lc = coeff_inv(p.domain, lc)
    rhs_terms = Dict{NCGenWord, C}()
    for (w, c) in p.terms
        w == lw && continue
        rhs_terms[w] = coeff_neg(p.domain, coeff_mul(p.domain, inv_lc, c))
    end
    rhs = _clean_general_nc_poly(p.domain, rhs_terms)
    decr = _is_strictly_decreasing(ord, lw, rhs)
    return DirectedNCRule{D, C}(
        "rule:" * rel.id, rel.name, lw, rhs, rel,
        :order_oriented, true, decr, presentation_hash)
end

"""
    make_manual_rule(rel, lhs_word, rhs_poly, ord; presentation_hash=UInt64(0)) -> DirectedNCRule

Construct a manually oriented rewrite rule `lhs_word -> rhs_poly` and verify that
`lhs_word - rhs_poly` matches `rel.poly` (up to ±1 unit). Accurately records
whether the rule is order-decreasing under `ord`.
"""
function make_manual_rule(
        rel::NCRelation{D, C},
        lhs_word::NCGenWord,
        rhs_poly::GeneralNCPoly{D, C},
        ord::MonomialOrder;
        presentation_hash::UInt64 = UInt64(0)) where {D<:CoefficientDomain, C}
    isempty(lhs_word) && throw(ArgumentError("Cannot orient empty word () as lhs_word"))
    diff = gnc_term(rel.poly.domain, coeff_one(rel.poly.domain), lhs_word) - rhs_poly
    if diff != rel.poly && diff != -rel.poly
        throw(ArgumentError("Manual rule $(word_string(lhs_word)) -> $(rhs_poly) does not match relation '$(rel.name)'"))
    end
    decr = _is_strictly_decreasing(ord, lhs_word, rhs_poly)
    return DirectedNCRule{D, C}(
        "manual:" * rel.id, rel.name, lhs_word, rhs_poly, rel,
        :manual_oriented, true, decr, presentation_hash)
end

"""
    NCRewriteSystem

A directed rewrite system bound to a `PresentedNCAlgebra` and a `MonomialOrder`.
`is_terminating` is `true` ONLY when `order` is an admissible well-order
(`DegLexOrder`) and EVERY rule is strictly order-decreasing.
"""
struct NCRewriteSystem{D<:CoefficientDomain, C, O<:MonomialOrder}
    presentation::PresentedNCAlgebra{D, C}
    order::O
    rules::Vector{DirectedNCRule{D, C}}
    unoriented_relations::Vector{Pair{String, String}}
    is_terminating::Bool
    termination_basis::String
    system_hash::UInt64
end

function _compute_system_hash(
        pres::PresentedNCAlgebra,
        rules::Vector{<:DirectedNCRule})::UInt64
    h = hash((:NCRewriteSystem, pres.presentation_hash))
    for r in rules
        h = hash((r.id, r.lhs_word, r.rhs_poly, r.is_order_decreasing), h)
    end
    return UInt64(h)
end

function build_rewrite_system(
        pres::PresentedNCAlgebra{D, C},
        ord::O;
        custom_rules::Union{Nothing, Vector{DirectedNCRule{D, C}}} = nothing) where {D<:CoefficientDomain, C, O<:MonomialOrder}
    rules = DirectedNCRule{D, C}[]
    unoriented = Pair{String, String}[]
    if custom_rules !== nothing
        for r in custom_rules
            r.presentation_hash == pres.presentation_hash ||
                throw(ArgumentError("Rule '$(r.id)' presentation_hash does not match presentation '$(pres.id)'"))
            push!(rules, r)
        end
    else
        for rel in pres.relations
            r = orient_relation(rel, ord; presentation_hash=pres.presentation_hash)
            if r === nothing
                lw = leading_word(ord, rel.poly)
                reason = if iszero(rel.poly)
                    "zero relation"
                elseif lw === nothing || isempty(lw)
                    "constant relation (empty leading word)"
                else
                    lc = rel.poly.terms[lw]
                    "leading coefficient $(coeff_format(pres.domain, lc)) is not a unit in $(coeff_domain_name(pres.domain))"
                end
                push!(unoriented, rel.name => reason)
            else
                push!(rules, r)
            end
        end
    end

    all_decr = all(r -> r.is_order_decreasing, rules)
    is_term = (ord isa DegLexOrder) && all_decr && !isempty(rules)
    term_basis = if is_term
        "All $(length(rules)) rule(s) strictly decrease under admissible well-order DegLexOrder (multiset order termination)."
    elseif isempty(rules)
        "No active rewrite rules (trivially terminating)."
    else
        "Not guaranteed terminating: one or more rules are not strictly decreasing under DegLexOrder."
    end
    if isempty(rules)
        is_term = true
    end
    sh = _compute_system_hash(pres, rules)
    return NCRewriteSystem{D, C, O}(pres, ord, rules, unoriented, is_term, term_basis, sh)
end

# ---------------------------------------------------------------------------
# 4. Rewrite Steps, Traces & Independent Verifier
# ---------------------------------------------------------------------------

"""
    NCRewriteStep

Complete, independently checkable record of a single contextual polynomial rewrite step.
"""
struct NCRewriteStep{D<:CoefficientDomain, C}
    step_index::Int
    input_poly::GeneralNCPoly{D, C}
    output_poly::GeneralNCPoly{D, C}
    rule_id::String
    rule_name::String
    matched_word::NCGenWord
    match_pos::Int
    left_context::NCGenWord
    right_context::NCGenWord
    matched_coeff::C
    replacement_poly::GeneralNCPoly{D, C}
end

struct NCRewriteTrace{D<:CoefficientDomain, C}
    system_hash::UInt64
    initial_poly::GeneralNCPoly{D, C}
    final_poly::GeneralNCPoly{D, C}
    steps::Vector{NCRewriteStep{D, C}}
end

struct TraceVerificationResult
    valid::Bool
    reason::String
    checked_steps::Int
end

"""
    verify_rewrite_trace(system::NCRewriteSystem, trace::NCRewriteTrace) -> TraceVerificationResult

Independently verifies every single step of `trace` against the frozen rules in
`system`, without trusting any cached flags. Checks:
1. `trace.system_hash == system.system_hash` (rejects stale traces after rule changes).
2. Chaining: `step[1].input_poly == trace.initial_poly`, `step[i].input_poly == step[i-1].output_poly`,
   and final output matches `trace.final_poly`.
3. Every `rule_id` exists in `system.rules` with matching `presentation_hash`.
4. `matched_word == (left_context..., rule.lhs_word..., right_context...)` at `match_pos`.
5. `input_poly.terms[matched_word] == matched_coeff`.
6. Recomputes `output_poly` from scratch and checks exact equality.
"""
function verify_rewrite_trace(
        system::NCRewriteSystem{D, C},
        trace::NCRewriteTrace{D, C})::TraceVerificationResult where {D, C}
    if trace.system_hash != system.system_hash
        return TraceVerificationResult(false,
            "Stale trace: trace.system_hash ($(trace.system_hash)) != system.system_hash ($(system.system_hash))", 0)
    end
    rule_map = Dict{String, DirectedNCRule{D, C}}(r.id => r for r in system.rules)
    if isempty(trace.steps)
        if trace.initial_poly == trace.final_poly
            return TraceVerificationResult(true, "Empty trace verified (initial == final)", 0)
        else
            return TraceVerificationResult(false, "Empty trace but initial_poly != final_poly", 0)
        end
    end

    current = trace.initial_poly
    for (idx, st) in enumerate(trace.steps)
        if st.input_poly != current
            return TraceVerificationResult(false, "Step $(idx): input_poly does not match previous output", idx - 1)
        end
        haskey(rule_map, st.rule_id) ||
            return TraceVerificationResult(false, "Step $(idx): unknown rule_id '$(st.rule_id)'", idx - 1)
        rule = rule_map[st.rule_id]
        if rule.presentation_hash != system.presentation.presentation_hash
            return TraceVerificationResult(false, "Step $(idx): rule presentation_hash mismatch", idx - 1)
        end
        reconstructed_word = (st.left_context..., rule.lhs_word..., st.right_context...)
        if reconstructed_word != st.matched_word
            return TraceVerificationResult(false, "Step $(idx): context + rule.lhs_word != matched_word", idx - 1)
        end
        if length(st.left_context) + 1 != st.match_pos
            return TraceVerificationResult(false, "Step $(idx): match_pos inconsistent with left_context", idx - 1)
        end
        if !haskey(st.input_poly.terms, st.matched_word)
            return TraceVerificationResult(false, "Step $(idx): matched_word not present in input_poly", idx - 1)
        end
        if st.input_poly.terms[st.matched_word] != st.matched_coeff
            return TraceVerificationResult(false, "Step $(idx): matched_coeff does not match input_poly", idx - 1)
        end
        # Independently recompute output_poly
        rem = Dict{NCGenWord, C}(w => c for (w, c) in st.input_poly.terms if w != st.matched_word)
        recomputed = GeneralNCPoly{D, C}(system.presentation.domain, rem)
        for (rw, rc) in rule.rhs_poly.terms
            new_w = (st.left_context..., rw..., st.right_context...)
            new_c = coeff_mul(system.presentation.domain, st.matched_coeff, rc)
            recomputed = recomputed + gnc_term(system.presentation.domain, new_c, new_w)
        end
        if recomputed != st.output_poly
            return TraceVerificationResult(false, "Step $(idx): recomputed output_poly != recorded output_poly", idx - 1)
        end
        current = st.output_poly
    end

    if current != trace.final_poly
        return TraceVerificationResult(false, "Final step output does not match trace.final_poly", length(trace.steps))
    end
    return TraceVerificationResult(true, "All $(length(trace.steps)) rewrite step(s) independently verified", length(trace.steps))
end

# ---------------------------------------------------------------------------
# 5. Generic Contextual Reduction Engine
# ---------------------------------------------------------------------------

struct NCReductionResult{D<:CoefficientDomain, C}
    status::Symbol                  # :SUCCESS, :RESOURCE_LIMIT, :INCONCLUSIVE
    polynomial::GeneralNCPoly{D, C}
    form_status::Symbol             # :irreducible_expression, :reduced_expression
    trace::NCRewriteTrace{D, C}
    reason::String
    metrics::Dict{Symbol, Any}
end

function _apply_directed_rule_once(
        p::GeneralNCPoly{D, C},
        rule::DirectedNCRule{D, C},
        ord::MonomialOrder,
        step_index::Int) where {D, C}
    lw = rule.lhs_word
    k = length(lw)
    k == 0 && return nothing
    ws = sort_words_desc(ord, collect(keys(p.terms)))
    for w in ws
        n = length(w)
        n >= k || continue
        for i in 1:(n - k + 1)
            if w[i:(i + k - 1)] == lw
                coeff = p.terms[w]
                left_ctx = w[1:(i - 1)]
                right_ctx = w[(i + k):end]
                rem = Dict{NCGenWord, C}(ww => cc for (ww, cc) in p.terms if ww != w)
                res = GeneralNCPoly{D, C}(p.domain, rem)
                for (rw, rc) in rule.rhs_poly.terms
                    new_w = (left_ctx..., rw..., right_ctx...)
                    new_c = coeff_mul(p.domain, coeff, rc)
                    res = res + gnc_term(p.domain, new_c, new_w)
                end
                step = NCRewriteStep{D, C}(
                    step_index, p, res, rule.id, rule.name,
                    w, i, left_ctx, right_ctx, coeff, rule.rhs_poly)
                return step
            end
        end
    end
    return nothing
end

"""
    reduce_nc_poly(system, poly; max_steps=10_000, max_terms=5_000, max_word_length=64) -> NCReductionResult

Deterministic contextual reduction of `poly` under `system`.
Enforces step, term-count, and word-length budgets plus cycle detection.
Never claims `:certified_normal_form` (use `normal_form` with a `ConfluenceCertificate`).
"""
function reduce_nc_poly(
        system::NCRewriteSystem{D, C},
        poly::GeneralNCPoly{D, C};
        max_steps::Int = 10_000,
        max_terms::Int = 5_000,
        max_word_length::Int = 64) where {D, C}
    poly.domain == system.presentation.domain ||
        throw(ArgumentError("Polynomial domain does not match rewrite system domain"))
    gen_set = Set{NCGenerator}(system.presentation.generators)
    for w in keys(poly.terms), g in w
        g in gen_set || throw(ArgumentError(
            "Polynomial contains generator '$(g.id)' not in presentation '$(system.presentation.id)'"))
    end

    current = poly
    steps = NCRewriteStep{D, C}[]
    seen = Set{GeneralNCPoly{D, C}}([current])
    max_seen_terms = length(current.terms)
    max_seen_wlen = isempty(current.terms) ? 0 : maximum(length(w) for w in keys(current.terms))
    rule_checks = 0

    while true
        applied = false
        for rule in system.rules
            rule_checks += 1
            st = _apply_directed_rule_once(current, rule, system.order, length(steps) + 1)
            if st !== nothing
                next_p = st.output_poly
                if length(steps) + 1 > max_steps
                    tr = NCRewriteTrace{D, C}(system.system_hash, poly, current, steps)
                    return NCReductionResult{D, C}(:RESOURCE_LIMIT, current, :reduced_expression, tr,
                        "Rewrite step budget ($(max_steps)) exhausted.",
                        Dict{Symbol, Any}(:steps => length(steps), :rule_checks => rule_checks,
                            :max_terms => max_seen_terms, :max_word_length => max_seen_wlen))
                end
                if length(next_p.terms) > max_terms
                    tr = NCRewriteTrace{D, C}(system.system_hash, poly, current, steps)
                    return NCReductionResult{D, C}(:RESOURCE_LIMIT, current, :reduced_expression, tr,
                        "Polynomial term budget ($(max_terms)) exceeded.",
                        Dict{Symbol, Any}(:steps => length(steps), :rule_checks => rule_checks,
                            :max_terms => max_seen_terms, :max_word_length => max_seen_wlen))
                end
                next_wlen = isempty(next_p.terms) ? 0 : maximum(length(w) for w in keys(next_p.terms))
                if next_wlen > max_word_length
                    tr = NCRewriteTrace{D, C}(system.system_hash, poly, current, steps)
                    return NCReductionResult{D, C}(:RESOURCE_LIMIT, current, :reduced_expression, tr,
                        "Word length budget ($(max_word_length)) exceeded.",
                        Dict{Symbol, Any}(:steps => length(steps), :rule_checks => rule_checks,
                            :max_terms => max_seen_terms, :max_word_length => max_seen_wlen))
                end
                if next_p in seen
                    push!(steps, st)
                    tr = NCRewriteTrace{D, C}(system.system_hash, poly, next_p, steps)
                    return NCReductionResult{D, C}(:INCONCLUSIVE, current, :reduced_expression, tr,
                        "Rewrite cycle detected applying rule '$(rule.name)'.",
                        Dict{Symbol, Any}(:steps => length(steps), :rule_checks => rule_checks,
                            :max_terms => max_seen_terms, :max_word_length => max_seen_wlen,
                            :cycle_rule => rule.id))
                end
                push!(steps, st)
                push!(seen, next_p)
                current = next_p
                max_seen_terms = max(max_seen_terms, length(current.terms))
                max_seen_wlen = max(max_seen_wlen, next_wlen)
                applied = true
                break
            end
        end
        applied || break
    end

    tr = NCRewriteTrace{D, C}(system.system_hash, poly, current, steps)
    return NCReductionResult{D, C}(:SUCCESS, current, :irreducible_expression, tr,
        "Reduced to irreducible expression in $(length(steps)) step(s).",
        Dict{Symbol, Any}(:steps => length(steps), :rule_checks => rule_checks,
            :max_terms => max_seen_terms, :max_word_length => max_seen_wlen,
            :final_terms => length(current.terms)))
end
