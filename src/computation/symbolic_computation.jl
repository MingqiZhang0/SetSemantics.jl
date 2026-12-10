# GEN4A-G: Property-Guided Non-Commutative Symbolic Computation.
#
# Provides:
# 1. `ScalarPoly`: Exact commutative multivariate polynomials over `Rational{BigInt}`
#    (e.g. Q[α, β]) with zero integer overflow.
# 2. `NCPoly`: Exact non-commutative polynomials over `ScalarPoly`, where each
#    monomial is an ordered word `Vector{String}` preserving exact factor order
#    (`["A","B"] != ["B","A"]`).
# 3. `PropertyGuidedSymbolicReduction` (Strategy E):
#    Consumes a `GenerativeTheorySpec`, an `AlgTerm`, and explicit algebraic
#    signature roles (add, mul, neg, zero, one, smul), verifies required
#    properties from `spec.laws` (associativity, left/right distributivity,
#    scalar centrality, commutativity if present), expands strictly within
#    verified properties, and applies user-declared `EquationalLaw`s as
#    oriented rewrite rules with cycle detection, step budget, and full trace.
#
# Mathematical boundary:
# Reports `:reduced_expression` (sound reduction), NEVER falsely claiming
# `:canonical_normal_form` without termination & confluence proof.

# ---------------------------------------------------------------------------
# 1. Exact Commutative Scalar Polynomials over Rational{BigInt}
# ---------------------------------------------------------------------------

const ScalarMonomial = Tuple{Vararg{Pair{String, Int}}}  # sorted (var => exp > 0)

function _norm_scalar_monomial(pairs::AbstractVector)::ScalarMonomial
    acc = Dict{String, Int}()
    for (v, e) in pairs
        e == 0 && continue
        acc[v] = get(acc, v, 0) + e
    end
    ks = sort!(collect(k for (k, e) in acc if e != 0))
    return Tuple(k => acc[k] for k in ks)
end

"""
    ScalarPoly

Exact commutative multivariate polynomial over `Rational{BigInt}`.
"""
struct ScalarPoly
    terms::Dict{ScalarMonomial, Rational{BigInt}}
end

function _clean_scalar_poly(d::Dict{ScalarMonomial, Rational{BigInt}})::ScalarPoly
    out = Dict{ScalarMonomial, Rational{BigInt}}()
    for (m, c) in d
        if !iszero(c)
            out[m] = c
        end
    end
    return ScalarPoly(out)
end

scalar_zero() = ScalarPoly(Dict{ScalarMonomial, Rational{BigInt}}())
scalar_const(c::Union{Integer, Rational}) = iszero(c) ? scalar_zero() :
    ScalarPoly(Dict{ScalarMonomial, Rational{BigInt}}(() => Rational{BigInt}(c)))
scalar_var(name::String) = ScalarPoly(Dict{ScalarMonomial, Rational{BigInt}}((name => 1,) => Rational{BigInt}(1)))

Base.iszero(p::ScalarPoly) = isempty(p.terms)
Base.:(==)(p::ScalarPoly, q::ScalarPoly) = p.terms == q.terms
Base.hash(p::ScalarPoly, h::UInt) = hash(p.terms, h)

function Base.:+(p::ScalarPoly, q::ScalarPoly)
    out = copy(p.terms)
    for (m, c) in q.terms
        out[m] = get(out, m, Rational{BigInt}(0)) + c
    end
    return _clean_scalar_poly(out)
end

Base.:-(p::ScalarPoly) = ScalarPoly(Dict{ScalarMonomial, Rational{BigInt}}(m => -c for (m, c) in p.terms))
Base.:-(p::ScalarPoly, q::ScalarPoly) = p + (-q)

function Base.:*(p::ScalarPoly, q::ScalarPoly)
    out = Dict{ScalarMonomial, Rational{BigInt}}()
    for (m1, c1) in p.terms, (m2, c2) in q.terms
        m = _norm_scalar_monomial(vcat(collect(m1), collect(m2)))
        out[m] = get(out, m, Rational{BigInt}(0)) + c1 * c2
    end
    return _clean_scalar_poly(out)
end

function Base.show(io::IO, p::ScalarPoly)
    if iszero(p)
        print(io, "0")
        return
    end
    ms = sort!(collect(keys(p.terms)); by = m -> (sum(e for (_, e) in m; init=0), m))
    parts = String[]
    for m in ms
        c = p.terms[m]
        c_str = denominator(c) == 1 ? string(numerator(c)) : "($(numerator(c))//$(denominator(c)))"
        if isempty(m)
            push!(parts, c_str)
        else
            m_str = join([e == 1 ? v : "$(v)^$(e)" for (v, e) in m], "*")
            if c == 1
                push!(parts, m_str)
            elseif c == -1
                push!(parts, "-$(m_str)")
            else
                push!(parts, "$(c_str)*$(m_str)")
            end
        end
    end
    print(io, join(parts, " + "))
end

# ---------------------------------------------------------------------------
# 2. Exact Non-Commutative Polynomials over ScalarPoly
# ---------------------------------------------------------------------------

const NCWord = Tuple{Vararg{String}}  # ordered word: () = identity I, ("A","B") != ("B","A")

"""
    NCPoly

Exact non-commutative polynomial over `ScalarPoly`.
Preserves exact factor ordering in every monomial word.
"""
struct NCPoly
    terms::Dict{NCWord, ScalarPoly}
end

function _clean_nc_poly(d::Dict{NCWord, ScalarPoly})::NCPoly
    out = Dict{NCWord, ScalarPoly}()
    for (w, c) in d
        if !iszero(c)
            out[w] = c
        end
    end
    return NCPoly(out)
end

nc_zero() = NCPoly(Dict{NCWord, ScalarPoly}())
nc_one() = NCPoly(Dict{NCWord, ScalarPoly}(() => scalar_const(1)))
nc_gen(name::String) = NCPoly(Dict{NCWord, ScalarPoly}((name,) => scalar_const(1)))
nc_term(coeff::ScalarPoly, word::NCWord) = iszero(coeff) ? nc_zero() : NCPoly(Dict{NCWord, ScalarPoly}(word => coeff))

Base.iszero(p::NCPoly) = isempty(p.terms)
Base.:(==)(p::NCPoly, q::NCPoly) = p.terms == q.terms
Base.hash(p::NCPoly, h::UInt) = hash(p.terms, h)

function Base.:+(p::NCPoly, q::NCPoly)
    out = copy(p.terms)
    for (w, c) in q.terms
        out[w] = get(out, w, scalar_zero()) + c
    end
    return _clean_nc_poly(out)
end

Base.:-(p::NCPoly) = NCPoly(Dict{NCWord, ScalarPoly}(w => -c for (w, c) in p.terms))
Base.:-(p::NCPoly, q::NCPoly) = p + (-q)

function Base.:*(s::ScalarPoly, p::NCPoly)
    iszero(s) && return nc_zero()
    return _clean_nc_poly(Dict{NCWord, ScalarPoly}(w => s * c for (w, c) in p.terms))
end

function Base.:*(p::NCPoly, q::NCPoly)
    out = Dict{NCWord, ScalarPoly}()
    for (w1, c1) in p.terms, (w2, c2) in q.terms
        w = (w1..., w2...)   # non-commutative concatenation!
        out[w] = get(out, w, scalar_zero()) + c1 * c2
    end
    return _clean_nc_poly(out)
end

function Base.show(io::IO, p::NCPoly)
    if iszero(p)
        print(io, "0")
        return
    end
    ws = sort!(collect(keys(p.terms)); by = w -> (length(w), w))
    parts = String[]
    for w in ws
        c = p.terms[w]
        w_str = isempty(w) ? "I" : join(w, "*")
        c_str = length(c.terms) > 1 ? "($(c))" : string(c)
        if c == scalar_const(1)
            push!(parts, w_str)
        elseif c == scalar_const(-1)
            push!(parts, "-$(w_str)")
        else
            push!(parts, "$(c_str)*$(w_str)")
        end
    end
    print(io, join(parts, " + "))
end

# ---------------------------------------------------------------------------
# 3. Oriented NC Rewrite Rules Extracted from User `EquationalLaw`s
# ---------------------------------------------------------------------------

struct NCRewriteRule
    law_name::String
    lhs_word::NCWord
    rhs_poly::NCPoly
    law::EquationalLaw
end

# ---------------------------------------------------------------------------
# 4. Property-Guided Conversion from `AlgTerm` to `NCPoly` & Reduction
# ---------------------------------------------------------------------------

"""
    AlgebraicRoleBindings

Explicit binding of user-defined operations in a `GenerativeTheorySpec` to
algebraic roles for symbolic reduction (never guessed from operation names!).
"""
struct AlgebraicRoleBindings
    add_op::UniversalOperation
    mul_op::UniversalOperation
    neg_op::Union{Nothing, UniversalOperation}
    zero_op::Union{Nothing, UniversalOperation}
    one_op::Union{Nothing, UniversalOperation}
    smul_op::Union{Nothing, UniversalOperation}
    scalar_add_op::Union{Nothing, UniversalOperation}
    scalar_mul_op::Union{Nothing, UniversalOperation}
end

function _law_is_scalar_left_compat(law::EquationalLaw, mul_key::String, smul_key::String)::Bool
    isempty(law.conditions) || return false
    # mul(smul(α, x), y) = smul(α, mul(x, y))
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, mul_key) && _is_binary_op_app(r, smul_key) || return false
        _is_binary_op_app(l.args[1], smul_key) && _is_binary_op_app(r.args[2], mul_key) || return false
        a1, x1 = l.args[1].args[1], l.args[1].args[2]
        y1 = l.args[2]
        a2 = r.args[1]
        x2, y2 = r.args[2].args[1], r.args[2].args[2]
        return alg_term_equal(a1, a2) && alg_term_equal(x1, x2) && alg_term_equal(y1, y2)
    end
    return check_dir(law.lhs, law.rhs) || check_dir(law.rhs, law.lhs)
end

function _law_is_scalar_right_compat(law::EquationalLaw, mul_key::String, smul_key::String)::Bool
    isempty(law.conditions) || return false
    # mul(x, smul(α, y)) = smul(α, mul(x, y))
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, mul_key) && _is_binary_op_app(r, smul_key) || return false
        _is_binary_op_app(l.args[2], smul_key) && _is_binary_op_app(r.args[2], mul_key) || return false
        x1 = l.args[1]
        a1, y1 = l.args[2].args[1], l.args[2].args[2]
        a2 = r.args[1]
        x2, y2 = r.args[2].args[1], r.args[2].args[2]
        return alg_term_equal(a1, a2) && alg_term_equal(x1, x2) && alg_term_equal(y1, y2)
    end
    return check_dir(law.lhs, law.rhs) || check_dir(law.rhs, law.lhs)
end

function _resolve_scalar_centrality(spec::GenerativeTheorySpec, mul_op::UniversalOperation, smul_op::UniversalOperation)
    mk = operation_key(mul_op)
    sk = operation_key(smul_op)
    left_law = nothing
    right_law = nothing
    for law in spec.laws
        if left_law === nothing && _law_is_scalar_left_compat(law, mk, sk)
            left_law = law
        end
        if right_law === nothing && _law_is_scalar_right_compat(law, mk, sk)
            right_law = law
        end
    end
    return (left_law !== nothing && right_law !== nothing, left_law, right_law)
end

function _term_to_scalar_poly(t::AlgTerm, roles::AlgebraicRoleBindings)::Union{Nothing, ScalarPoly}
    if t isa AlgVar
        return scalar_var(t.name)
    elseif t isa AlgApp
        ok = operation_key(t.op)
        if roles.scalar_add_op !== nothing && ok == operation_key(roles.scalar_add_op)
            s1 = _term_to_scalar_poly(t.args[1], roles)
            s2 = _term_to_scalar_poly(t.args[2], roles)
            (s1 !== nothing && s2 !== nothing) && return s1 + s2
        elseif roles.scalar_mul_op !== nothing && ok == operation_key(roles.scalar_mul_op)
            s1 = _term_to_scalar_poly(t.args[1], roles)
            s2 = _term_to_scalar_poly(t.args[2], roles)
            (s1 !== nothing && s2 !== nothing) && return s1 * s2
        end
    end
    return nothing
end

function _term_to_nc_poly(t::AlgTerm, roles::AlgebraicRoleBindings)::Union{Nothing, NCPoly}
    if t isa AlgVar
        return nc_gen(t.name)
    elseif t isa AlgApp
        ok = operation_key(t.op)
        if ok == operation_key(roles.add_op)
            p1 = _term_to_nc_poly(t.args[1], roles)
            p2 = _term_to_nc_poly(t.args[2], roles)
            (p1 !== nothing && p2 !== nothing) && return p1 + p2
        elseif ok == operation_key(roles.mul_op)
            p1 = _term_to_nc_poly(t.args[1], roles)
            p2 = _term_to_nc_poly(t.args[2], roles)
            (p1 !== nothing && p2 !== nothing) && return p1 * p2
        elseif roles.neg_op !== nothing && ok == operation_key(roles.neg_op)
            p1 = _term_to_nc_poly(t.args[1], roles)
            p1 !== nothing && return -p1
        elseif roles.zero_op !== nothing && ok == operation_key(roles.zero_op)
            return nc_zero()
        elseif roles.one_op !== nothing && ok == operation_key(roles.one_op)
            return nc_one()
        elseif roles.smul_op !== nothing && ok == operation_key(roles.smul_op)
            s = _term_to_scalar_poly(t.args[1], roles)
            p = _term_to_nc_poly(t.args[2], roles)
            (s !== nothing && p !== nothing) && return s * p
        elseif isempty(t.args)
            # Nullary algebra generator constant (e.g. A(), B())
            gname = if t.op isa NullaryOperation
                replace(t.op.op_map.display_name, r"\s+nullary operation$" => "")
            else
                ok
            end
            return nc_gen(gname)
        end
    end
    return nothing
end

function _extract_nc_rewrite_rules(laws::Vector{EquationalLaw}, roles::AlgebraicRoleBindings)::Vector{NCRewriteRule}
    rules = NCRewriteRule[]
    for law in laws
        isempty(law.conditions) || continue
        # Only orient ground / generator relations (no universally quantified variables)
        isempty(law.variables) || continue
        lp = _term_to_nc_poly(law.lhs, roles)
        rp = _term_to_nc_poly(law.rhs, roles)
        (lp === nothing || rp === nothing) && continue
        diff = lp - rp
        iszero(diff) && continue

        # Pick leading word by (length desc, lexicographic desc) for deterministic orientation
        ws = sort!(collect(keys(diff.terms)); by = w -> (-length(w), w), rev=false)
        # Among max-length words, pick lexicographically largest
        max_len = maximum(length(w) for w in ws)
        max_ws = sort!([w for w in ws if length(w) == max_len])
        lead_w = max_ws[end]
        lead_c = diff.terms[lead_w]
        # Require lead_c to be a nonzero scalar constant (invertible in Q)
        if length(lead_c.terms) == 1 && haskey(lead_c.terms, ())
            inv_c = scalar_const(inv(lead_c.terms[()]))
            rest = NCPoly(Dict{NCWord, ScalarPoly}(w => -inv_c * c for (w, c) in diff.terms if w != lead_w))
            push!(rules, NCRewriteRule(law.name, lead_w, rest, law))
        end
    end
    return rules
end

function _apply_nc_rule_once(p::NCPoly, rule::NCRewriteRule)
    lw = rule.lhs_word
    k = length(lw)
    k == 0 && return (false, p)
    ws = sort!(collect(keys(p.terms)); by = w -> (-length(w), w))
    for w in ws
        n = length(w)
        n >= k || continue
        for i in 1:(n - k + 1)
            if w[i:(i+k-1)] == lw
                coeff = p.terms[w]
                prefix = w[1:(i-1)]
                suffix = w[(i+k):end]
                # Replace coeff * (prefix * lw * suffix) with coeff * (prefix * rhs_poly * suffix)
                rem_terms = Dict{NCWord, ScalarPoly}(ww => cc for (ww, cc) in p.terms if ww != w)
                res = NCPoly(rem_terms)
                for (rw, rc) in rule.rhs_poly.terms
                    new_w = (prefix..., rw..., suffix...)
                    res = res + nc_term(coeff * rc, new_w)
                end
                return (true, res)
            end
        end
    end
    return (false, p)
end

# ---------------------------------------------------------------------------
# Strategy E: Property-Guided Non-Commutative Symbolic Reduction
# ---------------------------------------------------------------------------

function _check_symbolic_reduction(task::ComputationTask, _rep::Union{Nothing, EffectiveRepresentation})
    haskey(task.payload, :term) || return (false, "Missing :term in payload", PropertyEvidence[])
    haskey(task.payload, :roles) || return (false, "Missing :roles::AlgebraicRoleBindings in payload", PropertyEvidence[])
    roles = task.payload[:roles]::AlgebraicRoleBindings
    spec = task.spec

    evs = PropertyEvidence[]
    # 1. Multiplication associativity required for word flattening
    assoc_mul = resolve_property_evidence(spec, :associative, roles.mul_op)
    assoc_mul === nothing &&
        return (false, "Missing verified associativity for multiplication $(operation_key(roles.mul_op))", PropertyEvidence[])
    push!(evs, assoc_mul)

    # 2. Left & right distributivity required for polynomial expansion
    ldist = resolve_property_evidence(spec, :left_distributive, roles.mul_op; secondary_op=roles.add_op)
    ldist === nothing &&
        return (false, "Missing verified left distributivity of $(operation_key(roles.mul_op)) over $(operation_key(roles.add_op))", PropertyEvidence[])
    rdist = resolve_property_evidence(spec, :right_distributive, roles.mul_op; secondary_op=roles.add_op)
    rdist === nothing &&
        return (false, "Missing verified right distributivity of $(operation_key(roles.mul_op)) over $(operation_key(roles.add_op))", PropertyEvidence[])
    push!(evs, ldist, rdist)

    # 3. If smul is used, verify scalar centrality (left & right compatibility with mul)
    if roles.smul_op !== nothing
        ok_sc, l_sc, r_sc = _resolve_scalar_centrality(spec, roles.mul_op, roles.smul_op)
        ok_sc || return (false, "Missing verified scalar centrality (bilinearity) for $(operation_key(roles.smul_op)) with $(operation_key(roles.mul_op))", PropertyEvidence[])
        push!(evs, PropertyEvidence(:scalar_central, operation_key(roles.smul_op), _law_source_tier(l_sc), l_sc, r_sc, _theory_identity(spec.theory)))
    end

    # 4. Optional commutativity check (never assumed!)
    comm_mul = resolve_property_evidence(spec, :commutative, roles.mul_op)
    if comm_mul !== nothing
        push!(evs, comm_mul)
    end

    return (true, "Required algebraic properties (associativity, distributivity, scalar centrality) verified", evs)
end

function _exec_symbolic_reduction(task::ComputationTask, _rep::Union{Nothing, EffectiveRepresentation}, evs::Vector{PropertyEvidence})
    t = task.payload[:term]::AlgTerm
    roles = task.payload[:roles]::AlgebraicRoleBindings
    extra_laws = get(task.payload, :relation_laws, EquationalLaw[])
    all_laws = vcat(task.spec.laws, extra_laws)

    poly = _term_to_nc_poly(t, roles)
    if poly === nothing
        return ComputationResult(:UNSUPPORTED, nothing, :reduce_symbolic,
            "PropertyGuidedSymbolicReduction",
            "Term $(alg_term_string(t)) contains operations outside the bound algebraic roles.",
            ComputationalEvidence(:executed, task.spec.theory))
    end

    expanded_monomials = length(poly.terms)
    trace = Any[(step=0, rule="expand_via_distributivity_and_associativity", expr=string(poly))]
    rules = _extract_nc_rewrite_rules(all_laws, roles)

    seen_states = Set{NCPoly}([poly])
    steps = 0
    applied_laws = String[ev.law.name for ev in evs if ev.law !== nothing]

    while true
        changed = false
        for rule in rules
            ok, next_poly = _apply_nc_rule_once(poly, rule)
            if ok
                steps += 1
                if steps > task.budget
                    ce = ComputationalEvidence(:conditional_mathematical, task.spec.theory;
                        dependencies=unique(applied_laws), trace=trace,
                        limitations=["Rewrite step budget ($(task.budget)) exhausted; result is partial."])
                    return ComputationResult(:RESOURCE_LIMIT, poly, :reduce_symbolic,
                        "PropertyGuidedSymbolicReduction",
                        "Symbolic reduction exceeded step budget ($(task.budget)).",
                        ce; metrics=Dict{Symbol, Any}(
                            :initial_nodes => alg_term_size(t),
                            :expanded_monomials => expanded_monomials,
                            :rewrite_steps => steps))
                end
                if next_poly in seen_states
                    ce = ComputationalEvidence(:conditional_mathematical, task.spec.theory;
                        dependencies=unique(applied_laws), trace=trace,
                        limitations=["Rewrite cycle detected; stopped to guarantee termination."])
                    return ComputationResult(:INCONCLUSIVE, poly, :reduce_symbolic,
                        "PropertyGuidedSymbolicReduction",
                        "Rewrite cycle detected applying '$(rule.law_name)'.",
                        ce; metrics=Dict{Symbol, Any}(
                            :initial_nodes => alg_term_size(t),
                            :expanded_monomials => expanded_monomials,
                            :rewrite_steps => steps))
                end
                push!(seen_states, next_poly)
                push!(applied_laws, rule.law_name)
                push!(trace, (step=steps, rule=rule.law_name, lhs=rule.lhs_word, expr=string(next_poly)))
                poly = next_poly
                changed = true
                break
            end
        end
        changed || break
    end

    # Note: we explicitly report :reduced_expression (sound reduction), NOT :canonical_normal_form!
    ce = ComputationalEvidence(:proof_producing, task.spec.theory;
        dependencies=unique(applied_laws),
        trace=trace,
        limitations=[
            "Sound reduction (:reduced_expression) under declared laws; does NOT claim unique canonical normal form without termination & confluence proof.",
            "Not yet compiled to a single SetSemantics KernelChecked theorem."
        ])
    return ComputationResult(:SUCCESS,
        (polynomial=poly, status_tag=:reduced_expression),
        :reduce_symbolic, "PropertyGuidedSymbolicReduction",
        "Reduced $(alg_term_string(t)) to $(poly) in $(steps) rewrite step(s) preserving non-commutative order.",
        ce; metrics=Dict{Symbol, Any}(
            :initial_nodes => alg_term_size(t),
            :expanded_monomials => expanded_monomials,
            :final_monomials => length(poly.terms),
            :rewrite_steps => steps))
end

const STRATEGY_SYMBOLIC_REDUCTION = ComputationStrategy(
    "PropertyGuidedSymbolicReduction", :reduce_symbolic, 100,
    _check_symbolic_reduction, _exec_symbolic_reduction)

"""
    reduce_symbolic_expression(spec::GenerativeTheorySpec, term::AlgTerm, roles::AlgebraicRoleBindings;
        relation_laws=EquationalLaw[], budget=10_000, registry=default_strategy_registry()) -> ComputationResult

Property-guided non-commutative symbolic reduction of `term` under `spec`.
"""
function reduce_symbolic_expression(
        spec::GenerativeTheorySpec,
        term::AlgTerm,
        roles::AlgebraicRoleBindings;
        relation_laws::Vector{EquationalLaw} = EquationalLaw[],
        budget::Int = 10_000,
        registry::StrategyRegistry = default_strategy_registry())
    task = ComputationTask(:reduce_symbolic, spec,
        Dict{Symbol, Any}(:term => term, :roles => roles, :relation_laws => relation_laws);
        budget=budget)
    return select_and_execute(task, nothing; registry=registry)
end
