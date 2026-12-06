# GEN0-B: Sorted Pattern Matching & Verified Rewrite Rule Generation.

struct RewriteRule
    law::EquationalLaw
    direction::Symbol        # :ltr or :rtl
    pattern::AlgTerm
    replacement::AlgTerm
    conditions::Vector{Pair{AlgTerm, AlgTerm}}
    unbound_vars::Vector{AlgVar}  # variables in replacement/conditions not bound by pattern
end

"""
    match_term(pattern::AlgTerm, target::AlgTerm, env=Dict{String, AlgTerm}()) -> Union{Nothing, Dict{String, AlgTerm}}

Sorted first-order pattern matching.
Checks carrier sort equality at every variable binding and exact `operation_key` equality
at every `AlgApp`. Returns `nothing` on any sort or structural mismatch.
"""
function match_term(pattern::AlgTerm, target::AlgTerm,
        env::Dict{String, AlgTerm} = Dict{String, AlgTerm}())
    if pattern isa AlgVar
        term_carrier(target).decl == pattern.carrier.decl || return nothing
        if haskey(env, pattern.name)
            return alg_term_equal(env[pattern.name], target) ? env : nothing
        else
            env2 = copy(env)
            env2[pattern.name] = target
            return env2
        end
    elseif pattern isa AlgApp && target isa AlgApp
        operation_key(pattern.op) == operation_key(target.op) || return nothing
        length(pattern.args) == length(target.args) || return nothing
        cur_env = env
        for (pa, ta) in zip(pattern.args, target.args)
            cur_env = match_term(pa, ta, cur_env)
            cur_env === nothing && return nothing
        end
        return cur_env
    end
    return nothing
end

"""
    generate_rewrite_rules(laws::Vector{EquationalLaw}; allow_unbound::Bool=false) -> Vector{RewriteRule}

Generate oriented `RewriteRule`s from verified `EquationalLaw`s.
If a direction introduces variables on the target/condition side not bound by the pattern,
it is NOT enabled for automatic rewriting unless `allow_unbound=true` (and even then,
unbound variables are explicitly recorded and never fabricated).
"""
function generate_rewrite_rules(laws::Vector{EquationalLaw}; allow_unbound::Bool=false)
    rules = RewriteRule[]
    for law in laws
        # Forward (:ltr)
        lhs_vnames = Set(v.name for v in alg_term_vars(law.lhs))
        unbound_ltr = AlgVar[v for v in law.variables if !(v.name in lhs_vnames)]
        if isempty(unbound_ltr) || allow_unbound
            push!(rules, RewriteRule(law, :ltr, law.lhs, law.rhs, law.conditions, unbound_ltr))
        end
        # Backward (:rtl)
        if law.bidirectional
            rhs_vnames = Set(v.name for v in alg_term_vars(law.rhs))
            unbound_rtl = AlgVar[v for v in law.variables if !(v.name in rhs_vnames)]
            if isempty(unbound_rtl) || allow_unbound
                push!(rules, RewriteRule(law, :rtl, law.rhs, law.lhs, law.conditions, unbound_rtl))
            end
        end
    end
    return rules
end
