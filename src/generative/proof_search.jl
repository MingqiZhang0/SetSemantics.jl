# GEN0-B: Bounded Equational Proof Search & User-Guided Derivation.
#
# Produces an explicit, inspectable `EquationalProofTrace` binding:
# - theory digest
# - original goal (lhs, rhs, conditions)
# - every step: law, direction, path, sorted substitution, from_term, to_term, condition_proofs
# - search status (:proved, :search_limit, :unknown, :missing_condition) and resource stats.
#
# This engine is UNTRUSTED: every proof trace must be compiled by `proof_compiler.jl`
# and verified by `SetSemantics.checked_proof` to obtain `KernelChecked`.

struct ProofStep
    law::EquationalLaw
    direction::Symbol                     # :ltr or :rtl
    path::Vector{Int}                     # subterm position (Int[] = root)
    substitution::Dict{String, AlgTerm}   # sorted instantiation of all law variables
    from_term::AlgTerm
    to_term::AlgTerm
    condition_indices::Vector{Int}        # 0 = reflexive, k > 0 = matches goal condition k
end

struct EquationalProofTrace
    theory_digest::String
    lhs::AlgTerm
    rhs::AlgTerm
    conditions::Vector{Pair{AlgTerm, AlgTerm}}
    steps::Vector{ProofStep}
    status::Symbol                        # :proved, :search_limit, :unknown, :missing_condition
    missing_conditions::Vector{Pair{AlgTerm, AlgTerm}}
    stats::NamedTuple
end

function _canon_term_key(t::AlgTerm)
    if t isa AlgVar
        return "V:$(t.name):$(t.carrier.decl.semantic_key)"
    elseif t isa AlgApp
        return "A:$(operation_key(t.op))(" * join([_canon_term_key(a) for a in t.args], ",") * ")"
    end
    return string(t)
end

function _match_conditions(inst_conds::Vector{Pair{AlgTerm, AlgTerm}},
        given_conds::Vector{Pair{AlgTerm, AlgTerm}})
    indices = Int[]
    missing = Pair{AlgTerm, AlgTerm}[]
    for (cl, cr) in inst_conds
        if alg_term_equal(cl, cr)
            push!(indices, 0) # reflexive
            continue
        end
        found = 0
        for (i, (gl, gr)) in enumerate(given_conds)
            if alg_term_equal(cl, gl) && alg_term_equal(cr, gr)
                found = i
                break
            elseif alg_term_equal(cl, gr) && alg_term_equal(cr, gl)
                found = -i # symmetric match of given condition i
                break
            end
        end
        if found != 0
            push!(indices, found)
        else
            push!(missing, cl => cr)
        end
    end
    return indices, missing
end

"""
    search_equational_proof(spec::GenerativeTheorySpec, lhs::AlgTerm, rhs::AlgTerm;
        conditions=Pair{AlgTerm,AlgTerm}[], max_depth=6, max_nodes=600, max_term_size=30)
        -> EquationalProofTrace

Bounded breadth-first equational proof search over multi-sorted `AlgTerm`s.
Never fabricates unbound variables, never applies conditional rules without matching
condition evidence, and returns `:search_limit` (never `false`) when resources are exhausted.
"""
function search_equational_proof(spec::GenerativeTheorySpec, lhs::AlgTerm, rhs::AlgTerm;
        conditions::AbstractVector{<:Pair{<:AlgTerm, <:AlgTerm}} = Pair{AlgTerm, AlgTerm}[],
        max_depth::Int = 6,
        max_nodes::Int = 600,
        max_term_size::Int = 30)
    conds = Pair{AlgTerm, AlgTerm}[cl => cr for (cl, cr) in conditions]
    term_carrier(lhs).decl == term_carrier(rhs).decl ||
        throw(ArgumentError("Goal lhs and rhs have different carriers"))

    tdigest = string(theory_digest(spec.theory))
    if alg_term_equal(lhs, rhs)
        return EquationalProofTrace(tdigest, lhs, rhs, conds, ProofStep[], :proved,
            Pair{AlgTerm, AlgTerm}[], (nodes_explored=1, max_term_size=alg_term_size(lhs), depth=0, max_depth=max_depth, max_nodes=max_nodes))
    end

    rules = generate_rewrite_rules(spec.laws; allow_unbound=false)
    target_key = _canon_term_key(rhs)

    # BFS queue: (current_term, path_of_steps, depth)
    queue = Tuple{AlgTerm, Vector{ProofStep}, Int}[(lhs, ProofStep[], 0)]
    visited = Set{String}([_canon_term_key(lhs)])
    nodes_explored = 0
    observed_max_size = max(alg_term_size(lhs), alg_term_size(rhs))
    seen_missing = Pair{AlgTerm, AlgTerm}[]

    while !isempty(queue) && nodes_explored < max_nodes
        cur, steps, depth = popfirst!(queue)
        nodes_explored += 1
        depth >= max_depth && continue

        for path in alg_term_paths(cur)
            sub = alg_term_at(cur, path)
            for rule in rules
                subst = match_term(rule.pattern, sub)
                subst === nothing && continue

                # Check conditions
                inst_conds = Pair{AlgTerm, AlgTerm}[
                    alg_term_substitute(cl, subst) => alg_term_substitute(cr, subst)
                    for (cl, cr) in rule.conditions
                ]
                c_indices, missing_c = _match_conditions(inst_conds, conds)
                if !isempty(missing_c)
                    append!(seen_missing, missing_c)
                    continue
                end

                new_sub = alg_term_substitute(rule.replacement, subst)
                next_term = alg_term_replace_at(cur, path, new_sub)
                sz = alg_term_size(next_term)
                sz > max_term_size && continue
                observed_max_size = max(observed_max_size, sz)

                step = ProofStep(rule.law, rule.direction, path, subst, cur, next_term, c_indices)
                next_steps = vcat(steps, ProofStep[step])
                nk = _canon_term_key(next_term)
                if nk == target_key
                    return EquationalProofTrace(tdigest, lhs, rhs, conds, next_steps, :proved,
                        Pair{AlgTerm, AlgTerm}[],
                        (nodes_explored=nodes_explored, max_term_size=observed_max_size,
                         depth=depth + 1, max_depth=max_depth, max_nodes=max_nodes))
                end
                if !(nk in visited)
                    push!(visited, nk)
                    push!(queue, (next_term, next_steps, depth + 1))
                end
            end
        end
    end

    status = !isempty(seen_missing) ? :missing_condition : (nodes_explored >= max_nodes ? :search_limit : :unknown)
    return EquationalProofTrace(tdigest, lhs, rhs, conds, ProofStep[], status,
        seen_missing,
        (nodes_explored=nodes_explored, max_term_size=observed_max_size,
         depth=max_depth, max_depth=max_depth, max_nodes=max_nodes))
end

"""
    guided_equational_proof(spec::GenerativeTheorySpec, start_term::AlgTerm, step_specs;
        conditions=Pair{AlgTerm,AlgTerm}[]) -> EquationalProofTrace

User-guided declarative equational derivation: the researcher specifies a sequence of
`(law_name::String, direction::Symbol, path::Vector{Int}, subst::Dict{String, AlgTerm})`
(or omits `subst` when all variables are determined by matching `path` against `law`).
No Julia `ProofNode` programming required!
"""
function guided_equational_proof(spec::GenerativeTheorySpec, start_term::AlgTerm, step_specs;
        conditions::Vector{Pair{AlgTerm, AlgTerm}} = Pair{AlgTerm, AlgTerm}[])
    law_by_name = Dict{String, EquationalLaw}(l.name => l for l in spec.laws)
    cur = start_term
    steps = ProofStep[]
    max_sz = alg_term_size(cur)

    for (idx, sp) in enumerate(step_specs)
        law_name = sp[1]::String
        dir = sp[2]::Symbol
        path = Vector{Int}(sp[3])
        haskey(law_by_name, law_name) || throw(ArgumentError("Guided step $(idx): unknown law '$(law_name)'"))
        law = law_by_name[law_name]
        (dir === :ltr || dir === :rtl) || throw(ArgumentError("Guided step $(idx): direction must be :ltr or :rtl"))
        pat = dir === :ltr ? law.lhs : law.rhs
        rep = dir === :ltr ? law.rhs : law.lhs

        sub = alg_term_at(cur, path)
        subst = if length(sp) >= 4 && sp[4] !== nothing
            Dict{String, AlgTerm}(sp[4])
        else
            m = match_term(pat, sub)
            m === nothing && throw(ArgumentError("Guided step $(idx): law '$(law_name)' ($(dir)) does not match subterm $(alg_term_string(sub)) at path $(path)"))
            m
        end
        # Verify all law variables are bound and match subterm
        for v in law.variables
            haskey(subst, v.name) || throw(ArgumentError("Guided step $(idx): missing instantiation for variable '$(v.name)'"))
            term_carrier(subst[v.name]).decl == v.carrier.decl ||
                throw(ArgumentError("Guided step $(idx): sort mismatch for variable '$(v.name)'"))
        end
        alg_term_equal(alg_term_substitute(pat, subst), sub) ||
            throw(ArgumentError("Guided step $(idx): instantiated pattern does not match subterm $(alg_term_string(sub))"))

        inst_conds = Pair{AlgTerm, AlgTerm}[
            alg_term_substitute(cl, subst) => alg_term_substitute(cr, subst)
            for (cl, cr) in law.conditions
        ]
        c_indices, missing_c = _match_conditions(inst_conds, conditions)
        isempty(missing_c) || throw(ArgumentError("Guided step $(idx): unsatisfied condition(s) for law '$(law_name)'"))

        new_sub = alg_term_substitute(rep, subst)
        next_term = alg_term_replace_at(cur, path, new_sub)
        max_sz = max(max_sz, alg_term_size(next_term))
        push!(steps, ProofStep(law, dir, path, subst, cur, next_term, c_indices))
        cur = next_term
    end

    return EquationalProofTrace(string(theory_digest(spec.theory)), start_term, cur, conditions, steps,
        :proved, Pair{AlgTerm, AlgTerm}[],
        (nodes_explored=length(steps) + 1, max_term_size=max_sz, depth=length(steps),
         max_depth=length(steps), max_nodes=length(steps) + 1))
end
