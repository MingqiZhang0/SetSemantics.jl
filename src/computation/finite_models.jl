# GEN4A-B: Finite Model Interpretation & Real `FormalFormula` Evaluation.
#
# Evaluates actual SetSemantics `FormalFormula`s (ForAllIn, ExistsIn, Implies,
# And, Or, Bottom, ElementEquality, Membership, Relation) directly against a
# finite `EffectiveRepresentation`, including automatically derived product
# carriers (`P = A × B`) and singleton carriers (`T`) for `BinaryOperation`,
# `HeterogeneousBinaryOperation`, `NullaryOperation`, and `UnaryOperation`.
#
# Mathematical boundary:
#   M ⊨ φ  (finite model verification)  ≠  T ⊢ φ  (abstract theoremhood)
#   and never upgrades to SetSemantics `KernelChecked`.

struct _AuxDomain
    elements::Vector{Any}
    eq_decider::Function
    is_complete::Bool
end

function _build_formula_eval_context(rep::EffectiveRepresentation)
    domains = Dict{String, _AuxDomain}()
    maps = Dict{String, Function}()
    rels = Dict{String, Function}()

    # 1. Register primary carriers (keyed by both symbol.semantic_id and decl.semantic_key)
    for (k, ec) in rep.carriers
        elems = ec.elements === nothing ? Any[] : ec.elements
        eqf = (a, b) -> decide_equality(ec, a, b)
        dom = _AuxDomain(elems, eqf, ec.is_complete_enumeration)
        domains[k] = dom
        domains[ec.carrier.symbol.semantic_id] = dom
    end

    # 2. Register auxiliary carriers & maps from operations in rep.operations
    for (_, eop) in rep.operations
        op = eop.op
        if op isa NullaryOperation
            t_key = op.singleton.carrier.symbol.semantic_id
            if !haskey(domains, t_key)
                dom_t = _AuxDomain(Any[:singleton_witness], (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL), true)
                domains[t_key] = dom_t
                domains[op.singleton.carrier.decl.semantic_key] = dom_t
            end
            fn = _ -> apply_effective_op(eop)
            maps[op.op_sym.semantic_id] = fn
            maps[op.op_map.semantic_key] = fn
        elseif op isa UnaryOperation
            fn = x -> apply_effective_op(eop, x)
            maps[op.op_sym.semantic_id] = fn
            maps[op.op_map.semantic_key] = fn
        elseif op isa BinaryOperation
            p_key = op.presentation.product_carrier.symbol.semantic_id
            c_ec = eop.input_carriers[1]
            if !haskey(domains, p_key)
                dom_p = if c_ec.is_complete_enumeration && c_ec.elements !== nothing
                    pairs = Any[(x, y) for x in c_ec.elements for y in c_ec.elements]
                    peq = (p1, p2) -> begin
                        d1 = decide_equality(c_ec, p1[1], p2[1])
                        d2 = decide_equality(c_ec, p1[2], p2[2])
                        (d1 == :EQUAL && d2 == :EQUAL) ? :EQUAL :
                            ((d1 == :NOT_EQUAL || d2 == :NOT_EQUAL) ? :NOT_EQUAL : :UNKNOWN)
                    end
                    _AuxDomain(pairs, peq, true)
                else
                    _AuxDomain(Any[], (_, _) -> :UNKNOWN, false)
                end
                domains[p_key] = dom_p
                domains[op.presentation.product_carrier.decl.semantic_key] = dom_p
            end
            maps[op.presentation.proj1_sym.semantic_id] = p -> p[1]
            maps[op.presentation.proj2_sym.semantic_id] = p -> p[2]
            maps[op.op_sym.semantic_id] = p -> apply_effective_op(eop, p[1], p[2])
            maps[op.presentation.proj1.semantic_key] = p -> p[1]
            maps[op.presentation.proj2.semantic_key] = p -> p[2]
            maps[op.op_map.semantic_key] = p -> apply_effective_op(eop, p[1], p[2])
        elseif op isa HeterogeneousBinaryOperation
            p_key = op.presentation.product_carrier.symbol.semantic_id
            a_ec = eop.input_carriers[1]
            b_ec = eop.input_carriers[2]
            if !haskey(domains, p_key)
                dom_p = if a_ec.is_complete_enumeration && b_ec.is_complete_enumeration &&
                        a_ec.elements !== nothing && b_ec.elements !== nothing
                    pairs = Any[(x, y) for x in a_ec.elements for y in b_ec.elements]
                    peq = (p1, p2) -> begin
                        d1 = decide_equality(a_ec, p1[1], p2[1])
                        d2 = decide_equality(b_ec, p1[2], p2[2])
                        (d1 == :EQUAL && d2 == :EQUAL) ? :EQUAL :
                            ((d1 == :NOT_EQUAL || d2 == :NOT_EQUAL) ? :NOT_EQUAL : :UNKNOWN)
                    end
                    _AuxDomain(pairs, peq, true)
                else
                    _AuxDomain(Any[], (_, _) -> :UNKNOWN, false)
                end
                domains[p_key] = dom_p
                domains[op.presentation.product_carrier.decl.semantic_key] = dom_p
            end
            maps[op.presentation.proj1_sym.semantic_id] = p -> p[1]
            maps[op.presentation.proj2_sym.semantic_id] = p -> p[2]
            maps[op.op_sym.semantic_id] = p -> apply_effective_op(eop, p[1], p[2])
            maps[op.presentation.proj1.semantic_key] = p -> p[1]
            maps[op.presentation.proj2.semantic_key] = p -> p[2]
            maps[op.op_map.semantic_key] = p -> apply_effective_op(eop, p[1], p[2])
        elseif op isa TernaryOperation
            p_key = op.presentation.product_carrier.symbol.semantic_id
            ecs = eop.input_carriers
            if !haskey(domains, p_key)
                dom_p = if all(ec -> ec.is_complete_enumeration && ec.elements !== nothing, ecs)
                    triples = Any[(x, y, z) for x in ecs[1].elements for y in ecs[2].elements for z in ecs[3].elements]
                    peq = (p1, p2) -> begin
                        ds = (decide_equality(ecs[1], p1[1], p2[1]),
                              decide_equality(ecs[2], p1[2], p2[2]),
                              decide_equality(ecs[3], p1[3], p2[3]))
                        all(d -> d == :EQUAL, ds) ? :EQUAL :
                            (any(d -> d == :NOT_EQUAL, ds) ? :NOT_EQUAL : :UNKNOWN)
                    end
                    _AuxDomain(triples, peq, true)
                else
                    _AuxDomain(Any[], (_, _) -> :UNKNOWN, false)
                end
                domains[p_key] = dom_p
                domains[op.presentation.product_carrier.decl.semantic_key] = dom_p
            end
            for (idx, pr_sym) in enumerate(op.presentation.proj_syms)
                maps[pr_sym.semantic_id] = p -> p[idx]
            end
            maps[op.op_sym.semantic_id] = p -> apply_effective_op(eop, p[1], p[2], p[3])
        end
    end

    # 3. Merge user-supplied maps & relations
    for (k, fn) in rep.maps
        maps[k] = fn
    end
    for (k, fn) in rep.relations
        rels[k] = fn
    end

    return (domains=domains, maps=maps, rels=rels)
end

function _term_semantic_key(t)
    if hasproperty(t, :semantic_id)
        return getproperty(t, :semantic_id)
    elseif hasproperty(t, :semantic_key)
        return getproperty(t, :semantic_key)
    end
    return nothing
end

function _eval_formal_term(t::FormalTerm, ctx, bound_stack::Vector{Any}, env::Dict{String, Any})
    if t isa BoundVariableTerm
        # SetSemantics uses 0-based de Bruijn indices (0 = innermost binder)
        idx = length(bound_stack) - t.index
        (1 <= idx <= length(bound_stack)) || return (:ERROR, nothing)
        return (:OK, bound_stack[idx])
    elseif t isa ParameterTerm
        haskey(env, t.semantic_id) || return (:INCONCLUSIVE, nothing)
        return (:OK, env[t.semantic_id])
    elseif t isa DeclaredConstantTerm
        haskey(env, t.semantic_id) && return (:OK, env[t.semantic_id])
        return (:INCONCLUSIVE, nothing)
    elseif t isa MapApplicationTerm
        st_arg, arg_val = _eval_formal_term(t.argument, ctx, bound_stack, env)
        st_arg == :OK || return (st_arg, nothing)
        m = t.map
        if m isa FormalMapSymbol
            haskey(ctx.maps, m.semantic_id) || return (:INCONCLUSIVE, nothing)
            return (:OK, ctx.maps[m.semantic_id](arg_val))
        elseif m isa IdentityMapTerm
            return (:OK, arg_val)
        elseif m isa CompositeMapTerm
            # (after ∘ before)(arg)
            st1, v1 = _eval_formal_term(MapApplicationTerm(m.before, t.argument, t.qualification, t.kind), ctx, bound_stack, env)
            st1 == :OK || return (st1, nothing)
            if m.after isa FormalMapSymbol && haskey(ctx.maps, m.after.semantic_id)
                return (:OK, ctx.maps[m.after.semantic_id](v1))
            elseif m.after isa IdentityMapTerm
                return (:OK, v1)
            end
            return (:INCONCLUSIVE, nothing)
        end
        return (:INCONCLUSIVE, nothing)
    elseif t isa PairTerm
        st1, v1 = _eval_formal_term(t.first, ctx, bound_stack, env)
        st1 == :OK || return (st1, nothing)
        st2, v2 = _eval_formal_term(t.second, ctx, bound_stack, env)
        st2 == :OK || return (st2, nothing)
        return (:OK, (v1, v2))
    end
    return (:INCONCLUSIVE, nothing)
end

"""
    evaluate_formula(rep::EffectiveRepresentation, formula::FormalFormula;
        env=Dict{String, Any}(), max_evals=1_000_000)
        -> NamedTuple{(:truth, :evals, :counterexample, :reason)}

Evaluate a real SetSemantics `FormalFormula` on a finite `EffectiveRepresentation`.
`truth` is one of `:TRUE`, `:FALSE`, `:INCONCLUSIVE`, or `:RESOURCE_LIMIT`.
"""
function evaluate_formula(
        rep::EffectiveRepresentation,
        formula::FormalFormula;
        env::Dict{String, Any} = Dict{String, Any}(),
        max_evals::Int = 1_000_000)
    ctx = _build_formula_eval_context(rep)
    evals = Ref(0)

    function eval_f(f::FormalFormula, bstack::Vector{Any})
        evals[] += 1
        if evals[] > max_evals
            return (:RESOURCE_LIMIT, nothing, "Evaluation budget ($(max_evals)) exceeded")
        end

        if f isa BottomFormula
            return (:FALSE, nothing, "BottomFormula is false")
        elseif f isa ElementEqualityFormula
            dom_key = _term_semantic_key(f.context)
            (dom_key !== nothing && haskey(ctx.domains, dom_key)) ||
                return (:INCONCLUSIVE, nothing, "No effective domain for equality context $(repr(dom_key))")
            st_l, vl = _eval_formal_term(f.left, ctx, bstack, env)
            st_l == :OK || return (:INCONCLUSIVE, nothing, "Could not evaluate LHS term")
            st_r, vr = _eval_formal_term(f.right, ctx, bstack, env)
            st_r == :OK || return (:INCONCLUSIVE, nothing, "Could not evaluate RHS term")
            dec = ctx.domains[dom_key].eq_decider(vl, vr)
            if dec == :EQUAL
                return (:TRUE, nothing, "")
            elseif dec == :NOT_EQUAL
                return (:FALSE, (vl, vr), "Elements $(repr(vl)) and $(repr(vr)) are not equal in $(dom_key)")
            else
                return (:INCONCLUSIVE, nothing, "Equality undecidable for $(repr(vl)) and $(repr(vr))")
            end
        elseif f isa MembershipFormula
            dom_key = _term_semantic_key(f.set)
            (dom_key !== nothing && haskey(ctx.domains, dom_key)) ||
                return (:INCONCLUSIVE, nothing, "No effective domain for set $(repr(dom_key))")
            st_e, ve = _eval_formal_term(f.element, ctx, bstack, env)
            st_e == :OK || return (:INCONCLUSIVE, nothing, "Could not evaluate membership element")
            dom = ctx.domains[dom_key]
            for e in dom.elements
                if dom.eq_decider(ve, e) == :EQUAL
                    return (:TRUE, nothing, "")
                end
            end
            return dom.is_complete ? (:FALSE, ve, "$(repr(ve)) ∉ $(dom_key)") : (:INCONCLUSIVE, nothing, "Incomplete domain $(dom_key)")
        elseif f isa RelationFormula
            rel_key = _term_semantic_key(f.relation)
            (rel_key !== nothing && haskey(ctx.rels, rel_key)) ||
                return (:INCONCLUSIVE, nothing, "No effective relation interpretation for $(repr(rel_key))")
            st_l, vl = _eval_formal_term(f.left, ctx, bstack, env)
            st_l == :OK || return (:INCONCLUSIVE, nothing, "Could not evaluate relation LHS")
            st_r, vr = _eval_formal_term(f.right, ctx, bstack, env)
            st_r == :OK || return (:INCONCLUSIVE, nothing, "Could not evaluate relation RHS")
            r = ctx.rels[rel_key](vl, vr)
            if r === true || r == :TRUE || r == :EQUAL
                return (:TRUE, nothing, "")
            elseif r === false || r == :FALSE || r == :NOT_EQUAL
                return (:FALSE, (vl, vr), "Relation $(rel_key) false on ($(repr(vl)), $(repr(vr)))")
            else
                return (:INCONCLUSIVE, nothing, "Relation $(rel_key) returned $(repr(r))")
            end
        elseif f isa AndFormula
            t1, cx1, r1 = eval_f(f.left, bstack)
            t1 == :FALSE && return (:FALSE, cx1, r1)
            t1 == :RESOURCE_LIMIT && return (:RESOURCE_LIMIT, nothing, r1)
            t2, cx2, r2 = eval_f(f.right, bstack)
            t2 == :FALSE && return (:FALSE, cx2, r2)
            t2 == :RESOURCE_LIMIT && return (:RESOURCE_LIMIT, nothing, r2)
            (t1 == :TRUE && t2 == :TRUE) && return (:TRUE, nothing, "")
            return (:INCONCLUSIVE, nothing, isempty(r1) ? r2 : r1)
        elseif f isa OrFormula
            t1, _, r1 = eval_f(f.left, bstack)
            t1 == :TRUE && return (:TRUE, nothing, "")
            t1 == :RESOURCE_LIMIT && return (:RESOURCE_LIMIT, nothing, r1)
            t2, cx2, r2 = eval_f(f.right, bstack)
            t2 == :TRUE && return (:TRUE, nothing, "")
            t2 == :RESOURCE_LIMIT && return (:RESOURCE_LIMIT, nothing, r2)
            (t1 == :FALSE && t2 == :FALSE) && return (:FALSE, cx2, r2)
            return (:INCONCLUSIVE, nothing, isempty(r1) ? r2 : r1)
        elseif f isa ImpliesFormula
            t1, _, r1 = eval_f(f.antecedent, bstack)
            t1 == :FALSE && return (:TRUE, nothing, "")
            t1 == :RESOURCE_LIMIT && return (:RESOURCE_LIMIT, nothing, r1)
            t2, cx2, r2 = eval_f(f.consequent, bstack)
            t2 == :TRUE && return (:TRUE, nothing, "")
            t2 == :RESOURCE_LIMIT && return (:RESOURCE_LIMIT, nothing, r2)
            (t1 == :TRUE && t2 == :FALSE) && return (:FALSE, cx2, r2)
            return (:INCONCLUSIVE, nothing, isempty(r1) ? r2 : r1)
        elseif f isa ForAllInFormula
            dom_key = _term_semantic_key(f.domain)
            (dom_key !== nothing && haskey(ctx.domains, dom_key)) ||
                return (:INCONCLUSIVE, nothing, "No effective domain for quantifier $(repr(dom_key))")
            dom = ctx.domains[dom_key]
            dom.is_complete ||
                return (:INCONCLUSIVE, nothing, "Domain $(dom_key) does not have a complete finite enumeration")
            saw_inconclusive = false
            inconclusive_reason = ""
            for elem in dom.elements
                push!(bstack, elem)
                t, cx, r = eval_f(f.body, bstack)
                pop!(bstack)
                if t == :FALSE
                    return (:FALSE, (elem, cx), r)
                elseif t == :RESOURCE_LIMIT
                    return (:RESOURCE_LIMIT, nothing, r)
                elseif t == :INCONCLUSIVE
                    saw_inconclusive = true
                    inconclusive_reason = r
                end
            end
            return saw_inconclusive ? (:INCONCLUSIVE, nothing, inconclusive_reason) : (:TRUE, nothing, "")
        elseif f isa ExistsInFormula
            dom_key = _term_semantic_key(f.domain)
            (dom_key !== nothing && haskey(ctx.domains, dom_key)) ||
                return (:INCONCLUSIVE, nothing, "No effective domain for quantifier $(repr(dom_key))")
            dom = ctx.domains[dom_key]
            saw_inconclusive = false
            inconclusive_reason = ""
            for elem in dom.elements
                push!(bstack, elem)
                t, _, r = eval_f(f.body, bstack)
                pop!(bstack)
                if t == :TRUE
                    return (:TRUE, nothing, "")
                elseif t == :RESOURCE_LIMIT
                    return (:RESOURCE_LIMIT, nothing, r)
                elseif t == :INCONCLUSIVE
                    saw_inconclusive = true
                    inconclusive_reason = r
                end
            end
            dom.is_complete ||
                return (:INCONCLUSIVE, nothing, "Domain $(dom_key) is not completely enumerated")
            return saw_inconclusive ? (:INCONCLUSIVE, nothing, inconclusive_reason) :
                (:FALSE, nothing, "No witness found in $(dom_key)")
        else
            return (:INCONCLUSIVE, nothing, "Unsupported FormalFormula subtype: $(typeof(f))")
        end
    end

    truth, cx, reason = eval_f(formula, Any[])
    return (truth=truth, evals=evals[], counterexample=cx, reason=reason)
end

function _verify_equational_law_on_model(rep::EffectiveRepresentation, law::EquationalLaw; max_evals::Int = 1_000_000)
    vars = law.variables
    dom_vecs = Vector{Any}[]
    for v in vars
        has_effective_carrier(rep, v.carrier) ||
            return (truth=:INCONCLUSIVE, evals=0, counterexample=nothing,
                reason="No effective carrier for $(v.carrier.decl.semantic_key)")
        ec = get_effective_carrier(rep, v.carrier)
        (ec.is_complete_enumeration && ec.elements !== nothing) ||
            return (truth=:INCONCLUSIVE, evals=0, counterexample=nothing,
                reason="Carrier $(v.carrier.decl.semantic_key) lacks complete finite enumeration")
        push!(dom_vecs, ec.elements)
    end
    out_car = term_carrier(law.lhs)
    has_effective_carrier(rep, out_car) ||
        return (truth=:INCONCLUSIVE, evals=0, counterexample=nothing,
            reason="No effective carrier for output sort $(out_car.decl.semantic_key)")
    out_ec = get_effective_carrier(rep, out_car)
    out_ec.eq_decider !== nothing ||
        return (truth=:INCONCLUSIVE, evals=0, counterexample=nothing,
            reason="Output carrier $(out_car.decl.semantic_key) lacks decidable equality")

    evals = 0
    for assignment in _cartesian_tuples(dom_vecs)
        evals += 1
        if evals > max_evals
            return (truth=:RESOURCE_LIMIT, evals=evals, counterexample=nothing,
                reason="Assignment budget ($(max_evals)) exceeded")
        end
        env = Dict{String, Any}(vars[i].name => assignment[i] for i in eachindex(vars))

        # Check conditions if any
        conds_hold = true
        for (cl, cr) in law.conditions
            rl = evaluate_term(rep.spec, rep, cl; env=env)
            rr = evaluate_term(rep.spec, rep, cr; env=env)
            (is_success(rl) && is_success(rr)) ||
                return (truth=:INCONCLUSIVE, evals=evals, counterexample=nothing,
                    reason="Condition evaluation failed")
            c_ec = get_effective_carrier(rep, term_carrier(cl))
            dec = decide_equality(c_ec, rl.value, rr.value)
            if dec == :NOT_EQUAL
                conds_hold = false
                break
            elseif dec == :UNKNOWN
                return (truth=:INCONCLUSIVE, evals=evals, counterexample=nothing,
                    reason="Condition equality undecidable")
            end
        end
        conds_hold || continue

        rl = evaluate_term(rep.spec, rep, law.lhs; env=env)
        rr = evaluate_term(rep.spec, rep, law.rhs; env=env)
        (is_success(rl) && is_success(rr)) ||
            return (truth=:INCONCLUSIVE, evals=evals, counterexample=nothing,
                reason="Term evaluation failed: $(rl.explanation); $(rr.explanation)")
        dec = decide_equality(out_ec, rl.value, rr.value)
        if dec == :NOT_EQUAL
            return (truth=:FALSE, evals=evals, counterexample=(env=env, lhs=rl.value, rhs=rr.value),
                reason="Law '$(law.name)' failed at $(env): $(repr(rl.value)) != $(repr(rr.value))")
        elseif dec == :UNKNOWN
            return (truth=:INCONCLUSIVE, evals=evals, counterexample=nothing,
                reason="Equality undecidable at $(env)")
        end
    end
    return (truth=:TRUE, evals=evals, counterexample=nothing, reason="")
end

"""
    verify_finite_model(rep::EffectiveRepresentation; max_evals=1_000_000) -> ComputationResult

Verify all `EquationalLaw`s in `rep.spec.laws` on the finite `EffectiveRepresentation`.
"""
function verify_finite_model(rep::EffectiveRepresentation; max_evals::Int = 1_000_000)
    law_results = Pair{String, Symbol}[]
    total_evals = 0
    trace = Any[]
    for law in rep.spec.laws
        res = _verify_equational_law_on_model(rep, law; max_evals=max_evals)
        total_evals += res.evals
        push!(law_results, law.name => res.truth)
        push!(trace, (law=law.name, truth=res.truth, evals=res.evals))
        if res.truth == :FALSE
            ev = ComputationalEvidence(:finite_model_verified, rep.spec.theory;
                dependencies=[law.name], trace=trace,
                limitations=["Finite model counterexample; refutes model satisfaction M ⊨ T."])
            return ComputationResult(:COUNTEREXAMPLE_FOUND,
                (failing_law=law.name, counterexample=res.counterexample, law_results=law_results),
                :verify_finite_model, "FiniteFormulaModelChecker",
                "Law '$(law.name)' failed on finite representation: $(res.reason)",
                ev; metrics=Dict{Symbol, Any}(:formula_evals => total_evals))
        elseif res.truth == :RESOURCE_LIMIT
            ev = ComputationalEvidence(:executed, rep.spec.theory;
                dependencies=[law.name], trace=trace,
                limitations=["Evaluation budget exhausted; not a mathematical refutation."])
            return ComputationResult(:RESOURCE_LIMIT,
                (stopped_law=law.name, law_results=law_results),
                :verify_finite_model, "FiniteFormulaModelChecker",
                "Budget exhausted while checking law '$(law.name)'",
                ev; metrics=Dict{Symbol, Any}(:formula_evals => total_evals))
        elseif res.truth == :INCONCLUSIVE
            ev = ComputationalEvidence(:executed, rep.spec.theory;
                dependencies=[law.name], trace=trace,
                limitations=["Inconclusive evaluation: $(res.reason)"])
            return ComputationResult(:INCONCLUSIVE,
                (inconclusive_law=law.name, law_results=law_results),
                :verify_finite_model, "FiniteFormulaModelChecker",
                "Could not decide law '$(law.name)': $(res.reason)",
                ev; metrics=Dict{Symbol, Any}(:formula_evals => total_evals))
        end
    end

    ev = ComputationalEvidence(:finite_model_verified, rep.spec.theory;
        dependencies=[l.name for l in rep.spec.laws], trace=trace,
        limitations=[
            "Finite model satisfaction M ⊨ T does NOT imply abstract theoremhood T ⊢ φ.",
            "Not a SetSemantics KernelChecked proof."
        ])
    return ComputationResult(:SUCCESS,
        (verified_laws=length(rep.spec.laws), law_results=law_results),
        :verify_finite_model, "FiniteFormulaModelChecker",
        "All $(length(rep.spec.laws)) equational laws verified on finite model.",
        ev; metrics=Dict{Symbol, Any}(:formula_evals => total_evals))
end
