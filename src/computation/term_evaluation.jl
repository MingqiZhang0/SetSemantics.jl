# GEN4A-D: Strategy A (Generic Multi-Sorted Term Evaluation) &
# Strategy B (Property-Guided Power Computation: Fast Binary vs Linear Repeated).

# ---------------------------------------------------------------------------
# Strategy A: Generic Algebraic Term Evaluation
# ---------------------------------------------------------------------------

function _eval_alg_term(t::AlgTerm, rep::EffectiveRepresentation, env::Dict{String, Any},
        step_budget::Int, steps::Base.RefValue{Int}, trace::Vector{Any})
    steps[] += 1
    if steps[] > step_budget
        return (:RESOURCE_LIMIT, nothing, "Term evaluation budget ($(step_budget)) exceeded")
    end
    if t isa AlgVar
        haskey(env, t.name) || return (:INVALID_INPUT, nothing, "Unbound variable '$(t.name)'")
        val = env[t.name]
        has_effective_carrier(rep, t.carrier) ||
            return (:MISSING_REPRESENTATION, nothing, "No effective carrier for $(t.carrier.decl.semantic_key)")
        ec = get_effective_carrier(rep, t.carrier)
        ec.is_valid_element(val) ||
            return (:INVALID_INPUT, nothing, "Value $(repr(val)) for variable '$(t.name)' is not a valid element of $(t.carrier.decl.semantic_key)")
        return (:OK, val, "")
    elseif t isa AlgApp
        has_effective_operation(rep, t.op) ||
            return (:MISSING_REPRESENTATION, nothing, "No effective operation for $(operation_key(t.op))")
        eop = get_effective_operation(rep, t.op)
        arg_vals = Any[]
        for a in t.args
            st, v, msg = _eval_alg_term(a, rep, env, step_budget, steps, trace)
            st == :OK || return (st, nothing, msg)
            push!(arg_vals, v)
        end
        out = apply_effective_op(eop, arg_vals...)
        eop.output_carrier.is_valid_element(out) ||
            return (:INVALID_INPUT, nothing, "Operation $(operation_key(t.op)) returned invalid output $(repr(out))")
        push!(trace, (op=operation_key(t.op), args=Tuple(arg_vals), result=out))
        return (:OK, out, "")
    end
    return (:UNSUPPORTED, nothing, "Unsupported AlgTerm subtype: $(typeof(t))")
end

function _check_term_eval(task::ComputationTask, rep::Union{Nothing, EffectiveRepresentation})
    rep === nothing && return (false, "Missing EffectiveRepresentation", PropertyEvidence[])
    haskey(task.payload, :term) || return (false, "Missing :term in task payload", PropertyEvidence[])
    t = task.payload[:term]
    t isa AlgTerm || return (false, ":term must be an AlgTerm", PropertyEvidence[])
    ops = _collect_term_ops!(UniversalOperation[], Set{String}(), t)
    for op in ops
        has_effective_operation(rep, op) ||
            return (false, "Missing effective operation representation for $(operation_key(op))", PropertyEvidence[])
    end
    return (true, "All operations in term have effective representations", PropertyEvidence[])
end

function _exec_term_eval(task::ComputationTask, rep::EffectiveRepresentation, _evs::Vector{PropertyEvidence})
    t = task.payload[:term]::AlgTerm
    env = get(task.payload, :env, Dict{String, Any}())
    steps = Ref(0)
    trace = Any[]
    ops_before = total_op_count(rep)
    st, val, msg = _eval_alg_term(t, rep, env, task.budget, steps, trace)
    ops_used = total_op_count(rep) - ops_before
    if st != :OK
        ev = ComputationalEvidence(:executed, task.spec.theory; trace=trace, limitations=[msg])
        return ComputationResult(st, nothing, :evaluate_term, "GenericTermEvaluation", msg, ev;
            metrics=Dict{Symbol, Any}(:term_nodes => alg_term_size(t), :op_count => ops_used))
    end
    all_verified = all(op -> get_effective_operation(rep, op).verified_total,
        _collect_term_ops!(UniversalOperation[], Set{String}(), t))
    tier = all_verified ? :exact_computational : :executed
    ev = ComputationalEvidence(tier, task.spec.theory;
        dependencies=[operation_key(op) for op in _collect_term_ops!(UniversalOperation[], Set{String}(), t)],
        trace=trace,
        limitations=all_verified ? String[] : ["One or more operations are unverified callbacks."])
    return ComputationResult(:SUCCESS, val, :evaluate_term, "GenericTermEvaluation",
        "Evaluated $(alg_term_string(t)) using $(ops_used) effective operation calls.",
        ev; metrics=Dict{Symbol, Any}(:term_nodes => alg_term_size(t), :op_count => ops_used))
end

const STRATEGY_GENERIC_TERM_EVAL = ComputationStrategy(
    "GenericTermEvaluation", :evaluate_term, 100, _check_term_eval, _exec_term_eval)

"""
    evaluate_term(spec::GenerativeTheorySpec, rep::EffectiveRepresentation, term::AlgTerm;
        env=Dict{String,Any}(), budget=100_000, registry=default_strategy_registry()) -> ComputationResult

Convenience entry point for generic multi-sorted `AlgTerm` evaluation.
"""
function evaluate_term(spec::GenerativeTheorySpec, rep::EffectiveRepresentation, term::AlgTerm;
        env::Dict{String, Any} = Dict{String, Any}(),
        budget::Int = 100_000,
        registry::StrategyRegistry = default_strategy_registry())
    task = ComputationTask(:evaluate_term, spec, Dict{Symbol, Any}(:term => term, :env => env); budget=budget)
    return select_and_execute(task, rep; registry=registry)
end

# ---------------------------------------------------------------------------
# Strategy B1: Associative Binary Power (Fast Exponentiation by Squaring)
# ---------------------------------------------------------------------------

function _check_fast_power(task::ComputationTask, rep::Union{Nothing, EffectiveRepresentation})
    rep === nothing && return (false, "Missing EffectiveRepresentation", PropertyEvidence[])
    op = get(task.payload, :op, nothing)
    n = get(task.payload, :exponent, nothing)
    (op isa UniversalOperation && n isa Integer) ||
        return (false, "Payload requires :op::UniversalOperation and :exponent::Integer", PropertyEvidence[])
    has_effective_operation(rep, op) ||
        return (false, "Missing effective representation for operation $(operation_key(op))", PropertyEvidence[])

    evs = PropertyEvidence[]
    assoc_ev = resolve_property_evidence(task.spec, :associative, op; rep=rep)
    assoc_ev === nothing &&
        return (false, "Missing verified associativity evidence for $(operation_key(op))", PropertyEvidence[])
    push!(evs, assoc_ev)

    if n == 0
        id_ev = resolve_property_evidence(task.spec, :has_identity, op; rep=rep)
        id_ev === nothing &&
            return (false, "Exponent n=0 requires verified identity element for $(operation_key(op))", PropertyEvidence[])
        has_effective_operation(rep, id_ev.witness) ||
            return (false, "Missing effective representation for identity $(operation_key(id_ev.witness))", PropertyEvidence[])
        push!(evs, id_ev)
    elseif n < 0
        id_ev = resolve_property_evidence(task.spec, :has_identity, op; rep=rep)
        id_ev === nothing &&
            return (false, "Negative exponent requires verified identity element for $(operation_key(op))", PropertyEvidence[])
        inv_ev = resolve_property_evidence(task.spec, :has_inverse, op; rep=rep)
        inv_ev === nothing &&
            return (false, "Negative exponent requires verified inverse evidence for $(operation_key(op))", PropertyEvidence[])
        has_effective_operation(rep, inv_ev.witness) ||
            return (false, "Missing effective inverse implementation for $(operation_key(inv_ev.witness))", PropertyEvidence[])
        push!(evs, id_ev, inv_ev)
    end
    return (true, "Associativity and required effective operations satisfied", evs)
end

function _exec_fast_power(task::ComputationTask, rep::EffectiveRepresentation, evs::Vector{PropertyEvidence})
    op = task.payload[:op]
    base = task.payload[:base]
    n = Int(task.payload[:exponent])
    eop = get_effective_operation(rep, op)
    eop.input_carriers[1].is_valid_element(base) ||
        return ComputationResult(:INVALID_INPUT, nothing, :compute_power, "AssociativeBinaryPower",
            "Base $(repr(base)) is not a valid element of $(eop.input_carriers[1].carrier.decl.semantic_key)",
            ComputationalEvidence(:executed, task.spec.theory))

    ops_before = eop.op_count[]
    trace = Any[]
    deps = String[ev.law.name for ev in evs if ev.law !== nothing]

    if n == 0
        id_ev = first(ev for ev in evs if ev.property == :has_identity)
        id_eop = get_effective_operation(rep, id_ev.witness)
        res = apply_effective_op(id_eop)
        push!(trace, (step=:identity, result=res))
        ce = ComputationalEvidence(:exact_computational, task.spec.theory; dependencies=deps, trace=trace)
        return ComputationResult(:SUCCESS, res, :compute_power, "AssociativeBinaryPower",
            "Computed x^0 via verified identity element $(operation_key(id_ev.witness)).",
            ce; metrics=Dict{Symbol, Any}(:op_count => 0, :exponent => 0))
    end

    cur_base = base
    exp_rem = abs(n)
    if n < 0
        inv_ev = first(ev for ev in evs if ev.property == :has_inverse)
        inv_eop = get_effective_operation(rep, inv_ev.witness)
        cur_base = apply_effective_op(inv_eop, base)
        push!(trace, (step=:invert_base, input=base, result=cur_base))
    end

    acc = nothing
    steps = 0
    while exp_rem > 0
        steps += 1
        if steps > task.budget
            ce = ComputationalEvidence(:executed, task.spec.theory; dependencies=deps, trace=trace)
            return ComputationResult(:RESOURCE_LIMIT, nothing, :compute_power, "AssociativeBinaryPower",
                "Power computation exceeded budget ($(task.budget))", ce)
        end
        if isodd(exp_rem)
            acc = acc === nothing ? cur_base : apply_effective_op(eop, acc, cur_base)
            push!(trace, (step=:multiply_acc, exp_rem=exp_rem, acc=acc))
        end
        exp_rem >>= 1
        if exp_rem > 0
            cur_base = apply_effective_op(eop, cur_base, cur_base)
            push!(trace, (step=:square_base, exp_rem=exp_rem, base=cur_base))
        end
    end

    ops_used = eop.op_count[] - ops_before
    ce = ComputationalEvidence(:exact_computational, task.spec.theory; dependencies=deps, trace=trace)
    return ComputationResult(:SUCCESS, acc, :compute_power, "AssociativeBinaryPower",
        "Computed power n=$(n) via associative binary exponentiation in $(ops_used) binary operations.",
        ce; metrics=Dict{Symbol, Any}(:op_count => ops_used, :exponent => n))
end

const STRATEGY_ASSOCIATIVE_BINARY_POWER = ComputationStrategy(
    "AssociativeBinaryPower", :compute_power, 200, _check_fast_power, _exec_fast_power)

# ---------------------------------------------------------------------------
# Strategy B2: Linear Repeated Left-Associated Power (Fallback without Assoc)
# ---------------------------------------------------------------------------

function _check_linear_power(task::ComputationTask, rep::Union{Nothing, EffectiveRepresentation})
    rep === nothing && return (false, "Missing EffectiveRepresentation", PropertyEvidence[])
    op = get(task.payload, :op, nothing)
    n = get(task.payload, :exponent, nothing)
    (op isa UniversalOperation && n isa Integer) ||
        return (false, "Payload requires :op::UniversalOperation and :exponent::Integer", PropertyEvidence[])
    has_effective_operation(rep, op) ||
        return (false, "Missing effective representation for operation $(operation_key(op))", PropertyEvidence[])
    n < 0 && return (false, "LinearRepeatedPower does not support negative exponents without associativity+inverse", PropertyEvidence[])
    evs = PropertyEvidence[]
    if n == 0
        id_ev = resolve_property_evidence(task.spec, :has_identity, op; rep=rep)
        id_ev === nothing &&
            return (false, "Exponent n=0 requires verified identity element for $(operation_key(op))", PropertyEvidence[])
        has_effective_operation(rep, id_ev.witness) ||
            return (false, "Missing effective representation for identity $(operation_key(id_ev.witness))", PropertyEvidence[])
        push!(evs, id_ev)
    end
    return (true, "Valid left-associated repeated evaluation for n >= 0", evs)
end

function _exec_linear_power(task::ComputationTask, rep::EffectiveRepresentation, evs::Vector{PropertyEvidence})
    op = task.payload[:op]
    base = task.payload[:base]
    n = Int(task.payload[:exponent])
    eop = get_effective_operation(rep, op)
    eop.input_carriers[1].is_valid_element(base) ||
        return ComputationResult(:INVALID_INPUT, nothing, :compute_power, "LinearRepeatedPower",
            "Base $(repr(base)) is not a valid element of $(eop.input_carriers[1].carrier.decl.semantic_key)",
            ComputationalEvidence(:executed, task.spec.theory))

    ops_before = eop.op_count[]
    trace = Any[]
    if n == 0
        id_ev = first(ev for ev in evs if ev.property == :has_identity)
        res = apply_effective_op(get_effective_operation(rep, id_ev.witness))
        ce = ComputationalEvidence(:exact_computational, task.spec.theory; trace=trace)
        return ComputationResult(:SUCCESS, res, :compute_power, "LinearRepeatedPower",
            "Computed x^0 via verified identity element.", ce;
            metrics=Dict{Symbol, Any}(:op_count => 0, :exponent => 0))
    end
    if n > task.budget
        ce = ComputationalEvidence(:executed, task.spec.theory)
        return ComputationResult(:RESOURCE_LIMIT, nothing, :compute_power, "LinearRepeatedPower",
            "Linear power exponent $(n) exceeds budget ($(task.budget))", ce)
    end
    acc = base
    for i in 2:n
        acc = apply_effective_op(eop, acc, base)
        push!(trace, (step=i, acc=acc))
    end
    ops_used = eop.op_count[] - ops_before
    ce = ComputationalEvidence(:exact_computational, task.spec.theory;
        trace=trace,
        limitations=["Left-associated repeated evaluation; does not assume associativity."])
    return ComputationResult(:SUCCESS, acc, :compute_power, "LinearRepeatedPower",
        "Computed left-associated power n=$(n) in $(ops_used) binary operations.",
        ce; metrics=Dict{Symbol, Any}(:op_count => ops_used, :exponent => n))
end

const STRATEGY_LINEAR_REPEATED_POWER = ComputationStrategy(
    "LinearRepeatedPower", :compute_power, 100, _check_linear_power, _exec_linear_power)

"""
    compute_power(spec::GenerativeTheorySpec, rep::EffectiveRepresentation, op::UniversalOperation,
        base, exponent::Integer; budget=100_000, registry=default_strategy_registry()) -> ComputationResult

Property-guided power computation. Selects `AssociativeBinaryPower` when verified
associativity is present; falls back to `LinearRepeatedPower` otherwise.
"""
function compute_power(spec::GenerativeTheorySpec, rep::EffectiveRepresentation,
        op::UniversalOperation, base, exponent::Integer;
        budget::Int = 100_000,
        registry::StrategyRegistry = default_strategy_registry())
    task = ComputationTask(:compute_power, spec,
        Dict{Symbol, Any}(:op => op, :base => base, :exponent => exponent); budget=budget)
    return select_and_execute(task, rep; registry=registry)
end
