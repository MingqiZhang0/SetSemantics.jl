# GEN4A-D: Computation Tasks, Strategy Contracts & Property-Guided Selection.
#
# Layer 3 (Computational Strategy):
# Strategies declare explicit mathematical and representation prerequisites.
# Strategy selection inspects mathematical properties and effective
# representations — NEVER structure names like `Group` or `Ring`.

"""
    ComputationTask

Unified, structure-agnostic description of a mathematical computation task.
"""
struct ComputationTask
    kind::Symbol
    spec::GenerativeTheorySpec
    payload::Dict{Symbol, Any}
    budget::Int

    function ComputationTask(kind::Symbol, spec::GenerativeTheorySpec,
            payload::Dict{Symbol, Any}; budget::Int = 100_000)
        budget > 0 || throw(ArgumentError("Computation budget must be positive"))
        return new(kind, spec, payload, budget)
    end
end

"""
    ComputationStrategy

A reusable computational strategy with explicit applicability checking.
"""
struct ComputationStrategy
    name::String
    task_kind::Symbol
    priority::Int
    check_applicability::Function   # (task, rep) -> (ok::Bool, reason::String, ev::Vector{PropertyEvidence})
    execute::Function               # (task, rep, ev) -> ComputationResult
end

"""
    StrategyRegistry

Extensible registry of `ComputationStrategy` objects.
Users can register new domain-specific strategies without modifying Algebra.jl
core code; registering a strategy NEVER adds a trusted proof kernel rule.
"""
struct StrategyRegistry
    strategies::Vector{ComputationStrategy}
end

StrategyRegistry() = StrategyRegistry(ComputationStrategy[])

function register_strategy!(reg::StrategyRegistry, strat::ComputationStrategy)
    push!(reg.strategies, strat)
    sort!(reg.strategies; by = s -> -s.priority)
    return reg
end

"""
    select_and_execute(task::ComputationTask, rep::Union{Nothing, EffectiveRepresentation};
        registry::StrategyRegistry = default_strategy_registry()) -> ComputationResult

Inspect all strategies registered for `task.kind`, check their mathematical
and representation prerequisites, record why rejected strategies did not apply,
execute the highest-priority applicable strategy, and return an explainable
`ComputationResult`.
"""
function select_and_execute(
        task::ComputationTask,
        rep::Union{Nothing, EffectiveRepresentation};
        registry::StrategyRegistry = default_strategy_registry())
    if rep !== nothing && _theory_identity(task.spec.theory) != _theory_identity(rep.spec.theory)
        ev = ComputationalEvidence(:executed, task.spec.theory;
            limitations=["Representation belongs to a different TheorySnapshot than the ComputationTask."])
        return ComputationResult(:INVALID_INPUT, nothing, task.kind, "StrategySelector",
            "Cross-theory mismatch: EffectiveRepresentation theory does not match ComputationTask theory.",
            ev)
    end

    candidates = [s for s in registry.strategies if s.task_kind == task.kind]
    if isempty(candidates)
        ev = ComputationalEvidence(:executed, task.spec.theory)
        return ComputationResult(:UNSUPPORTED, nothing, task.kind, "StrategySelector",
            "No computational strategy registered for task kind :$(task.kind).",
            ev)
    end

    rejected = Pair{String, String}[]
    for strat in candidates
        ok, reason, prop_evs = strat.check_applicability(task, rep)
        if ok
            res = strat.execute(task, rep, prop_evs)
            return ComputationResult(
                res.status, res.value, res.task_kind, res.strategy_name,
                res.explanation, res.evidence;
                metrics=res.metrics,
                rejected_strategies=vcat(rejected, res.rejected_strategies))
        else
            push!(rejected, strat.name => reason)
        end
    end

    # Determine most informative failure status
    all_reasons = join([r for (_, r) in rejected], "; ")
    status = occursin("representation", lowercase(all_reasons)) ? :MISSING_REPRESENTATION : :MISSING_EVIDENCE
    ev = ComputationalEvidence(:executed, task.spec.theory;
        limitations=["No registered strategy satisfied its mathematical/representation prerequisites."])
    return ComputationResult(status, nothing, task.kind, "StrategySelector",
        "All strategies for :$(task.kind) were rejected: $(all_reasons)",
        ev; rejected_strategies=rejected)
end
