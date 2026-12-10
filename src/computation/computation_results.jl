# GEN4A: Computation Results, Status Contracts & Evidence Layering.
#
# Layer 4 (Computational Evidence) is strictly separated from SetSemantics's
# trusted `VerificationClass` (`KernelChecked`). Computational results carry
# explicit status, evidence tier, dependencies, trace, metrics, and limitations.

const VALID_COMPUTATION_STATUSES = (
    :SUCCESS,
    :UNSUPPORTED,
    :MISSING_EVIDENCE,
    :MISSING_REPRESENTATION,
    :INCONCLUSIVE,
    :RESOURCE_LIMIT,
    :INVALID_INPUT,
    :COUNTEREXAMPLE_FOUND,
)

const VALID_EVIDENCE_TIERS = (
    :executed,
    :exact_computational,
    :independently_checked,
    :finite_model_verified,
    :conditional_mathematical,
    :proof_producing,
    :kernel_checked,
)

"""
    ComputationalEvidence

Structured evidence record for a mathematical computation.
Never conflates execution, exact computation, finite model verification,
or proof-producing traces with SetSemantics `KernelChecked` theorems.
"""
struct ComputationalEvidence
    tier::Symbol
    theory::Union{Nothing, TheorySnapshot}
    dependencies::Vector{String}
    trace::Vector{Any}
    theorem::Union{Nothing, Theorem}
    limitations::Vector{String}

    function ComputationalEvidence(
            tier::Symbol,
            theory::Union{Nothing, TheorySnapshot} = nothing;
            dependencies::Vector{String} = String[],
            trace::Vector{Any} = Any[],
            theorem::Union{Nothing, Theorem} = nothing,
            limitations::Vector{String} = String[])
        tier in VALID_EVIDENCE_TIERS ||
            throw(ArgumentError("Invalid evidence tier: $(tier)"))
        if tier == :kernel_checked && theorem === nothing
            throw(ArgumentError("Evidence tier :kernel_checked requires an actual SetSemantics Theorem"))
        end
        return new(tier, theory, dependencies, trace, theorem, limitations)
    end
end

"""
    ComputationResult

Unified, explainable result of any GEN4A computation task.
"""
struct ComputationResult
    status::Symbol
    value::Any
    task_kind::Symbol
    strategy_name::String
    explanation::String
    evidence::ComputationalEvidence
    metrics::Dict{Symbol, Any}
    rejected_strategies::Vector{Pair{String, String}}

    function ComputationResult(
            status::Symbol,
            value::Any,
            task_kind::Symbol,
            strategy_name::String,
            explanation::String,
            evidence::ComputationalEvidence;
            metrics::Dict{Symbol, Any} = Dict{Symbol, Any}(),
            rejected_strategies::Vector{Pair{String, String}} = Pair{String, String}[])
        status in VALID_COMPUTATION_STATUSES ||
            throw(ArgumentError("Invalid computation status: $(status)"))
        return new(status, value, task_kind, strategy_name, explanation,
            evidence, metrics, rejected_strategies)
    end
end

is_success(r::ComputationResult) = r.status == :SUCCESS
is_kernel_checked(r::ComputationResult) = r.evidence.tier == :kernel_checked && r.evidence.theorem !== nothing
