"""The proposition's polarity, independent of the evidence supporting it."""
@enum JudgmentOutcome::UInt8 begin
    Affirmed
    Denied
    Unknown
    NotApplicable
end

"""The basis on which an affirmed or denied proposition is accepted."""
@enum EvidenceBasis::UInt8 begin
    Established
    AssumptionDependent
end

"""
    Judgment(outcome::JudgmentOutcome; basis=Established, provenance=nothing)

A mathematical judgment has a proposition outcome and, for affirmed or denied
outcomes, an independent evidence basis. `Established` means accepted according
to the supplying construction, provider, or evidence contract; it does not mean
formally machine-verified theoremhood. There is deliberately no conversion to
`Bool`.
"""
struct Judgment
    outcome::JudgmentOutcome
    basis::Union{Nothing,EvidenceBasis}
    provenance::Union{Nothing,String}

    function Judgment(outcome::JudgmentOutcome, basis::Union{Nothing,EvidenceBasis},
            provenance::Union{Nothing,String})
        truth_bearing = outcome === Affirmed || outcome === Denied
        if truth_bearing != (basis !== nothing)
            throw(ArgumentError("only affirmed or denied judgments have an evidence basis"))
        end
        return new(outcome, basis, provenance)
    end
end

function Judgment(outcome::JudgmentOutcome; basis::EvidenceBasis=Established,
        provenance::Union{Nothing,AbstractString}=nothing)
    truth_bearing = outcome === Affirmed || outcome === Denied
    if !truth_bearing && basis !== Established
        throw(ArgumentError("Unknown and NotApplicable judgments do not have an evidence basis"))
    end
    return Judgment(outcome, truth_bearing ? basis : nothing,
        provenance === nothing ? nothing : String(provenance))
end

"""Explicitly accept a positive or negative proposition as an assumption."""
function assume(outcome::JudgmentOutcome; provenance::Union{Nothing,AbstractString}=nothing)
    if outcome !== Affirmed && outcome !== Denied
        throw(ArgumentError("only an affirmed or denied proposition can be assumed"))
    end
    return Judgment(outcome; basis=AssumptionDependent, provenance)
end

provenance(j::Judgment) = j.provenance
evidence_basis(j::Judgment) = j.basis
is_affirmed(j::Judgment) = j.outcome === Affirmed
is_denied(j::Judgment) = j.outcome === Denied
is_unknown(j::Judgment) = j.outcome === Unknown
is_not_applicable(j::Judgment) = j.outcome === NotApplicable
is_established(j::Judgment) = j.basis === Established
is_assumption_dependent(j::Judgment) = j.basis === AssumptionDependent

@inline _acceptable_evidence(j::Judgment) = is_affirmed(j) &&
    (is_established(j) || is_assumption_dependent(j))

@inline _lift_judgment(j::Judgment; provenance=nothing) = j
@inline _lift_judgment(value::Bool; provenance="exact Boolean rule") =
    Judgment(value ? Affirmed : Denied; basis=Established, provenance)

function _lift_judgment(value; provenance="")
    throw(ArgumentError("a mathematical rule must return Bool or Judgment; got $(typeof(value))"))
end

function _under_assumptions(j::Judgment, premises::Judgment...)
    if (is_affirmed(j) || is_denied(j)) && any(is_assumption_dependent, premises)
        detail = j.provenance === nothing ? "result" : j.provenance
        return Judgment(j.outcome; basis=AssumptionDependent,
            provenance="$detail depends on an explicit assumption")
    end
    return j
end

"""Conjoin required propositions while retaining polarity and evidence basis."""
function _conjoin_requirements(a::Judgment, b::Judgment)
    if is_denied(a) || is_denied(b)
        basis = ((is_denied(a) && is_established(a)) ||
            (is_denied(b) && is_established(b))) ? Established : AssumptionDependent
        return Judgment(Denied; basis, provenance="at least one required condition is denied")
    elseif is_not_applicable(a) || is_not_applicable(b)
        return Judgment(NotApplicable; provenance="a required condition is not applicable")
    elseif is_unknown(a) || is_unknown(b)
        return Judgment(Unknown; provenance="a required condition is unknown")
    elseif is_assumption_dependent(a) || is_assumption_dependent(b)
        return Judgment(Affirmed; basis=AssumptionDependent,
            provenance="all required conditions hold under accepted assumptions")
    end
    return Judgment(Affirmed; basis=Established,
        provenance="all required conditions are established")
end
