"""The epistemic state carried by a mathematical `Judgment`."""
@enum JudgmentStatus::UInt8 begin
    Established
    Refuted
    Assumed
    Unknown
    NotApplicable
end

"""
    Judgment(status::JudgmentStatus; provenance=nothing)

A mathematical judgment with a small status and optional human-readable provenance.
There is deliberately no conversion from `Judgment` to `Bool`.
"""
struct Judgment
    status::JudgmentStatus
    provenance::Union{Nothing,String}
end

function Judgment(status::JudgmentStatus; provenance::Union{Nothing,AbstractString}=nothing)
    return Judgment(status, provenance === nothing ? nothing : String(provenance))
end

provenance(j::Judgment) = j.provenance
is_established(j::Judgment) = j.status === Established
is_refuted(j::Judgment) = j.status === Refuted
is_assumed(j::Judgment) = j.status === Assumed
is_unknown(j::Judgment) = j.status === Unknown
is_not_applicable(j::Judgment) = j.status === NotApplicable

@inline _acceptable_evidence(j::Judgment) = is_established(j) || is_assumed(j)

@inline _lift_judgment(j::Judgment; provenance=nothing) = j
@inline _lift_judgment(value::Bool; provenance="exact Boolean rule") =
    Judgment(value ? Established : Refuted; provenance)

function _lift_judgment(value; provenance="")
    throw(ArgumentError("a mathematical rule must return Bool or Judgment; got $(typeof(value))"))
end

function _under_assumptions(j::Judgment, premises::Judgment...)
    if (is_established(j) || is_refuted(j)) && any(is_assumed, premises)
        return Judgment(Assumed; provenance="result depends on an explicit assumption")
    end
    return j
end

function _conjoin_requirements(a::Judgment, b::Judgment)
    if is_refuted(a) || is_refuted(b)
        return Judgment(Refuted; provenance="at least one required condition is refuted")
    elseif is_not_applicable(a) || is_not_applicable(b)
        return Judgment(NotApplicable; provenance="a required condition is not applicable")
    elseif is_unknown(a) || is_unknown(b)
        return Judgment(Unknown; provenance="a required condition is unknown")
    elseif is_assumed(a) || is_assumed(b)
        return Judgment(Assumed; provenance="a required condition is assumed")
    end
    return Judgment(Established; provenance="all required conditions are established")
end
