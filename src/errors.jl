struct IncompatibleEndpointsError <: Exception
    output_endpoint
    input_endpoint
    judgment::Judgment
end

struct EndpointCompatibilityUnknownError <: Exception
    output_endpoint
    input_endpoint
    judgment::Judgment
end

struct OutsideSourceError <: Exception
    point
    source_set
    judgment::Judgment
end

struct SourceMembershipUnknownError <: Exception
    point
    source_set
    judgment::Judgment
end

struct MapMembershipNotApplicableError <: Exception
    point
    endpoint
    role::Symbol
    judgment::Judgment
end

struct OutsideDomainError <: Exception
    point
    domain_set
    judgment::Judgment
end

struct DomainMembershipUnknownError <: Exception
    point
    domain_set
    judgment::Judgment
end

struct TargetViolationError <: Exception
    value
    target_set
    judgment::Judgment
end

struct InconsistentEvidenceError <: Exception
    point
    source_set
    domain_set
    source_judgment::Judgment
    domain_judgment::Judgment
    subset_evidence::Judgment
end

struct InvalidEquivalenceError <: Exception
    evidence
end

struct InvalidQuotientError <: Exception
    detail::String
end

struct _DescentUnknownError <: Exception
    evidence::Judgment
end

struct _NonDescendingOperationError <: Exception
    evidence::Judgment
end

Base.showerror(io::IO, e::IncompatibleEndpointsError) =
    print(io, "map endpoints are known incompatible: ", e.judgment)
Base.showerror(io::IO, e::EndpointCompatibilityUnknownError) =
    print(io, "map endpoint compatibility is unknown: ", e.judgment)
Base.showerror(io::IO, e::OutsideSourceError) =
    print(io, "point is known to lie outside the map source: ", e.judgment)
Base.showerror(io::IO, e::SourceMembershipUnknownError) =
    print(io, "membership in the map source could not be established: ", e.judgment)
Base.showerror(io::IO, e::MapMembershipNotApplicableError) =
    print(io, "membership is not meaningful for this map ", e.role, ": ", e.judgment)
Base.showerror(io::IO, e::OutsideDomainError) =
    print(io, "point is known to lie outside the actual map domain: ", e.judgment)
Base.showerror(io::IO, e::DomainMembershipUnknownError) =
    print(io, "applicability in the actual map domain is unknown: ", e.judgment)
Base.showerror(io::IO, e::TargetViolationError) =
    print(io, "map result is known not to lie in its declared target: ", e.judgment)
Base.showerror(io::IO, e::InconsistentEvidenceError) =
    print(io, "accepted domain membership and subset evidence conflict with source membership: ",
        e.source_judgment)
Base.showerror(io::IO, e::InvalidEquivalenceError) =
    print(io, "equivalence properties need affirmed Established or AssumptionDependent evidence: ", e.evidence)
Base.showerror(io::IO, e::InvalidQuotientError) = print(io, "invalid quotient: ", e.detail)
Base.showerror(io::IO, e::_DescentUnknownError) =
    print(io, "operation descent is unknown: ", e.evidence)
Base.showerror(io::IO, e::_NonDescendingOperationError) =
    print(io, "operation descent is refuted: ", e.evidence)
