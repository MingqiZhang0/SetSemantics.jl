module SetSemantics

include("evidence.jl")
include("sets.jl")
include("errors.jl")
include("relations.jl")
include("maps.jl")
include("quotients.jl")

export Judgment, JudgmentOutcome, EvidenceBasis, Affirmed, Denied, Unknown,
       NotApplicable, Established, AssumptionDependent, assume, is_affirmed,
       is_denied, is_unknown, is_not_applicable, is_established,
       is_assumption_dependent, evidence_basis, provenance
export PredicateSet, membership, object_compatibility
export left_endpoint, right_endpoint, relates, EquivalenceRelation, equivalence_evidence
export source, target, domain, apply, compose, domain_subset_evidence,
       composition_evidence
export QuotientSet, EquivalenceClass, carrier, representative, same_class,
       quotient_map
export IncompatibleEndpointsError, EndpointCompatibilityUnknownError,
       OutsideSourceError, SourceMembershipUnknownError, OutsideDomainError,
       MapMembershipNotApplicableError, DomainMembershipUnknownError, TargetViolationError,
       InconsistentEvidenceError, InvalidEquivalenceError, InvalidQuotientError

end # module SetSemantics
