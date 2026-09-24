module SetSemantics

include("evidence.jl")
include("sets.jl")
include("errors.jl")
include("relations.jl")
include("maps.jl")
include("quotients.jl")

export Judgment, JudgmentStatus, Established, Refuted, Assumed, Unknown,
       NotApplicable, is_established, is_refuted, is_assumed, is_unknown,
       is_not_applicable, provenance
export PredicateSet, membership, object_compatibility
export relates, EquivalenceRelation, equivalence_evidence
export source, target, domain, apply, compose, domain_subset_evidence,
       composition_evidence
export QuotientSet, EquivalenceClass, carrier, representative, same_class,
       quotient_map
export IncompatibleEndpointsError, EndpointCompatibilityUnknownError,
       OutsideSourceError, SourceMembershipUnknownError, OutsideDomainError,
       MapMembershipNotApplicableError, DomainMembershipUnknownError, TargetViolationError,
       InvalidEquivalenceError, InvalidQuotientError

end # module SetSemantics
