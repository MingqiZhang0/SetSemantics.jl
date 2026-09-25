module SetSemantics

include("evidence.jl")
include("sets.jl")
include("errors.jl")
include("subsets.jl")
include("relations.jl")
include("maps.jl")
include("derived_sets.jl")
include("families.jl")
include("quotients.jl")

export Judgment, JudgmentOutcome, EvidenceBasis, Affirmed, Denied, Unknown,
       NotApplicable, Established, AssumptionDependent, assume, is_affirmed,
       is_denied, is_unknown, is_not_applicable, is_established,
       is_assumption_dependent, evidence_basis, provenance
export PredicateSet, membership, same_context, subseteq, SubsetInclusion,
       included_set, ambient_set, inclusion_evidence, subset_inclusion,
       assume_subset
export left_endpoint, right_endpoint, relates, EquivalenceRelation, equivalence_evidence
export source, target, domain, apply, compose, domain_inclusion,
       composition_context_evidence, restrict
export ImageSet, image, defining_map, image_source_set, image_domain_inclusion
export PreimageSet, preimage, preimage_target_set, preimage_target_inclusion,
       preimage_domain_inclusion, preimage_source_inclusion
export IndexedFamily, index_set, family_value
export QuotientSet, EquivalenceClass, carrier, representative, same_class,
       quotient_map
export IncompatibleEndpointsError, EndpointContextUnknownError,
       OutsideSourceError, SourceMembershipUnknownError, OutsideDomainError,
       MapMembershipNotApplicableError, DomainMembershipUnknownError, TargetViolationError,
       InconsistentEvidenceError, InvalidEquivalenceError, InvalidQuotientError
export InvalidSubsetInclusionError, SubsetEndpointMismatchError,
       SubsetEndpointIdentityUnknownError, IncompatibleSubsetContextsError,
       SubsetContextIdentityUnknownError, OutsideIndexSetError,
       IndexMembershipUnknownError, IndexMembershipNotApplicableError

end # module SetSemantics
