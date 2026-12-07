module SetSemantics

using SHA

include("evidence.jl")
include("sets.jl")
include("errors.jl")
include("subsets.jl")
include("relations.jl")
include("maps.jl")
include("derived_sets.jl")
include("families.jl")
include("quotients.jl")

include("formal/kinds.jl")
include("formal/terms.jl")
include("formal/formulas.jl")
include("formal/binders.jl")
include("formal/scoped.jl")
include("formal/substitution.jl")
include("formal/binder_recipe_types.jl")
include("formal/set_calculus.jl")
include("formal/binder_recipes.jl")
include("formal/relation_map_calculus.jl")


include("theory/semantic_ids.jl")
include("theory/research_declarations.jl")

include("proof/contexts.jl")
include("proof/certificates.jl")
include("proof/kernel.jl")
include("proof/artifacts.jl")
include("theory/mathematical_declarations.jl")
include("proof/theorem_admission.jl")
include("proof/schemas.jl")
include("theory/provenance.jl")
include("portable/codec.jl")
include("portable/bundle.jl")
include("formal/range_independent_families.jl")
include("theory/carrier_origin.jl")
include("theory/carrier_interface.jl")
include("theory/map_interface.jl")
include("theory/certified_semantic_support.jl")
include("foundation/set_theory_provider.jl")
include("foundation/parameterized_construction.jl")
include("foundation/bounded_separation.jl")
include("foundation/cartesian_product.jl")
include("foundation/functional_relation_map.jl")
include("foundation/quotient_carrier.jl")
include("foundation/constructed_carrier_persistence.jl")
include("foundation/mathematical_completion.jl")

include("bridge/interpretation.jl")
include("bridge/realization.jl")
include("bridge/observations.jl")
include("bridge/formal_support.jl")
include("bridge/comparison.jl")

include("reasoning/finite_reasoning.jl")
include("proof/structured.jl")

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
export FormalKind, ObjectKind, SetKind, MapKind, RelationKind, FormulaKind,
       FormalTerm, FormalFormula, BoundVariableTerm, ParameterTerm,
       DeclaredConstantTerm, RuntimeConstantTerm, MapApplicationTerm, PairTerm,
       FormalMapSymbol, FormalRelationSymbol, ProductSetTerm, formal_map,
       formal_total_map, formal_relation, product_set,
       FormationContext, extend_formation_context, formation_context,
       SetoidLawFormulas, setoid_law_formulas, map_respectfulness_formula,
       subset_respectfulness_formula, relation_respectfulness_formula, equal_in,
       formal_kind, portability, is_portable, Portability, Portable, SessionLocal,
       BottomFormula, MembershipFormula, SubsetFormula, ElementEqualityFormula,
       RelationFormula, AndFormula, OrFormula, ImpliesFormula, ForAllInFormula,
       ExistsInFormula, membership_formula, subset_formula,
       element_equality_formula, relation_formula, and_formula, or_formula,
       implies_formula, not_formula, iff_formula, forall_in, exists_in,
       canonicalize, free_variables, is_closed, substitute_bound,
       substitute_parameter, substitute_term, instantiate_bound,
       shift_bound_variables, apply_term, pair_term
export EmptySetTerm, SingletonSetTerm, FiniteSetTerm, ComprehensionSetTerm,
       PowerSetTerm, UnionSetTerm, IntersectionSetTerm, DifferenceSetTerm,
       ComplementSetTerm, SymmetricDifferenceSetTerm, FormalSetFamily,
       IndexedUnionSetTerm, IndexedIntersectionSetTerm,
       empty_set, singleton_set, finite_set, comprehension_set, power_set,
       union_set, intersection_set, difference_set, complement_set,
       symmetric_difference_set, set_family, indexed_union,
       indexed_intersection, set_membership_formula, set_inclusion_formula,
       set_respectfulness_formula, comprehension_respectfulness_formula,
       formal_subset_formula,
       set_extensional_equivalence_formula, proper_subset_formula,
       disjoint_formula, nonempty_formula, set_family_subset_formula,
       set_family_respectfulness_formula, powerset_element_equivalence_formula,
       forall_in_set, exists_in_set
export IdentityMapTerm, CompositeMapTerm, IdentityRelationTerm,
       ConverseRelationTerm, CompositeRelationTerm, RestrictedRelationTerm,
       MapGraphRelationTerm, identity_map, compose_maps, map_apply_term,
       map_source, map_domain, map_target, map_argument_kind, map_result_kind,
       map_extensional_equivalence_formula, map_action_equivalence_formula,
       map_injective_formula,
       map_surjective_formula, map_bijective_formula,
       map_domain_inclusion_formula, map_preimage_set, map_image_set,
       map_range_set, map_fiber_set, map_graph_relation,
       identity_relation, converse_relation, compose_relations,
       restrict_relation, relation_holds_formula, relation_left_domain,
       relation_right_domain, relation_left_kind, relation_right_kind,
       relation_extensional_equivalence_formula, relation_reflexive_formula,
       relation_symmetric_formula, relation_transitive_formula,
       relation_antisymmetric_formula, equivalence_relation_formula,
       relation_right_unique_formula, relation_left_total_formula,
       relation_domain_set, relation_range_set,
       map_relation_respectfulness_formula,
       quotient_descent_requirements_formula,
       map_preimage_respectfulness_formula
export ProofContext, ProofCertificate, KernelCheckResult, check_certificate,
       proof_accepted, proof_conclusion, proof_rejection_reason,
       HypothesisNode, AndIntroNode, AndElimLeftNode, AndElimRightNode,
       OrIntroLeftNode, OrIntroRightNode, OrElimNode, ImplicationIntroNode,
       ImplicationElimNode, FalseElimNode, ForAllIntroNode, ForAllElimNode,
       ExistsIntroNode, ExistsElimNode
export VerificationClass, AdmissionChecked, KernelChecked, DefinitionChecked, Assumed, Unverified,
       SemanticDigest, FoundationProfile, SemanticSetCore, foundation_id,
       foundation_label, SymbolDescriptor, semantic_digest, DeclarationRef,
       declaration_ids, AbstractDeclaration, ObjectDeclaration, AdmissionArtifact,
       TheoryEntry, TheorySnapshot, theory_entries,
       theory_digest, foundation, declarations, dependencies, semantic_key,
       display_name, semantic_id, declaration_ref, lookup, extend, declare_object,
       formal_symbol, verification_class, DuplicateSemanticKeyError,
       UnknownDeclarationReferenceError
export Definition, Axiom, Conjecture, define_object, declare_axiom,
       declare_conjecture, definition_body, statement
export CheckedProofArtifact, checked_proof, proof_artifact_digest,
       TopLevelAxiomPremise, TheoremPremise, AdmissionAssumptionRef,
       AdmissionAssumptionPremise
export AbstractCarrierDeclaration, is_carrier_declaration, carrier_symbol,
       carrier_element_kind, carrier_dependencies, carrier_equality_interpretation,
       carrier_provenance_kind, carrier_existence_basis, verify_carrier_in_theory
export is_map_declaration, verify_map_in_theory, map_domain_carrier,
       map_codomain_carrier, map_equality_semantics, map_is_total,
       map_is_respectful, map_provenance_kind, map_existence_basis,
       map_has_representative_realization, map_has_computable_realization
export SetDeclaration, MapDeclaration, RelationDeclaration, set_candidate,
       map_candidate, relation_candidate, element_kind, required_obligations,
       AssumedObligation, ProvenObligation, assume_obligation, prove_obligation,
       admit_mathematical, declare_set, declare_map, declare_relation,
       admission_assumption_refs
export Theorem, declare_theorem, prove_theorem
export SchemaParameter, TheoremSchema, declare_theorem_schema, instantiate_schema
export ProvenanceReport, explain, statement_dependencies,
       definition_dependencies, theorem_dependencies, axiom_dependencies,
       admission_assumption_dependencies, assumption_dependencies,
       proof_dependencies, ConsistencyStatus, NoKnownContradiction,
       KnownInconsistent, consistency_status
export ReplayLimits, PortableArtifactParseError, PortableArtifactLimitError,
       PortableArtifactVersionError, DigestMismatchError, ReplayVerificationError,
       TheoryBundle, PORTABLE_FORMAT_VERSION, encode_bundle, replay_bundle
export RuntimeInterpretation, RuntimeHandle, RuntimeBinding,
       RuntimeBindingCategory, ObjectBinding, SetBinding, MapBinding,
       RelationBinding, MissingRuntimeBindingError, RuntimeBindingKindError,
       RuntimeBindingTheoryError, RuntimeBindingConflictError,
       RuntimeEvaluationError, interpretation_theory, bindings, assume_binding,
       assume_object_binding, assume_set_binding, assume_map_binding,
       assume_relation_binding, checked_map_binding, checked_relation_binding,
       check_binding, runtime_binding, runtime_handle, runtime_value,
       formal_ref, binding_category, realize_term
export RuntimeObservation, observe, observation_formula,
       observation_operation, observation_bindings, judgment,
       runtime_membership_formula, formal_judgment,
       InterpretedFormalSupport, interpret_theorem, support_bindings,
       BridgeStatus, Agreement, Conflict, Undetermined, NotComparable,
       BridgeComparison, compare, comparison_status
export CertifiedFinitePresentation, certify_finite_presentation,
       finite_presentation_formula, certify_structural_finite_set,
       FinitePredicateSchema, finite_predicate_schema,
       finite_predicate_case_formula, finite_predicate_case_obligations,
       finite_predicate_respectfulness_formula,
       finite_compile_exists, finite_compile_forall_refutation,
       finite_compile_forall_exhaustive,
       finite_compile_exists_refutation,
       FiniteAtomicEvidence, FiniteDecisionEnvironment,
       FiniteDecisionResult, FiniteDecisionTrace, FiniteTraceEvent,
       FiniteReasoningBudget, finite_decide_formula, finite_decide_forall,
       finite_decide_exists, finite_witness, finite_counterexample,
       finite_decide_map_injective, finite_decide_map_surjective,
       finite_decide_map_bijective, finite_decide_relation_reflexive,
       finite_decide_relation_symmetric, finite_decide_relation_transitive,
       finite_decide_equivalence_relation, finite_decide_quotient_descent
export finite_declare_theorem
export StructuredProofSession, StructuredProofResult, StructuredGoal,
       StructuredProofError, begin_structured_proof, structured_proof,
       open_goals, current_goal, focus_goal!, next_goal!, exact!, assumption!,
       intro!, fix!, and_intro!, or_left!, or_right!, and_left!, and_right!,
       and_elim_left!, and_elim_right!, and_elim!, cases!, apply!, specialize!,
       exists_intro!, exists_cases!, exfalso!, false_elim!, contradiction!,
       have!, finish_structured_proof, declare_structured_theorem,
       render_goal, render_context, render_proof_state, proof_summary

end # module SetSemantics
