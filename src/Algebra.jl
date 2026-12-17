module Algebra

using SetSemantics

include("proof_helpers.jl")
include("operations.jl")
include("axioms.jl")
include("universal_operations.jl")
include("generative/relational_operations.jl")
include("algebraic_terms.jl")
include("structures.jl")
include("morphisms.jl")
include("subgroups.jl")
include("theorems/identity_uniqueness.jl")
include("theorems/inverse_uniqueness.jl")
include("theorems/cancellation.jl")
include("theorems/group_properties.jl")
include("theorems/group_equations.jl")
include("theorems/homomorphism_theorems.jl")
include("rings.jl")
include("ring_morphisms.jl")
include("theorems/ring_theorems.jl")
include("fields.jl")
include("modules.jl")
include("theorems/module_theorems.jl")
include("generative/term_semantics.jl")
include("generative/theory_spec.jl")
include("generative/equational_rules.jl")
include("generative/proof_search.jl")
include("generative/proof_compiler.jl")
include("generative/theory_mapping.jl")
include("generative/construction_contracts.jl")
include("generative/substructure_construction.jl")
include("generative/identity_inheritance.jl")
include("generative/fixed_point_subalgebra.jl")
include("generative/equalizer_and_quotient.jl")
include("generative/bounded_separation_integration.jl")
include("generative/cartesian_product_integration.jl")
include("generative/compositional_morphisms.jl")
include("generative/universal_quotient.jl")
include("phase2b/theory_bridge.jl")
include("phase2b/ideals_and_quotient_rings.jl")
include("phase2b/kernels_and_isomorphism.jl")
include("phase2b/normal_subgroups_and_quotient_groups.jl")
include("phase2b/submodules_and_quotient_modules.jl")
include("generative/equational_reflection.jl")
include("generative/definitional_relations.jl")
include("computation/computation_results.jl")
include("computation/effective_representations.jl")
include("computation/finite_models.jl")
include("computation/computational_properties.jl")
include("computation/strategy_selection.jl")
include("computation/term_evaluation.jl")
include("computation/finite_quotient.jl")
include("computation/symbolic_computation.jl")
include("computation/nc_polynomials.jl")
include("computation/nc_rewriting.jl")
include("computation/nc_completion.jl")
include("computation/equation_representation.jl")
include("computation/constraint_extraction.jl")
include("computation/exact_linear_solver.jl")
include("computation/operator_solving.jl")
include("computation/effective_linear_spaces.jl")
include("computation/matrix_properties.jl")
include("computation/exact_matrix_polynomials.jl")
include("computation/invariant_subspaces.jl")
include("computation/spectral_computation.jl")
include("computation/computation_registry.jl")
include("phase2c/finite_generation.jl")
include("phase2c/finite_congruence_generation.jl")
include("phase2c/free_structures.jl")
include("phase2c/presentations_and_bridge.jl")
include("phase3a/ring_properties.jl")
include("phase3a/units_and_unit_groups.jl")
include("phase3a/zero_divisors.jl")
include("phase3a/ring_centers.jl")
include("phase3a/integral_domains.jl")
include("phase3a/finite_ring_analysis.jl")
include("phase3a/field_computation_bridge.jl")
include("phase3b/multiplicative_sets.jl")
include("phase3b/localization_relations.jl")
include("phase3b/localizations.jl")
include("phase3b/localization_homomorphisms.jl")
include("phase3b/fraction_fields.jl")
include("phase3b/prime_and_maximal_ideals.jl")
include("phase3b/residue_fields_and_bridge.jl")
include("phase3b/formal_localization_proofs.jl")
include("phase3c/coefficient_domain_extensions.jl")
include("phase3c/polynomial_rings.jl")
include("phase3c/polynomial_division.jl")
include("phase3c/euclidean_domains.jl")
include("phase3c/principal_ideals_and_content.jl")
include("phase3c/irreducibility_and_factorization.jl")
include("phase3c/multivariate_polynomials.jl")
include("phase3c/rational_function_fields.jl")
include("phase3c/spectral_and_formal_proofs.jl")
include("phase3d/field_extensions.jl")
include("phase3d/embeddings_bases_towers.jl")
include("phase3d/homomorphisms_frobenius_trace_norm.jl")
include("phase3d/algebraic_spectral_bridge.jl")
include("phase4a/effective_modules.jl")
include("phase4a/module_homomorphisms.jl")
include("phase4a/free_modules.jl")
include("phase4a/submodules_and_quotients.jl")
include("phase4a/direct_sums.jl")
include("phase4a/matrices_solving_and_bridges.jl")
include("phase4a/formal_module_proofs.jl")
include("phase4b/vector_spaces.jl")
include("phase4b/spans_bases_dimension.jl")
include("phase4b/subspaces_and_quotients.jl")
include("phase4b/linear_maps_and_operators.jl")
include("phase4b/formal_vector_space_proofs.jl")
include("phase4c/effective_pid_contracts.jl")
include("phase4c/unimodular_matrix_operations.jl")
include("phase4c/smith_normal_form.jl")
include("phase4c/pid_submodules_and_solving.jl")
include("phase4c/finitely_presented_modules.jl")
include("phase4c/operator_rational_canonical_form.jl")
include("phase4c/formal_pid_module_proofs.jl")
include("phase4d/dual_spaces.jl")
include("phase4d/annihilators_and_module_duality.jl")
include("phase4d/bilinear_forms.jl")
include("phase4d/sesquilinear_forms.jl")
include("phase4d/quadratic_forms.jl")
include("phase4d/inner_products_and_orthogonality.jl")
include("phase4d/adjoints_and_operator_properties.jl")
include("phase4d/formal_duality_and_form_proofs.jl")
include("phase5a/tensor_computation_evidence.jl")
include("phase5a/bilinear_module_maps.jl")
include("phase5a/tensor_product_representation.jl")
include("phase5a/vector_space_tensor_products.jl")
include("phase5a/finitely_presented_module_tensor_products.jl")
include("phase5a/tensor_universal_property.jl")
include("phase5a/tensor_map_functoriality.jl")
include("phase5a/tensor_canonical_isomorphisms.jl")
include("phase5a/multilinear_maps.jl")
include("phase5a/tensor_forms_and_operator_bridge.jl")
include("phase5a/formal_tensor_product_proofs.jl")

export AlgebraicCarrier, ProductPresentation, BinaryOperation,
       algebraic_carrier, binary_operation, operation_key,
       product_existence_formula, product_uniqueness_formula,
       # Universal operations (ALG-U0, U1, U2)
       OperationSignature, operation_signature, arity, input_sorts, output_sort,
       SingletonCarrier, singleton_carrier, declare_singleton_carrier,
       NullaryOperation, nullary_operation, declare_nullary_operation,
       UnaryOperation, unary_operation, qualify_unary_operation,
       HeterogeneousProductPresentation, HeterogeneousBinaryOperation,
       het_product_existence_formula, het_product_uniqueness_formula,
       heterogeneous_binary_operation,
       TernaryProductPresentation, TernaryOperation,
       ternary_product_existence_formula, ternary_product_uniqueness_formula,
       ternary_operation,
       UniversalOperation,
       # Algebraic terms (ALG-U3)
       AlgTerm, AlgVar, AlgApp, alg_var, alg_app, term_carrier, elaborate_term_equation,
       # Axioms
       carrier_nonempty_formula, singleton_uniqueness_formula,
       associativity_formula, commutativity_formula,
       left_distributivity_formula, right_distributivity_formula,
       left_identity_formula, right_identity_formula,
       left_inverse_formula, right_inverse_formula,
       multiplication_preservation_formula,
       # Structures (ALG1, ALG-C, ALG-G3)
       AlgebraicEvidence, AlgebraicStructure,
       Magma, Semigroup, Monoid, Group, AbelianGroup,
       magma, semigroup, declare_semigroup, monoid, declare_monoid,
       group, declare_group, abelian_group, declare_abelian_group,
       forget_to_magma, forget_to_semigroup, forget_to_monoid, forget_to_group,
       algebra_carrier, operation, structure_identity,
       # Morphisms (ALG5, ALG-G2)
       GroupHomomorphism, group_homomorphism, declare_group_homomorphism,
       identity_map_formula, map_composition_formula, roundtrip_identity_formula,
       GroupIsomorphism, group_isomorphism,
       # Subgroups (ALG-G4)
       SubgroupStructure, subgroup_structure,
       injective_map_formula, subgroup_contains_identity_formula,
       subgroup_closed_mul_formula, subgroup_closed_inv_formula,
       one_step_subgroup_criterion_formula, prove_subgroup_contains_identity,
       # Theorems (ALG2-5, ALG-G1, G2, G3)
       identity_uniqueness_formula, prove_identity_uniqueness,
       inverse_uniqueness_formula, prove_inverse_uniqueness,
       left_cancellation_formula, prove_left_cancellation,
       right_cancellation_formula, prove_right_cancellation,
       double_inverse_formula, prove_double_inverse,
       identity_inverse_formula, prove_identity_inverse,
       product_inverse_formula, prove_product_inverse,
       abelian_product_inverse_formula, prove_abelian_product_inverse,
       homomorphism_preserves_identity_formula, prove_homomorphism_preserves_identity,
       homomorphism_preserves_inverse_formula, prove_homomorphism_preserves_inverse,
       prove_homomorphism_composition, declare_identity_homomorphism,
       # Phase 2A: C01-C03, S, G, SR, R, RT, RM, F, M, MT, L
       nullary_constant_correspondence_formula, IdentityCorrespondence,
       qualify_identity_correspondence, qualify_inverse_unary_operation, qualify_identity_unary_operation,
       CommutativeSemigroup, commutative_semigroup, declare_commutative_semigroup,
       CommutativeMonoid, commutative_monoid, declare_commutative_monoid,
       forget_to_commutative_semigroup, forget_to_commutative_monoid,
       left_equation_existence_formula, prove_left_equation_existence,
       left_equation_uniqueness_formula, prove_left_equation_uniqueness,
       right_equation_existence_formula, prove_right_equation_existence,
       right_equation_uniqueness_formula, prove_right_equation_uniqueness,
       prove_subgroup_closed_inv, prove_subgroup_closed_mul,
       subgroup_induced_mul_functional_formula, prove_subgroup_induced_mul_functional,
       left_zero_absorption_formula, right_zero_absorption_formula,
       Semiring, semiring, declare_semiring,
       CommutativeSemiring, commutative_semiring, declare_commutative_semiring,
       Ring, ring, declare_ring,
       UnitalRing, unital_ring, declare_unital_ring,
       CommutativeRing, commutative_ring, declare_commutative_ring,
       RingLikeStructure, additive_operation, multiplicative_operation,
       zero_sym, one_sym, neg_sym, forget_to_semiring, forget_to_ring, forget_to_unital_ring,
       prove_ring_right_zero_absorption, prove_ring_left_zero_absorption,
       ring_left_negation_formula, prove_ring_left_negation,
       ring_right_negation_formula, prove_ring_right_negation,
       ring_neg_times_neg_formula, prove_ring_neg_times_neg,
       zero_ring_collapse_formula, prove_zero_ring_collapse,
       RingHomomorphism, ring_homomorphism, declare_ring_homomorphism,
       unital_one_preservation_formula, UnitalRingHomomorphism, unital_ring_homomorphism,
       nontrivial_ring_formula, no_zero_divisors_disjunctive_formula,
       no_zero_divisors_negated_formula, nonzero_left_cancellation_formula,
       nonzero_multiplicative_inverse_formula,
       IntegralDomain, integral_domain, declare_integral_domain,
       DivisionRing, division_ring, declare_division_ring,
       Field, field, declare_field, forget_to_division_ring,
       prove_division_ring_nonzero_left_cancellation,
       left_action_vector_add_formula, left_action_scalar_add_formula,
       left_action_assoc_formula, left_action_unit_formula,
       left_action_zero_scalar_formula, left_action_zero_vector_formula,
       right_action_vector_add_formula, right_action_scalar_add_formula,
       right_action_assoc_formula, right_action_unit_formula,
       bimodule_compatibility_formula,
       LeftSemimodule, left_semimodule,
       LeftModule, left_module, declare_left_module,
       RightModule, right_module, declare_right_module,
       Bimodule, bimodule,
       VectorSpace, vector_space,
       scalar_preservation_formula, ModuleHomomorphism, module_homomorphism,
       LinearMap, linear_map,
       prove_module_zero_scalar, prove_module_zero_vector,
       # JMC-GEN0: Definition-Driven Mathematical Generativity
       alg_term_equal, alg_term_size, alg_term_vars, alg_term_substitute,
       alg_term_at, alg_term_replace_at, alg_term_paths, alg_term_string,
       elaborate_conditional_term_equation,
       term_eval_formula, term_eval_existence_formula, term_eval_uniqueness_formula,
       prove_term_eval_existence, prove_term_eval_uniqueness,
       EquationalLaw, register_equational_law, declare_equational_law,
       GenerativeTheorySpec, generative_theory_spec,
       RewriteRule, match_term, generate_rewrite_rules,
       ProofStep, EquationalProofTrace,
       search_equational_proof, guided_equational_proof,
       compile_equational_proof,
       compose_equational_theorems, compile_equational_proof_compositional,
       discharge_conditional_theorem, DerivationResult, prove_equational_goal,
       TheoryMapping, translate_term, theory_mapping, transfer_proof_trace, transfer_theorem,
       substructure_closure_obligations, homomorphism_preservation_obligations,
       congruence_compatibility_obligations, property_inheritance_classification,
       # JMC-GEN2: Relational Operations, Generic Substructures, Identity Inheritance, Fixed-Point Subalgebra
       build_relation_schema, verify_relation_schema_domains, instantiate_relation_schema,
       relational_totality_formula, relational_functionality_formula, relational_respectfulness_formula,
       RelationalOperationCandidate, relational_operation_candidate,
       RelationalOperation, qualify_relational_operation, operation_graph_schema,
       SubcarrierInclusion, subcarrier_inclusion, induced_operation_schema,
       prove_induced_operation_totality, prove_induced_operation_respectfulness,
       prove_induced_operation_functionality, construct_induced_relational_operation,
       QualifiedRelationalSubalgebra, construct_relational_subalgebra,
       lift_term_to_subalgebra, inherit_equational_identity,
       fixed_point_predicate, fixed_point_image_soundness_formula,
       fixed_point_image_completeness_formula, prove_fixed_point_closure,
       # JMC-GEN2B: Relation Saturation, Recursive Substructures, Equalizer & Quotient Prototype
       saturated_relation_schema, relational_output_saturation_formula,
       relational_graph_inclusion_formula, relational_same_value_formula,
       prove_saturated_relation_properties,
       direct_restricted_operation_schema, prove_composed_injection_injectivity,
       equalizer_predicate, equalizer_image_soundness_formula,
       equalizer_image_completeness_formula, prove_equalizer_closure,
       QuotientProjection, quotient_surjectivity_formula,
       quotient_kernel_fwd_formula, quotient_kernel_bwd_formula,
       quotient_projection, quotient_operation_schema,
       prove_quotient_operation_totality, prove_quotient_operation_respectfulness,
       prove_quotient_operation_functionality, construct_quotient_relational_operation,
       # JMC-ST0 Research Candidate: Bounded Separation & Constructed Carrier Integration
       QualifiedCarrierDeclaration,
       qualified_carrier_from_declaration,
       prove_fixed_point_predicate_compatibility,
       prove_equalizer_predicate_compatibility,
       construct_bounded_separation_subcarrier,
       # JMC-ST1 Research Candidate: Constructed Cartesian Products & Direct Product Integration
       construct_cartesian_product_carrier,
       constructed_product_presentation,
       construct_direct_product_unary_algebra,
       # JMC-ST2 Research Candidate: Compositional Morphisms & Functional-Relation Map Formation
       composed_relation_schema,
       compose_relational_operations,
       form_map_from_functional_relation,
       construct_composite_map,
       construct_domain_restriction_map,
       construct_product_pairing_map,
       construct_relational_inverse,
       construct_quotient_valued_map,
       # JMC-ST3 Research Candidate: Constructed Quotient Carriers, Descent & Universal Quotient Algebras
       operation_to_relational,
       construct_quotient_carrier,
       descent_compatibility_formula,
       descent_relation_schema,
       construct_quotient_descent,
       construct_automatic_quotient_valued_map,
       congruence_obligation_formula,
       QualifiedQuotientAlgebra,
       lift_term_to_quotient,
       inherit_quotient_equational_identity,
       construct_quotient_algebra,
       # Algebra Phase 2B: Definition-Driven Ideals, Congruences, Quotient Structures & Algebraic Isomorphism
       group_to_generative_spec,
       abelian_group_to_generative_spec,
       ring_to_generative_spec,
       left_module_to_generative_spec,
       quotient_projection_preservation_formula,
       prove_quotient_projection_preservation,
       ideal_left_absorption_formula,
       ideal_right_absorption_formula,
       LeftIdeal, RightIdeal, TwoSidedIdeal,
       left_ideal, right_ideal, two_sided_ideal,
       ideal_congruence_schema,
       QualifiedQuotientRing,
       quotient_ring,
       kernel_congruence_schema,
       prove_kernel_congruence_equiv,
       relational_homomorphism_preservation_formula,
       prove_kernel_congruence_op,
       construct_homomorphism_kernel,
       AlgebraicIsomorphism,
       prove_first_isomorphism_theorem,
       normal_subgroup_formula,
       NormalSubgroup, normal_subgroup,
       normal_subgroup_congruence_schema,
       QualifiedQuotientGroup,
       quotient_group,
       submodule_scalar_closure_formula,
       Submodule, submodule,
       identity_equivalence_data,
       QualifiedQuotientModule,
       quotient_module,
       # JMC-GEN3A: Generic Equational Reflection
       relational_injective_formula,
       relational_embedding_preservation_formula,
       SortEmbedding, sort_embedding,
       AlgebraicEmbedding, algebraic_embedding,
       algebraic_embedding_from_isomorphism,
       translate_term_along_embedding,
       reflect_equational_identity,
       reflect_equational_laws,
       # JMC-GEN3A: Definitional Relation Abbreviations
       DefinitionalRelation,
       definitional_biconditional_formula,
       define_relation_abbreviation,
       abbreviate_relational_operation,
       definitional_authority_status,
       verify_definitional_relation_contract,
       transfer_relational_injectivity,
       transfer_relational_preservation,
       transport_equational_law_along_definitions,
       # JMC-GEN4A: Definition-Driven Mathematical Computation
       VALID_COMPUTATION_STATUSES, VALID_EVIDENCE_TIERS,
       ComputationalEvidence, ComputationResult, is_success, is_kernel_checked,
       VALID_EQUALITY_DECISIONS, EffectiveCarrier, decide_equality,
       finite_carrier_representation, general_carrier_representation,
       EffectiveOperation, finite_operation_table, freeze_operation_callback,
       callback_operation_realization, apply_effective_op, reset_op_count!,
       EffectiveRepresentation, effective_representation,
       has_effective_carrier, get_effective_carrier,
       has_effective_operation, get_effective_operation,
       reset_all_op_counts!, total_op_count,
       evaluate_formula, verify_finite_model,
       PropertyEvidence, resolve_property_evidence, resolve_carrier_capability,
       ComputationTask, ComputationStrategy, StrategyRegistry,
       register_strategy!, select_and_execute, default_strategy_registry,
       STRATEGY_GENERIC_TERM_EVAL, evaluate_term,
       STRATEGY_ASSOCIATIVE_BINARY_POWER, STRATEGY_LINEAR_REPEATED_POWER, compute_power,
       EquivalenceClass, STRATEGY_FINITE_EQUIV_CLASSES, compute_equivalence_classes,
       EffectiveQuotientAlgebra, STRATEGY_FINITE_QUOTIENT, construct_finite_quotient,
       verify_finite_isomorphism,
       ScalarPoly, scalar_zero, scalar_const, scalar_var,
       NCPoly, nc_zero, nc_one, nc_gen, nc_term,
       NCRewriteRule, AlgebraicRoleBindings,
       STRATEGY_SYMBOLIC_REDUCTION, reduce_symbolic_expression,
       # JMC-GEN4B: General Noncommutative Symbolic Computation, Certified Rewriting & Normal Forms
       CoefficientDomain, RationalDomain, IntegerDomain, ScalarPolyDomain, FiniteFieldPrimeDomain,
       coeff_type, coeff_characteristic, coeff_is_field, coeff_domain_name,
       coeff_zero, coeff_one, coeff_from_int, coeff_coerce,
       coeff_add, coeff_sub, coeff_neg, coeff_mul, coeff_iszero, coeff_isunit, coeff_inv, coeff_format,
       NCGenerator, nc_generator, nc_generator_from_op, NCGenWord, word_string,
       GeneralNCPoly, gnc_zero, gnc_one, gnc_const, gnc_gen, gnc_term, gnc_smul,
       nc_commutator, nc_anticommutator,
       MonomialOrder, DegLexOrder, compare_words, word_lt, word_gt, sort_words_desc,
       leading_word, leading_coeff,
       VALID_RELATION_SOURCES, NCRelation, nc_relation, nc_relation_eq,
       PresentedNCAlgebra, presented_nc_algebra,
       DirectedNCRule, orient_relation, make_manual_rule,
       NCRewriteSystem, build_rewrite_system,
       NCRewriteStep, NCRewriteTrace, TraceVerificationResult, verify_rewrite_trace,
       NCReductionResult, reduce_nc_poly,
       NCCriticalPair, CriticalPairResolution, find_critical_pairs, resolve_critical_pair,
       ConfluenceCertificate, check_confluence,
       CompletionResult, complete_rewrite_system,
       NormalFormResult, normal_form,
       NCEqualityResult, decide_nc_equality,
       enumerate_irreducible_words,
       presentation_from_theory_spec, nc_poly_to_alg_term,
       # JMC-GEN4C: Definition-Driven Equation Solving, Constraint Extraction & Exact Linear Algebra
       ScalarUnknown, scalar_unknown, ScalarParameter, scalar_parameter,
       unknown_poly_key, param_poly_key, unknown_scalar_poly, param_scalar_poly,
       lift_nc_poly_to_scalar_poly, lift_rewrite_system_to_scalar_poly,
       VALID_BASIS_STATUSES, LinearAnsatz, linear_ansatz,
       VALID_EQUATION_KINDS, AlgebraicEquation, nc_equation, scalar_equation,
       EquationSystem, VALID_SOLVE_GOALS, VALID_SOLVE_STATUSES, SolveTask,
       ConfluenceVerificationResult, verify_confluence_certificate,
       ScalarConstraint, ConstraintExtractionEvidence, extract_constraints,
       ExactLinearSystem, LinearClassificationResult, classify_and_extract_linear_system,
       RowOperation, EliminationTrace, InconsistencyCertificate,
       LinearSolutionSpace, LinearSolveResult, solve_exact_linear_system,
       LinearVerificationResult, replay_elimination_trace,
       verify_linear_solution, verify_linear_solution_space, verify_inconsistency_certificate,
       ConditionalBranch, ConditionalLinearResult, solve_conditional_scalar_linear,
       AnsatzSolutionSpace, reconstruct_ansatz_solutions, substitute_scalar_solution,
       SolveResult, solve_equation_task,
       CoordinateSolveResult, solve_coordinates,
       LinearIndependenceResult, check_linear_independence, extract_linear_basis,
       OperatorRepresentationResult, linear_operator_representation,
       # JMC-GEN4D: Definition-Driven Linear Operators, Matrix Realizations, Invariant Subspaces & Spectral Computation
       VALID_SPACE_BASIS_QUALIFICATIONS, EffectiveLinearSpace,
       free_coordinate_space, effective_nc_linear_space, space_coordinates, reconstruct_element,
       VALID_LINEARITY_QUALIFICATIONS, VALID_MATRIX_CONVENTIONS,
       EffectiveLinearOperator, is_endomorphism,
       matrix_linear_operator, commutator_linear_operator,
       left_mul_linear_operator, right_mul_linear_operator,
       linear_extension_from_callback, declare_linear_operator,
       MatrixRealization, to_column_convention, to_row_convention, matrix_realization,
       compose_realizations, exact_matrix_inverse,
       BasisTransformation, basis_transformation, similarity_transform,
       exact_trace, exact_determinant,
       InnerProductRealization, inner_product_realization,
       MatrixPropertyReport, inspect_matrix_properties,
       ExactUnivariatePoly, exact_univariate_poly, poly_iszero, poly_degree,
       poly_leading_coeff, poly_is_monic, poly_add, poly_sub, poly_mul,
       poly_divrem, poly_divides, poly_eval, eval_matrix_poly,
       CharacteristicPolyResult, characteristic_polynomial,
       MinimalPolyResult, minimal_polynomial,
       rational_roots, QuadraticFieldElement,
       AnnihilatorSpectralConstraint, annihilator_spectral_constraints,
       ExactEigenspaceResult, exact_eigenspace, spectral_projectors_two_eigenvalues,
       InvariantSubspace, check_invariant_subspace,
       SymmetryDecompositionResult, symmetry_invariant_decomposition,
       EigenpairVerification, SpectralVerificationResult, verify_numerical_spectrum,
       SpectralResult, compute_spectrum,
       GeneralizedSpectrumResult, solve_generalized_eigenproblem,
       reconstruct_eigenoperator,
       # Algebra Phase 2C: Generated Structures, Free Algebras, Generated Congruences & Universal Properties
       GenerationStep, GeneratedSubalgebra,
       generate_subalgebra, verify_generated_subalgebra,
       generate_subgroup, generate_subring, generate_submodule, generate_ideal,
       CongruenceMergeStep, GeneratedCongruence,
       generate_congruence, verify_generated_congruence, realize_generated_quotient,
       ideal_to_ring_congruence, congruence_to_ideal_elements,
       FreeMonoidSpec, FreeMonoidWord, free_monoid, empty_word, free_word,
       generator_insertion, concat_words, bounded_enumerate_words,
       FreeMonoidExtension, extend_free_monoid_map, evaluate_free_extension,
       FreeGenerator, FreeTermAlgebraSpec, free_gen_var_name,
       free_term_algebra, free_gen_term, free_app_term,
       FreeTermExtension, extend_free_term_map, evaluate_free_term_extension,
       FiniteFreeInvolution, finite_free_involution, extend_involution_map,
       FiniteFreeSemilattice, finite_free_semilattice, extend_semilattice_map,
       construct_universal_product_with_pairing,
       FreeAssociativeAlgebra, free_associative_algebra,
       FreeAlgebraExtension, extend_free_algebra_map, evaluate_free_algebra_extension,
       verify_presentation_ideal_consistency,
       PresentationHomomorphism, induce_presentation_homomorphism,
       evaluate_presentation_hom, check_matrix_representation_faithfulness,
       # Algebra Phase 3A: Ring-Theoretic Properties, Units, Zero Divisors, Integral Domains, Division Rings & Fields
       VALID_RING_PROPERTY_STATUSES, VALID_RING_EVIDENCE_SOURCES,
       RingPropertyEvidence, verify_evidence_binding,
       RingRoleBindings, ring_role_bindings,
       CONSTRUCTIVE_LOGIC_IMPLICATIONS,
       nonzero_right_cancellation_formula, is_unit_formula, central_element_formula,
       one_is_unit_formula, prove_one_is_unit,
       unit_inverse_uniqueness_formula, prove_unit_inverse_uniqueness,
       prove_unit_predicate_compatibility, construct_formal_unit_carrier,
       UnitWitness, check_unit,
       EffectiveUnitGroup, construct_unit_group, verify_unit_group,
       ZeroDivisorWitness, check_left_zero_divisor, check_right_zero_divisor, find_zero_divisors,
       NilpotentResult, check_nilpotent, find_nilpotents,
       IdempotentResult, check_idempotent, find_idempotents,
       prove_center_predicate_compatibility, construct_formal_center_carrier,
       CenterCheckResult, check_central_element,
       EffectiveRingCenter, compute_ring_center,
       prove_disjunctive_nzd_implies_negated,
       prove_division_ring_nonzero_right_cancellation,
       unital_hom_preserves_units_formula, prove_unital_hom_preserves_units,
       prove_commutative_division_ring_is_field,
       verify_finite_ring_axioms, RingPropertyReport, inspect_ring_properties,
       finite_integral_domain_to_field, analyze_quotient_ring,
       VerifiedFiniteFieldDomain, effective_coefficient_domain, solve_linear_system_over_ring,
       # Algebra Phase 3B: Localization, Fraction Fields, Prime & Maximal Ideals, Residue Fields
       VALID_MSET_MEMBERSHIP, MultiplicativeSetEvidence, MultiplicativeSet,
       is_in_multiplicative_set, verify_multiplicative_set, multiplicative_set,
       generate_multiplicative_set, unit_multiplicative_set, nonzero_multiplicative_set,
       FractionRepresentative, LocalizationEquivalenceWitness,
       check_fraction_equivalence, verify_localization_equivalence_relation,
       LocalizedRing, LocalizedElement, fraction, canonical_map, invert_denominator,
       localized_equal, localize, verify_localization, verify_localization_isomorphism,
       LocalizationHomomorphismEvidence, InducedLocalizationHomomorphism,
       evaluate_localization_hom, induce_localization_homomorphism,
       FractionFieldEvidence, EffectiveFractionField, ExactFractionElement,
       frac_element, frac_zero, frac_one, frac_equal, frac_iszero, frac_inv,
       integer_ring_bindings, construct_integer_fraction_field, construct_fraction_field,
       to_rational_domain_value, from_rational_domain_value,
       verify_rational_domain_correspondence, solve_linear_system_over_fraction_field,
       ZLocalizedAtElement, ZLocElement, construct_z_localized_at_element, zloc_element, check_zloc_unit,
       ZLocalizedAtPrime, ZLocalRingElement, construct_z_localized_at_prime, zlocal_element,
       is_in_local_maximal_ideal, is_unit_in_zlocal, zlocal_inv, zlocal_residue_map,
       EffectiveIdeal, is_in_ideal, verify_effective_ideal, construct_effective_ideal,
       PrimeIdealEvidence, check_prime_ideal, prime_complement_multiplicative_set,
       MaximalIdealEvidence, check_maximal_ideal, enumerate_finite_ideals,
       EffectiveQuotientRingResult, construct_quotient_ring_bindings,
       EffectiveResidueField, construct_residue_field,
       inspect_localization_properties,
       extend_ideal, contract_ideal, verify_prime_ideal_correspondence,
       localization_equiv_formula, localization_equiv_reflexive_formula, prove_localization_equiv_reflexive,
       localization_equiv_symmetric_formula, prove_localization_equiv_symmetric,
       disjunctive_prime_ideal_formula, prime_complement_mul_closed_formula, prove_prime_complement_mul_closed,
       construct_formal_localization_product_carrier,
       # Algebra Phase 3C: Polynomial Rings, Euclidean Domains, PID/UFD, Factorization & Rational Function Fields
       coeff_equal, coeff_is_commutative, coeff_is_unital, coeff_is_integral_domain,
       coeff_is_finite, coeff_order, coeff_elements, coeff_is_valid, coeff_zero_decidable,
       VerifiedRingDomain, effective_ring_domain, EffectiveFractionFieldDomain,
       PolynomialVariable, UnivariatePolynomialRing, UnivariatePolynomial,
       univariate_polynomial_ring, polynomial_ring, univariate_poly, univariate_poly_from_terms,
       poly_zero, poly_one, poly_const, generator,
       poly_degree_or_neg_inf, poly_is_constant, poly_coeff, leading_coefficient, leading_term,
       poly_make_monic, poly_neg, poly_smul, poly_pow, poly_eval_algebra,
       poly_function_equal_on_finite_domain, poly_derivative,
       to_exact_univariate_poly, from_exact_univariate_poly,
       PolynomialDivisionEvidence, poly_divrem_verified, verify_polynomial_division,
       PseudoDivisionEvidence, poly_pseudo_divrem, verify_pseudo_division,
       EuclideanDomainContract, integer_euclidean_contract, polynomial_euclidean_contract,
       EuclideanStep, ExtendedGCDEvidence, extended_gcd, poly_gcd, verify_gcd_evidence,
       PrincipalIdeal, principal_ideal, is_in_principal_ideal,
       PrincipalIdealEvidence, principalize_ideal, verify_principal_ideal_evidence,
       RING_HIERARCHY_CONTRACTS, verify_zx_not_pid_counterexample,
       PrimitivePartEvidence, poly_content, primitive_part, verify_primitive_part,
       is_primitive_poly, verify_gauss_lemma_instance,
       embed_zx_to_qx, clear_denominators_to_zx,
       IrreducibilityEvidence, FactorizationResult, factorization_status,
       poly_powmod, squarefree_factorization, check_irreducibility_finite_field,
       check_eisenstein_criterion, factor_polynomial, check_irreducibility, verify_factorization,
       PolynomialQuotientRing, poly_quotient_ring, poly_mod_reduce, poly_mod_add, poly_mod_mul, poly_mod_inv,
       PolyMonomialOrder, PolyLexOrder, PolyGrLexOrder, compare_exponents,
       MultivariatePolynomialRing, MultivariatePolynomial, multivariate_polynomial_ring,
       mv_zero, mv_one, mv_const, mv_monomial, total_degree, partial_degree,
       leading_monomial, partial_derivative, mv_eval, mv_eval_algebra,
       to_scalar_poly, from_scalar_poly,
       RationalFunctionField, RationalFunctionElement, fraction_field, rational_function,
       rf_zero, rf_one, rf_iszero, rf_normalize, rf_equal, rf_inv, eval_rational_function,
       RationalFunctionDomain, SymbolicLinearSolutionEvidence, solve_symbolic_linear_system,
       ResolventResult, compute_resolvent, compute_parametric_resolvent, verify_resolvent,
       SpectralFactorAnalysis, analyze_characteristic_polynomial, verify_minpoly_divides_charpoly,
       divides_formula, divides_reflexive_formula, prove_divides_reflexive,
       divides_zero_formula, prove_divides_zero,
       divides_sum_formula, prove_divides_sum,
       # Algebra Phase 3D: Field Extensions, Algebraic Elements, Minimal Polynomials & Effective Algebraic Fields
       verify_irreducibility_evidence,
       AlgebraicExtension, algebraic_extension, verify_extension,
       AlgebraicExtensionElement, ext_element, ext_zero, ext_one, ext_const, extension_generator,
       ExtensionInverseEvidence, ext_inv_verified, verify_extension_inverse,
       enumerate_extension_elements,
       AlgebraicExtensionDomain,
       FieldEmbedding, identity_embedding, canonical_embedding, compose_embeddings,
       embed_element, embed_vector, embed_matrix, embed_polynomial, verify_field_embedding,
       ExtensionBasis, power_basis, ext_coordinates, ext_reconstruct, verify_extension_basis,
       ExtensionTower, extension_tower, tower_degree, tower_product_basis,
       tower_coordinates, tower_hierarchical_coordinates, tower_reconstruct, verify_extension_tower,
       AlgebraicMinimalPolyResult, algebraic_minimal_polynomial, verify_algebraic_minimal_polynomial,
       ExtensionHomomorphism, apply_extension_hom, induce_extension_homomorphism,
       as_field_embedding, verify_extension_homomorphism, verify_finite_field_isomorphism,
       FrobeniusMap, frobenius_map, apply_frobenius, verify_frobenius_map, frobenius_orbit,
       check_separability,
       multiplication_matrix, field_trace, field_norm, verify_trace_and_norm,
       quadratic_extension_from_radicand, from_quadratic_element, to_quadratic_element,
       SelectedNumericEmbedding, selected_real_embedding, approx_value,
       algebraic_extension_from_factor, AlgebraicEigenpairBranch, ExactDiagonalizationResult,
       AlgebraicSpectrumResult, compute_algebraic_spectrum, verify_algebraic_spectrum,
       field_hom_preserves_nonzero_formula, prove_field_hom_preserves_nonzero,
       unital_hom_preserves_inverse_pair_formula, prove_unital_hom_preserves_inverse_pair,
       unital_hom_preserves_square_formula, prove_unital_hom_preserves_square,
       # Algebra Phase 4A: Modules, Free Modules, Submodules, Quotient Modules, Homomorphisms & Direct Sums
       VALID_MODULE_SIDES, VALID_MODULE_EVIDENCE_STATUSES,
       EffectiveScalarRing, scalar_eq, scalar_add, scalar_neg, scalar_sub, scalar_mul,
       scalar_iszero, scalar_isone, verify_scalar_ring, effective_scalar_ring,
       zmod_scalar_ring, matrix_ring_2x2_f2,
       ModuleStructureEvidence, EffectiveModule, module_scalar_ring,
       mod_eq, mod_iszero, mod_add, mod_neg, mod_sub, mod_smul_left, mod_smul_right, mod_smul,
       verify_effective_module, effective_left_module, effective_right_module, effective_bimodule,
       regular_left_module, regular_right_module, regular_bimodule, zero_module,
       restrict_scalars, to_generative_module_spec,
       VALID_HOM_QUALIFICATIONS, ModuleHomomorphismEvidence, EffectiveModuleHom,
       evaluate_hom, verify_module_homomorphism, effective_module_hom,
       identity_module_hom, zero_module_hom, compose_module_homs,
       add_module_homs, neg_module_hom, sub_module_homs, scale_module_hom,
       homs_equal_finite, check_injective, check_surjective, check_module_isomorphism,
       FreeModuleBasisEvidence, FreeModuleExtensionEvidence,
       free_module, free_left_module, free_right_module,
       standard_basis, free_basis_length, module_element, coordinates, reconstruct_from_coordinates,
       verify_basis, extend_generator_map, check_is_free_of_finite_rank,
       effective_free_infinite_module,
       EffectiveSubmodule, verify_submodule, generate_effective_submodule,
       module_kernel, module_image, factorize_module_hom,
       EffectiveQuotientModule, effective_quotient_module, induce_quotient_homomorphism,
       effective_first_isomorphism_theorem, free_generating_map, module_presentation,
       EffectiveDirectSum, external_direct_sum, direct_sum_product_pairing, direct_sum_coproduct_map,
       verify_internal_direct_sum, check_short_exact_sequence, check_right_splitting,
       check_torsion_elements,
       VALID_MODULE_MATRIX_CONVENTIONS, ring_mat_mul, ring_rowvec_mat, ring_mat_colvec, ring_mat_equal,
       ModuleMatrixRealization, matrix_realization, compose_matrix_realizations,
       ModuleEquationSolution, solve_module_equation,
       free_module_to_linear_space, extension_as_left_module, left_multiplication_hom,
       prove_module_hom_preserves_zero, prove_module_hom_preserves_neg,
       prove_module_hom_composition_scalar,
       module_kernel_scalar_closed_formula, prove_module_kernel_scalar_closed,
       module_kernel_add_closed_formula, prove_module_kernel_add_closed,
       zero_ring_hypothesis_formula, trivial_module_formula, prove_zero_ring_module_trivial,
       construct_formal_module_kernel, construct_formal_free_rank2_carrier,
       # Algebra Phase 4B: Vector Spaces, Bases, Dimension, Subspaces, Quotient Spaces & Linear Maps
       VALID_LINEAR_REP_KINDS, FaithfulLinearRepresentation,
       missing_linear_representation, unfaithful_linear_representation,
       faithful_embedding_representation, global_basis_representation, finite_support_representation,
       EffectiveVectorSpace, effective_vector_space,
       vector_zero, vector_eq, vector_iszero, vector_add, vector_neg, vector_sub, vector_scale,
       linear_combination, generating_map,
       zero_vector_space, coordinate_vector_space, polynomial_vector_space,
       matrix_vector_space, extension_vector_space, nc_algebra_vector_space,
       to_effective_linear_space,
       LinearRelationEvidence, solve_linear_relations, check_vectors_independent,
       VectorSpaceBasis, canonical_basis, basis_coordinates, reconstruct_vector,
       extract_basis, extend_basis, verify_vector_space_basis,
       steinitz_exchange_step, verify_dimension_invariance, vector_space_dimension,
       VectorSubspace, subspace_dimension, span_subspace, subspace_contains, in_span,
       is_subspace_of, subspaces_equal, sum_subspaces, intersect_subspaces,
       verify_grassmann_formula, complement_subspace, verify_direct_sum_decomposition,
       QuotientVector, QuotientVectorSpace, quotient_dimension, quotient_coset, quotient_eq,
       quotient_vector_space,
       VALID_LINEAR_MAP_QUALIFICATIONS, EffectiveLinearMap, effective_linear_map,
       linear_map_from_basis_images, linear_map_from_matrix,
       identity_linear_map, zero_linear_map, compose_linear_maps, add_linear_maps, scale_linear_map,
       linear_maps_equal, quotient_projection_map, induce_quotient_linear_map,
       linear_map_matrix, kernel_space, image_space, linear_map_rank, linear_map_nullity,
       solve_linear_map_equation, verify_rank_nullity_and_first_isomorphism,
       change_of_basis_matrix, transform_linear_map_matrix, operator_similarity_transform,
       check_operator_invariant_subspace, projection_operator, decompose_idempotent_operator,
       operator_spectrum, symbolic_generic_rank, approximate_numerical_rank,
       prove_linear_map_preserves_zero, prove_linear_map_preserves_neg,
       prove_linear_map_kernel_add_closed, prove_linear_map_kernel_scalar_closed,
       construct_formal_linear_map_kernel,
       idempotent_map_formula, idempotent_image_kernel_zero_formula, prove_idempotent_image_kernel_zero,
       binary_op_predicate_closed_formula, binary_op_intersection_closed_formula,
       prove_subspace_intersection_add_closed,
       # Algebra Phase 4C: Finitely Generated Modules over PIDs, Smith Normal Form & Rational Canonical Form
       EffectiveEuclideanDomain, effective_euclidean_domain,
       integer_effective_pid, polynomial_effective_pid,
       pid_zero, pid_one, pid_coerce, pid_iszero, pid_equal,
       pid_add, pid_sub, pid_mul, pid_neg, pid_norm,
       pid_is_unit, pid_unit_inv, pid_normalize, pid_are_associates,
       pid_divrem, DivisibilityEvidence, pid_exact_div, pid_extended_gcd, pid_lcm,
       RingMatrix, ring_matrix, ring_zero_matrix, ring_identity_matrix, ring_diag_matrix,
       ring_mat_eq, ring_mat_is_zero, ring_mat_is_identity, ring_mat_is_diagonal,
       ring_mat_mul_pid, ring_mat_vec_mul, ring_mat_add, ring_mat_sub,
       VALID_ELEM_OP_KINDS, ElementaryMatrixOperation,
       elem_row_swap, elem_col_swap, elem_row_add, elem_col_add,
       elem_row_scale, elem_col_scale, elem_row_bezout, elem_col_bezout,
       apply_elementary_op!, apply_inverse_right_to_Uinv!, apply_inverse_left_to_Vinv!,
       replay_elementary_ops, verify_unimodular_matrix,
       SmithNormalFormResult, smith_normal_form, verify_smith_normal_form,
       PIDLinearSolution, solve_pid_linear_system, verify_pid_linear_solution,
       PIDSubmodule, pid_image_submodule, pid_kernel_submodule,
       pid_submodule_contains, pid_submodule_sum, pid_submodule_intersection,
       ColumnHNFResult, column_hermite_normal_form, verify_column_hnf,
       FinitelyPresentedModule, finitely_presented_module,
       PIDModuleDecomposition, decompose_presented_module,
       to_standard_coords, from_standard_coords, presented_mod_equal,
       verify_module_decomposition,
       element_annihilator, is_torsion_element, torsion_submodule_generators, module_annihilator,
       check_induced_module_hom, crt_cyclic_isomorphism,
       OperatorPolynomialModule, operator_polynomial_module,
       operator_poly_action, eval_poly_vector_map,
       companion_matrix, cyclic_subspace,
       RationalCanonicalFormResult, rational_canonical_form,
       verify_rational_canonical_form, check_operators_similar,
       one_divides_all_formula, prove_one_divides_all,
       left_inverse_pair_formula, map_fixes_zero_formula,
       left_invertible_kernel_trivial_formula, prove_left_invertible_preserves_kernel,
       # Algebra Phase 4D: Dual Spaces, Bilinear/Sesquilinear/Quadratic Forms,
       # Inner Products, Orthogonality, Adjoints & Formal Proofs
       EffectiveLinearFunctional, EffectiveDualSpace,
       construct_dual_space, dual_basis, construct_linear_functional, reconstruct_functional,
       functional_coordinates, evaluate_functional, verify_dual_basis, verify_linear_functional,
       EffectiveDualMap, construct_dual_map, verify_dual_map, verify_dual_composition_reversal,
       DoubleDualNaturalMap, construct_double_dual_natural_map, verify_double_dual_naturality,
       SubspaceAnnihilator, construct_annihilator, verify_annihilator, verify_double_annihilator,
       PIDModuleDual, construct_pid_module_dual, evaluate_pid_functional,
       verify_pid_module_dual, pid_biduality_analysis,
       BilinearPairing, bilinear_pairing, bilinear_form, evaluate_bilinear,
       inspect_bilinear_properties, change_basis_bilinear, compute_radicals,
       left_induced_dual_map, right_induced_dual_map,
       CoefficientInvolution, identity_involution, coefficient_involution, involution_transpose,
       SesquilinearForm, sesquilinear_form, as_sesquilinear, evaluate_sesquilinear,
       inspect_sesquilinear_properties, change_basis_sesquilinear,
       QuadraticForm, quadratic_form, quadratic_form_from_bilinear, evaluate_quadratic,
       polarize_quadratic_form, recover_symmetric_bilinear,
       is_isotropic_vector, find_isotropic_vector_finite, diagonalize_symmetric_form,
       InnerProductSpace, qualify_inner_product_space,
       are_orthogonal, subspaces_orthogonal,
       left_orthogonal_complement, right_orthogonal_complement, orthogonal_complement,
       gram_schmidt_orthogonalize, orthonormalize, orthogonal_projection,
       AdjointMapResult, compute_adjoint, inspect_operator_adjoint_properties,
       compute_form_operator_spectrum,
       dual_pullback_composition_formula, prove_dual_pullback_composition,
       orthogonality_symmetry_formula, prove_orthogonality_symmetry,
       adjoint_uniqueness_formula, prove_adjoint_uniqueness,
       # Algebra Phase 5A: Tensor Products & Universal Multilinear Maps
       TENSOR_COORD_ORDER_DEFAULT, TensorComputationBudget, default_tensor_budget,
       TensorBudgetExceededError, tensor_pair_index, tensor_index_to_pair,
       TensorVerificationResult, TensorProductEvidence,
       VALID_BILINEAR_MAP_QUALIFICATIONS, BilinearModuleMap, EffectiveBilinearMap,
       bilinear_map_from_generator_values, bilinear_map_from_coordinates,
       bilinear_map_from_pairing, construct_bilinear_map,
       evaluate_bilinear_map, is_balanced_map, verify_bilinear_map,
       compose_bilinear_output, restrict_bilinear_map,
       PureTensorMap, TensorProductPresentation, EffectiveTensorProduct, TensorProduct, TensorElement,
       pure_tensor, zero_tensor, tensor_add, tensor_neg, tensor_sub, tensor_scale,
       tensor_eq, tensor_iszero, tensor_coordinates, reconstruct_tensor, tensor_from_pure_sum,
       tensor_coefficient_matrix, check_pure_tensor_decomposable,
       vector_space_tensor_product, tensor_basis_change,
       presented_module_tensor_product, verify_presented_tensor_product, tensor_product,
       TensorLinearMap, evaluate_tensor_linear_map,
       extend_bilinear_map, induce_tensor_linear_map, tensor_linear_map_from_lift,
       tensor_linear_map_to_bilinear, compare_tensor_linear_maps,
       verify_tensor_factorization, verify_tensor_universal_extension, verify_tensor_extension_uniqueness,
       PresentedModuleHom, presented_module_hom, compose_presented_homs, identity_presented_hom,
       tensor_linear_map, compose_tensor_linear_maps, is_zero_tensor_linear_map, tensor_isomorphism_inverse,
       TensorCanonicalIsomorphism, tensor_commutativity_iso, tensor_associativity_iso,
       tensor_left_unit_iso, tensor_right_unit_iso,
       tensor_left_distributivity_iso, tensor_right_distributivity_iso,
       verify_pentagon_coherence, verify_triangle_coherence, verify_hexagon_coherence,
       IteratedTensorProduct, iterated_tensor_product, pure_multitensor,
       MultilinearMap, multilinear_map_from_generator_values, evaluate_multilinear_map,
       extend_multilinear_map, reassociate_iterated_tensor,
       tensor_bilinear_form, tensor_sesquilinear_form, verify_tensor_adjoint, composite_sum_operator,
       bilinear_balance_formula, prove_bilinear_balance,
       postcompose_balance_formula, prove_postcompose_preserves_balance,
       tensor_swap_involution_formula, prove_tensor_swap_involution

end # module Algebra
