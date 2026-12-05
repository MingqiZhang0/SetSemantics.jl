module Algebra

using SetSemantics

include("proof_helpers.jl")
include("operations.jl")
include("axioms.jl")
include("universal_operations.jl")
include("algebraic_terms.jl")
include("structures.jl")
include("morphisms.jl")
include("subgroups.jl")
include("theorems/identity_uniqueness.jl")
include("theorems/inverse_uniqueness.jl")
include("theorems/cancellation.jl")
include("theorems/group_properties.jl")
include("theorems/homomorphism_theorems.jl")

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
       prove_homomorphism_composition, declare_identity_homomorphism

end # module Algebra
