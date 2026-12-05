module Algebra

using SetSemantics

include("proof_helpers.jl")
include("operations.jl")
include("axioms.jl")
include("structures.jl")
include("morphisms.jl")
include("theorems/identity_uniqueness.jl")
include("theorems/inverse_uniqueness.jl")
include("theorems/cancellation.jl")
include("theorems/homomorphism_theorems.jl")

export AlgebraicCarrier, ProductPresentation, BinaryOperation,
       algebraic_carrier, binary_operation,
       product_existence_formula, product_uniqueness_formula,
       associativity_formula, left_identity_formula, right_identity_formula,
       left_inverse_formula, right_inverse_formula,
       multiplication_preservation_formula,
       AlgebraicEvidence, Magma, Semigroup, Monoid, Group,
       magma, semigroup, declare_semigroup, monoid, declare_monoid,
       group, declare_group,
       forget_to_magma, forget_to_semigroup, forget_to_monoid,
       algebra_carrier, operation,
       GroupHomomorphism, group_homomorphism, declare_group_homomorphism,
       identity_uniqueness_formula, prove_identity_uniqueness,
       inverse_uniqueness_formula, prove_inverse_uniqueness,
       left_cancellation_formula, prove_left_cancellation,
       homomorphism_preserves_identity_formula, prove_homomorphism_preserves_identity

end # module Algebra
