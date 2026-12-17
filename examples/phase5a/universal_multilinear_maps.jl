# Phase 5A Experiment E: Universal Multilinear Maps & Iterated Tensor Products
using Algebra

println("=== Phase 5A Experiment E: Universal Multilinear Maps ===")
Q = RationalDomain()
V1 = coordinate_vector_space(Q, 2; name="Q^2_1")
V2 = coordinate_vector_space(Q, 3; name="Q^3")
V3 = coordinate_vector_space(Q, 2; name="Q^2_3")
P  = coordinate_vector_space(Q, 2; name="Q^2_P")
BP = canonical_basis(P)

T_L = iterated_tensor_product([V1, V2, V3]; parenthesization=:left_associated)
T_R = iterated_tensor_product([V1, V2, V3]; parenthesization=:right_associated)
@assert T_L.num_generators == 12
@assert reassociate_iterated_tensor(T_L, T_R).verified
println("Constructed V1 ⊗ V2 ⊗ V3 (dim 12) and verified left/right reassociation.")

ml = multilinear_map_from_generator_values([V1, V2, V3], P,
    (i, j, k) -> reconstruct_vector(BP, Any[Rational{BigInt}(i * j), Rational{BigInt}(j + k)]))
ml_bar = extend_multilinear_map(T_L, ml)
e2 = canonical_basis(V1).vectors[2]
f3 = canonical_basis(V2).vectors[3]
g1 = canonical_basis(V3).vectors[1]
@assert vector_eq(P, ml_bar(pure_multitensor(T_L, [e2, f3, g1])), ml(e2, f3, g1)) == :EQUAL
println("Verified trilinear universal extension on pure tensors.")

# 4-factor iterated tensor product
T4 = iterated_tensor_product([V1, V1, V1, V1])
@assert T4.num_generators == 16
println("Verified 4-factor iterated tensor product (dim 16).")

# Resource budget guard
budget_hit = let hit = false
    try
        iterated_tensor_product([V1, V2, V3]; budget=default_tensor_budget(max_generators=8))
    catch e
        hit = (e isa TensorBudgetExceededError)
    end
    hit
end
@assert budget_hit
println("Verified safe budget rejection when max_generators exceeded.")
println("Experiment E: PASS")
