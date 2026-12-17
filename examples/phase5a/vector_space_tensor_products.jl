# Phase 5A Experiment A: Finite-Dimensional Vector Space Tensor Products & Non-Pure Tensors
using Algebra

println("=== Phase 5A Experiment A: Vector Space Tensor Products ===")
Q = RationalDomain()
V = coordinate_vector_space(Q, 2; name="Q^2")
W = coordinate_vector_space(Q, 3; name="Q^3")
T = vector_space_tensor_product(V, W)
@assert vector_space_dimension(T.space).dimension == 6
println("Constructed V ⊗ W = $(T.name), dim = $(vector_space_dimension(T.space).dimension)")

BV, BW = canonical_basis(V), canonical_basis(W)
e1, e2 = BV.vectors[1], BV.vectors[2]
f1, f2, f3 = BW.vectors[1], BW.vectors[2], BW.vectors[3]

# Bilinearity & balance
@assert tensor_eq(pure_tensor(T, vector_zero(V), f1), zero_tensor(T))
@assert tensor_eq(pure_tensor(T, e1, vector_zero(W)), zero_tensor(T))
@assert tensor_eq(pure_tensor(T, vector_scale(V, Rational{BigInt}(5), e1), f2),
                  pure_tensor(T, e1, vector_scale(W, Rational{BigInt}(5), f2)))

# Non-pure tensor t = e1⊗f1 + e2⊗f2 (rank 2)
t_ent = tensor_add(pure_tensor(T, e1, f1), pure_tensor(T, e2, f2))
dec = check_pure_tensor_decomposable(t_ent)
@assert dec.status == :VERIFIED && dec.is_pure == false && dec.rank == 2
println("Verified t = e1⊗f1 + e2⊗f2 has rank $(dec.rank) (not a single pure tensor).")

# Non-standard basis change (P ⊗ Q)
BV2 = extract_basis(V, Any[vector_add(V, e1, e2), e2]; labels=["u1", "u2"]).basis
BW2 = extract_basis(W, Any[vector_add(W, f1, f2), f2, f3]; labels=["w1", "w2", "w3"]).basis
bc = tensor_basis_change(T, BV2, BW2)
@assert size(bc.transition_matrix) == (6, 6)
println("Verified non-standard tensor basis change P ⊗ Q (6×6).")

# Zero space & unit space
Z0 = zero_vector_space(Q; name="0")
@assert vector_space_dimension(vector_space_tensor_product(Z0, W).space).dimension == 0
@assert tensor_left_unit_iso(V).verified && tensor_right_unit_iso(V).verified
println("Experiment A: PASS")
