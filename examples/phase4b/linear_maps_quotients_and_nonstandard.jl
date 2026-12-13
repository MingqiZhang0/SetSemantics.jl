# Algebra Phase 4B — Non-Square Linear Maps, Quotients, Basis Changes & Non-Standard Spaces
using Algebra

Q = RationalDomain()
qvec(xs...) = Any[Rational{BigInt}(x) for x in xs]

# 1. Non-square rank-deficient T : Q^4 -> Q^3
V4 = coordinate_vector_space(Q, 4; name="Q^4")
V3 = coordinate_vector_space(Q, 3; name="Q^3")
A = Rational{BigInt}[1 2 0 1; 0 1 1 1; 1 3 1 2]
T = linear_map_from_matrix(V4, V3, canonical_basis(V4), canonical_basis(V3), A; name="T_4x3")
rn = verify_rank_nullity_and_first_isomorphism(T)
@assert rn.verified && rn.rank == 2 && rn.nullity == 2

# 2. Polynomial derivative on P_2(Q)
P2 = polynomial_vector_space(Q; maximum_degree=2)
D_op = effective_linear_map(P2, P2, p -> poly_derivative(p); name="D", qualification=:algebraic_derivation)
@assert linear_map_matrix(D_op).matrix == Rational{BigInt}[0 1 0; 0 0 2; 0 0 0]
@assert subspace_dimension(kernel_space(D_op)) == 1

# 3. Field extension Q(sqrt(2))
PR = univariate_polynomial_ring(Q, :α)
L = algebraic_extension(Q, generator(PR)^2 - poly_const(PR, Rational{BigInt}(2)); name="Q(sqrt2)", generator_name=:α)
VL = extension_vector_space(L)
α = extension_generator(L)
T_mul = effective_linear_map(VL, VL, v -> (ext_one(L) + α) * v; name="T_(1+α)", qualification=:algebraic_derivation)
@assert linear_map_matrix(T_mul).matrix == Rational{BigInt}[1 2; 1 1]
println("Linear maps, quotients & non-standard spaces example PASSED!")
