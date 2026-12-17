# Phase 4D — Example A: Finite-Dimensional Dual Space, Dual Map, Double Dual & Annihilator
using Algebra

Q = RationalDomain()
V3 = coordinate_vector_space(Q, 3; name="Q^3")
V2 = coordinate_vector_space(Q, 2; name="Q^2")

# Non-standard basis of Q^3
b1 = Rational{BigInt}[1, 1, 0]
b2 = Rational{BigInt}[0, 1, 1]
b3 = Rational{BigInt}[1, 0, 1]
B = extract_basis(V3, Any[b1, b2, b3]; scope=:full_space).basis

V3s = construct_dual_space(V3; basis=B)
V2s = construct_dual_space(V2)
@assert V3s.verified && verify_dual_basis(V3s).passed

# Rectangular linear map T : Q^3 -> Q^2 and S : Q^2 -> Q^2
T = linear_map_from_matrix(V3, V2, B, canonical_basis(V2), Rational{BigInt}[1 2 -1; 0 3 1]; name="T")
S = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), Rational{BigInt}[2 1; -1 4]; name="S")
T_star = construct_dual_map(T, V3s, V2s)
@assert T_star.verified && verify_dual_map(T_star).passed
@assert verify_dual_composition_reversal(S, T, V3s, V2s, V2s).passed

# Double dual natural isomorphism & naturality
J3 = construct_double_dual_natural_map(V3; Vstar=V3s)
J2 = construct_double_dual_natural_map(V2; Vstar=V2s)
@assert J3.is_isomorphism && J2.is_isomorphism
@assert verify_double_dual_naturality(T, J3, J2).passed

# 2D subspace annihilator & double annihilator
U = span_subspace(V3, Any[b1, b2]; name="U_2D")
ann = construct_annihilator(U, V3s)
@assert ann.verified && ann.dim_annihilator == 1
@assert verify_double_annihilator(U, J3).passed

println("Example A PASS: dim(V3*)=$(length(dual_basis(V3s))), dim(U^0)=$(ann.dim_annihilator), naturality=true")
