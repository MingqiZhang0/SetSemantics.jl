# Phase 5A Post-Freeze Experiment H: Custom Multilinear & Hermitian Tensor Model over F_25
# Written AFTER src/ freeze — 0 production bytes modified.
using Algebra

println("=== Phase 5A Post-Freeze Experiment H: Custom F_25 Multilinear & Hermitian Model ===")
F5 = FiniteFieldPrimeDomain(5)
P_F5 = univariate_polynomial_ring(F5, :w)
f_irr = univariate_poly(P_F5, [3, 0, 1]) # w^2 - 2 irreducible over F_5
ext_F25 = algebraic_extension(F5, f_irr; name="F25_postfreeze_5a_H")
F25 = AlgebraicExtensionDomain(ext_F25)

f25_elts = [ext_element(ext_F25, [a, b]) for a in 0:4 for b in 0:4]
pow5(x) = begin
    x2 = coeff_mul(F25, x, x)
    x4 = coeff_mul(F25, x2, x2)
    coeff_mul(F25, x4, x)
end
σ = coefficient_involution(F25, pow5; name="Frob_5", elements=f25_elts)
@assert σ.status == :VERIFIED_EXHAUSTIVE && !σ.is_identity

V = coordinate_vector_space(F25, 2; name="F25^2_V")
W = coordinate_vector_space(F25, 2; name="F25^2_W")
U = coordinate_vector_space(F25, 2; name="F25^2_U")
P = coordinate_vector_space(F25, 2; name="F25^2_P")

BV0, BW0 = canonical_basis(V), canonical_basis(W)
ω = ext_element(ext_F25, [0, 1])
z0 = ext_zero(ext_F25)
o1 = ext_one(ext_F25)

BV_ns = extract_basis(V, Any[vector_add(V, BV0.vectors[1], vector_scale(V, ω, BV0.vectors[2])), BV0.vectors[2]]; labels=["v1", "v2"]).basis
BW_ns = extract_basis(W, Any[vector_add(W, BW0.vectors[1], BW0.vectors[2]), vector_scale(W, ω, BW0.vectors[2])]; labels=["w1", "w2"]).basis

T = vector_space_tensor_product(V, W; left_basis=BV_ns, right_basis=BW_ns, name="V⊗W_ns")
@assert vector_space_dimension(T.space).dimension == 4

# Trilinear universal extension over F_25
T3 = iterated_tensor_product([V, W, U])
BP = canonical_basis(P)
ml = multilinear_map_from_generator_values([V, W, U], P,
    (i, j, k) -> reconstruct_vector(BP, Any[coeff_from_int(F25, i + j), coeff_mul(F25, ω, coeff_from_int(F25, k))]))
ml_bar = extend_multilinear_map(T3, ml)
@assert vector_eq(P, ml_bar(pure_multitensor(T3, [BV0.vectors[1], BW0.vectors[2], canonical_basis(U).vectors[1]])),
                  ml(BV0.vectors[1], BW0.vectors[2], canonical_basis(U).vectors[1])) == :EQUAL
println("Verified trilinear universal extension over F_25 (dim 8 -> 2).")

# Hermitian sesquilinear forms over F_25 with Frobenius involution
G_V = Any[o1 ω; σ(ω) coeff_from_int(F25, 2)]
G_W = Any[o1 z0; z0 coeff_from_int(F25, 3)]
h_V = sesquilinear_form(V, G_V, σ; basis=BV_ns, name="h_V")
h_W = sesquilinear_form(W, G_W, σ; basis=BW_ns, name="h_W")
@assert inspect_sesquilinear_properties(h_V).is_hermitian
@assert inspect_sesquilinear_properties(h_W).is_hermitian

h_T = tensor_sesquilinear_form(h_V, h_W; tensor_space=T)
@assert inspect_sesquilinear_properties(h_T).is_hermitian
println("Verified tensor Hermitian form h_V ⊗ h_W over F_25 (Frobenius involution).")

# Non-trivial tensor induced operator & adjoint identity (A ⊗ B)† = A† ⊗ B†
A_op = linear_map_from_matrix(V, V, BV0, BV0, Any[o1 ω; z0 o1]; name="A_F25")
B_op = linear_map_from_matrix(W, W, BW0, BW0, Any[coeff_from_int(F25, 2) o1; o1 coeff_from_int(F25, 4)]; name="B_F25")
adj_res = verify_tensor_adjoint(A_op, B_op, h_V, h_W; tensor_space=T)
@assert adj_res.verified
println("Verified (A ⊗ B)† = A† ⊗ B† over F_25 with non-standard bases and Frobenius involution.")
println("Experiment H: PASS")
