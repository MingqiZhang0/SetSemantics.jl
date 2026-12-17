# Phase 4D — Example D: Quantum Operator Adjoint in Non-Orthogonal Basis & Indefinite Counterexample
using Algebra

Q = RationalDomain()
V2 = coordinate_vector_space(Q, 2; name="Q^2")

# H = [2 3; 3 -2], P = [1 1; 0 1] => A = P^{-1} H P = [-1 4; 3 1], G = P^T P = [1 1; 1 2]
A = Rational{BigInt}[-1 4; 3 1]
G = Rational{BigInt}[1 1; 1 2]
@assert A != transpose(A)  # NOT ordinary symmetric!

B_G = bilinear_form(V2, G; name="G_nonorth")
T_H = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), A; name="H_nonorth")
spec_H = compute_form_operator_spectrum(T_H, B_G)
@assert spec_H.operator_properties.is_self_adjoint
@assert spec_H.used_positive_definite_gram
evals_H = sort(real.(spec_H.spectrum.numeric_eigenvalues))
@assert isapprox(evals_H[1], -sqrt(13.0); atol=1e-9)
@assert isapprox(evals_H[2],  sqrt(13.0); atol=1e-9)

# Indefinite counterexample: A_ind = [0 1; -1 0], G_ind = [1 0; 0 -1] => eigenvalues ±i
B_ind = bilinear_form(V2, Rational{BigInt}[1 0; 0 -1]; name="G_ind")
T_ind = linear_map_from_matrix(V2, V2, canonical_basis(V2), canonical_basis(V2), Rational{BigInt}[0 1; -1 0]; name="A_ind")
spec_ind = compute_form_operator_spectrum(T_ind, B_ind)
@assert spec_ind.operator_properties.is_self_adjoint
@assert !spec_ind.used_positive_definite_gram
@assert any(λ -> abs(imag(λ)) > 0.5, spec_ind.spectrum.numeric_eigenvalues)

println("Example D PASS: non-orthogonal H spec=$(round.(evals_H; digits=6)), indefinite counterexample non-real spec verified")
