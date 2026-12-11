# JMC-GEN4D User Example 2: Symmetry Block Decomposition & Non-Orthogonal Basis
# Demonstrates: scrambled commuting symmetry H' = Q⁻¹HQ, S' = Q⁻¹SQ ->
# automatic invariant subspace block decomposition -> block spectrum ->
# plus non-orthogonal basis G-self-adjoint & generalized Hermitian spectrum.

using Algebra

println("=== GEN4D Example 2: Symmetry Block Decomposition & Non-Orthogonal Basis ===")
rdom = RationalDomain()

S = Rational{BigInt}[1 0 0 0; 0 1 0 0; 0 0 -1 0; 0 0 0 -1]
H = Rational{BigInt}[2 1 0 0; 1 3 0 0; 0 0 4 2; 0 0 2 1]
Q = Rational{BigInt}[1 1 0 0; 0 1 1 0; 0 0 1 1; 0 0 0 1]
Q_inv = exact_matrix_inverse(rdom, Q).inverse
H_prime = Q_inv * H * Q
S_prime = Q_inv * S * Q

dec = symmetry_invariant_decomposition(H_prime, S_prime, rdom)
println("Symmetry decomposition status: ", dec.status)
println("Blocks found: ", length(dec.blocks), ", off-block zero: ", dec.off_block_zero, ", χ_H = ∏ χ_block: ", dec.charpoly_product_verified)

spec = compute_spectrum(H_prime; domain=rdom, symmetry=S_prime)
println("Selected strategy: ", spec.strategy_name)
println("Symmetry labels: ", spec.symmetry_labels)
println("Eigenvalues: ", real.(spec.numeric_eigenvalues))
println("Verification passed: ", spec.verification.passed)

# Non-orthogonal basis: A' = [1 -1; 0 2], G = [1 1; 1 2]
A_no = Rational{BigInt}[1 -1; 0 2]
G_no = Rational{BigInt}[1 1; 1 2]
ip = inner_product_realization("NonOrtho", G_no; domain=rdom)
spec_no = compute_spectrum(A_no; domain=rdom, gram=ip)
println("Non-orthogonal basis strategy: ", spec_no.strategy_name)
println("Non-orthogonal eigenvalues: ", spec_no.numeric_eigenvalues)
println("Verification passed: ", spec_no.verification.passed)
