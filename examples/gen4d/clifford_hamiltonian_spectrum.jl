# JMC-GEN4D User Example 1: Clifford Hamiltonian Spectrum (H = 2A + 3B)
# Demonstrates: algebraic relation -> H^2 = 13I -> annihilator constraint ->
# exact characteristic & minimal polynomials -> ℚ(√13) exact eigenvector ->
# property-driven Hermitian numerical spectrum & verification.

using Algebra

println("=== GEN4D Example 1: Clifford Hamiltonian H = 2A + 3B ===")
rdom = RationalDomain()

gA, gB = nc_generator("A"), nc_generator("B")
pA, pB, p1 = gnc_gen(rdom, gA), gnc_gen(rdom, gB), gnc_one(rdom)
rels = [
    nc_relation_eq("A2", "A^2 = 1", pA * pA, p1),
    nc_relation_eq("B2", "B^2 = 1", pB * pB, p1),
    nc_relation_eq("AB", "BA = -AB", pB * pA, gnc_smul(Rational{BigInt}(-1), pA * pB)),
]
pres = presented_nc_algebra("clifford2", "Clifford2", rdom, [gA, gB], rels)
comp = complete_rewrite_system(build_rewrite_system(pres, DegLexOrder([gA, gB])))
println("Confluence status: ", comp.status)

H_nc = gnc_smul(Rational{BigInt}(2), pA) + gnc_smul(Rational{BigInt}(3), pB)
H2_nf = normal_form(comp.system, H_nc * H_nc; cert=comp.certificate)
println("Normal form of H^2: ", H2_nf.polynomial)

ann = annihilator_spectral_constraints(exact_univariate_poly(rdom, [-13, 0, 1]); source="H^2 = 13I")
println("Annihilator constraint: ", ann.note)

H_mat = Rational{BigInt}[2 3; 3 -2]
spec = compute_spectrum(H_mat; domain=rdom)
println("Selected strategy: ", spec.strategy_name)
println("Exact charpoly coeffs (asc): ", spec.charpoly.polynomial.coeffs)
println("Exact minpoly  coeffs (asc): ", spec.minpoly.polynomial.coeffs)
println("Numerical eigenvalues: ", spec.numeric_eigenvalues)
println("Verification passed: ", spec.verification.passed, " (max scaled residual = ", spec.verification.max_scaled_residual, ")")

# Exact eigenvector in ℚ(√13): v = (3, √13 - 2)ᵀ
λp = QuadraticFieldElement(0, 1, 13)
v1, v2 = QuadraticFieldElement(3, 0, 13), QuadraticFieldElement(-2, 1, 13)
ok_exact = (QuadraticFieldElement(2, 0, 13) * v1 + QuadraticFieldElement(3, 0, 13) * v2 == λp * v1) &&
           (QuadraticFieldElement(3, 0, 13) * v1 + QuadraticFieldElement(-2, 0, 13) * v2 == λp * v2)
println("Exact ℚ(√13) eigenvector Hv = √13 v verified: ", ok_exact)
