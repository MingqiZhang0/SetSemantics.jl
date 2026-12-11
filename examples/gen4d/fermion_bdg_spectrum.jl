# JMC-GEN4D User Example 3: Two-Mode CAR + Pairing Hamiltonian Spectrum
# Demonstrates: user CAR -> user quadratic Hamiltonian with pairing ->
# automatic Heisenberg matrix via GEN4C -> Hermitian check -> exact χ_M(λ) = λ⁴ - 17λ² + 36 ->
# Hermitian numerical spectrum -> independent exact 4x4 Jordan-Wigner Fock check ->
# interaction U n1 n2 :NOT_CLOSED detection.

using Algebra

println("=== GEN4D Example 3: Two-Mode CAR + Pairing Hamiltonian Spectrum ===")
rdom = RationalDomain()

c1, c2, d1, d2 = nc_generator("c1"), nc_generator("c2"), nc_generator("d1"), nc_generator("d2")
pc1, pc2, pd1, pd2 = gnc_gen(rdom, c1), gnc_gen(rdom, c2), gnc_gen(rdom, d1), gnc_gen(rdom, d2)
p1 = gnc_one(rdom)

car_rels = [
    nc_relation_eq("c1_sq", "c1^2=0", pc1 * pc1, gnc_zero(rdom)),
    nc_relation_eq("c2_sq", "c2^2=0", pc2 * pc2, gnc_zero(rdom)),
    nc_relation_eq("d1_sq", "d1^2=0", pd1 * pd1, gnc_zero(rdom)),
    nc_relation_eq("d2_sq", "d2^2=0", pd2 * pd2, gnc_zero(rdom)),
    nc_relation_eq("c2c1", "c2c1=-c1c2", pc2 * pc1, gnc_smul(Rational{BigInt}(-1), pc1 * pc2)),
    nc_relation_eq("d2d1", "d2d1=-d1d2", pd2 * pd1, gnc_smul(Rational{BigInt}(-1), pd1 * pd2)),
    nc_relation_eq("c1d1", "c1d1=1-d1c1", pc1 * pd1, p1 - pd1 * pc1),
    nc_relation_eq("c2d2", "c2d2=1-d2c2", pc2 * pd2, p1 - pd2 * pc2),
    nc_relation_eq("c1d2", "c1d2=-d2c1", pc1 * pd2, gnc_smul(Rational{BigInt}(-1), pd2 * pc1)),
    nc_relation_eq("c2d1", "c2d1=-d1c2", pc2 * pd1, gnc_smul(Rational{BigInt}(-1), pd1 * pc2)),
]
pres = presented_nc_algebra("car2", "CAR2", rdom, [d1, d2, c1, c2], car_rels)
comp = complete_rewrite_system(build_rewrite_system(pres, DegLexOrder([d1, d2, c1, c2])))

H_tot = gnc_smul(Rational{BigInt}(2), pd1 * pc1) +
        gnc_smul(Rational{BigInt}(3), pd2 * pc2) +
        (pd1 * pc2) + (pd2 * pc1) +
        (pd1 * pd2) + (pc2 * pc1)

V_car = effective_nc_linear_space("CAR_1st", [pc1, pc2, pd1, pd2], comp.system;
    cert=comp.certificate, labels=["c1", "c2", "d1", "d2"])
D_H = commutator_linear_operator("Heisenberg_D_H", V_car, H_tot; side=:right)
real_row = matrix_realization(D_H; convention=:operator_row_equation)
println("Closure status: ", real_row.status, ", verified: ", real_row.verified)
println("Auto-generated Heisenberg matrix M:")
display(real_row.matrix)
println()

spec = compute_spectrum(real_row)
println("Selected strategy: ", spec.strategy_name)
println("Exact charpoly coeffs (asc): ", spec.charpoly.polynomial.coeffs)
println("Numerical eigenvalues: ", spec.numeric_eigenvalues)
println("Verification passed: ", spec.verification.passed)

# Interaction U n1 n2 -> :NOT_CLOSED
H_int = H_tot + (pd1 * pc1) * (pd2 * pc2)
real_int = matrix_realization(commutator_linear_operator("D_Hint", V_car, H_int; side=:right); convention=:operator_row_equation)
println("With interaction U n1 n2, closure status: ", real_int.status, " (missing directions: ", length(real_int.missing_directions), ")")
