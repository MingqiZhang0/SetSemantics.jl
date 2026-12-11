# JMC-GEN4D User Example 4: Post-Freeze Unknown User Algebra (yx = xy + 2x)
# Demonstrates: zero domain-specific spectral code; user defines yx = xy + 2x,
# L(z) = [y, z] on span{1, x, x^2, x^3} -> automatic diag(0, 2, 4, 6) ->
# exact & numerical spectrum -> eigen-operator backflow into original algebra.

using Algebra

println("=== GEN4D Example 4: Post-Freeze User Algebra (yx = xy + 2x) ===")
rdom = RationalDomain()

gx, gy = nc_generator("x"), nc_generator("y")
px, py, p1 = gnc_gen(rdom, gx), gnc_gen(rdom, gy), gnc_one(rdom)
rel = nc_relation_eq("yx", "yx=xy+2x", py * px, px * py + gnc_smul(Rational{BigInt}(2), px))
pres = presented_nc_algebra("affine2", "AffineLie2", rdom, [gx, gy], [rel])
comp = complete_rewrite_system(build_rewrite_system(pres, DegLexOrder([gx, gy])))

V_poly = effective_nc_linear_space("PolyDeg3", [p1, px, px^2, px^3], comp.system;
    cert=comp.certificate, labels=["1", "x", "x^2", "x^3"])
L_ad = commutator_linear_operator("ad_y", V_poly, py; side=:left)
real_ad = matrix_realization(L_ad; convention=:column_coordinate)
println("Closure status: ", real_ad.status, ", matrix:")
display(real_ad.matrix)
println()

spec = compute_spectrum(real_ad)
println("Selected strategy: ", spec.strategy_name)
println("Exact rational eigenvalues: ", spec.exact_rational_eigenvalues)
println("Numerical eigenvalues: ", spec.numeric_eigenvalues)

# Backflow: reconstruct eigen-operator for λ = 4 and verify [y, v] == 4 v in algebra!
v_alg = reconstruct_eigenoperator(real_ad, spec.exact_eigenspaces[Rational{BigInt}(4)].basis_vectors[1])
lhs = normal_form(comp.system, nc_commutator(py, v_alg); cert=comp.certificate).polynomial
rhs = normal_form(comp.system, gnc_smul(Rational{BigInt}(4), v_alg); cert=comp.certificate).polynomial
println("Backflow verified ([y, v_4] == 4 v_4 in algebra): ", lhs == rhs)
