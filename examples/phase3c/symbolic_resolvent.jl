# Algebra Phase 3C — Rational Function Fields, Exact Symbolic Resolvent & GEN4D Spectral Bridge

using Algebra

println("=== Phase 3C Example: Symbolic Resolvent & Spectral Bridge ===")

# 1. Exact symbolic Resolvent G(z) = (zI - H)⁻¹ for H = [2 1; 1 3] over ℚ(z)
H = [2 1; 1 3]
res = compute_resolvent(H, RationalDomain(); var=:z)
chk = verify_resolvent(res)
println("Resolvent G(z) status=", res.status, " | verified=", chk.verified)
println("  G(z)[1,1] = ", res.resolvent[1, 1])
println("  G(z)[1,2] = ", res.resolvent[1, 2])
println("  G(z)[2,1] = ", res.resolvent[2, 1])
println("  G(z)[2,2] = ", res.resolvent[2, 2])
println("  Pivot non-zero conditions: ", res.pivot_nonzero_conditions)
@assert chk.verified

# Verify agreement with GEN4D characteristic_polynomial χ_H(z) = z² - 5z + 5
cp = characteristic_polynomial(H, RationalDomain(); var="z")
Pz = res.field.poly_ring
chi_H = from_exact_univariate_poly(Pz, cp.polynomial)
z = generator(Pz, :z)
@assert chi_H == z^2 - 5*z + 5
@assert res.resolvent[1, 1].den == chi_H
println("Agreement with GEN4D χ_H(z) = ", chi_H, " verified!")

# 2. Parametric Hamiltonian H(t) = [t 1; 1 -t] -> G(z, t) = (zI - H(t))⁻¹ over ℚ(z, t)
Pzt = polynomial_ring(RationalDomain(); generators=[:z, :t])
zm = generator(Pzt, :z)
tm = generator(Pzt, :t)
Fzt = fraction_field(Pzt)
M_zt = [zm - tm  mv_const(Pzt, -1);
        mv_const(Pzt, -1)  zm + tm]
res_zt = compute_parametric_resolvent(Fzt, M_zt)
chk_zt = verify_resolvent(res_zt)
println("Parametric Resolvent G(z, t) status=", res_zt.status, " | verified=", chk_zt.verified)
println("  G(z, t)[1,1] = ", res_zt.resolvent[1, 1])
println("  G(z, t)[1,2] = ", res_zt.resolvent[1, 2])
@assert chk_zt.verified
# Verify exact equality with (z + t)/(z² - t² - 1)
expected_11 = rational_function(Fzt, zm + tm, zm^2 - tm^2 - 1)
@assert res_zt.resolvent[1, 1] == expected_11

# 3. GEN4D Spectral Bridge: characteristic polynomial factorization & Phase 3D extension detection
H_ext = [0 13; 1 0]   # χ(λ) = λ² - 13, irreducible over ℚ -> needs ℚ(√13)
spec = analyze_characteristic_polynomial(H_ext, RationalDomain(); var=:λ)
println("Spectral analysis of [0 13; 1 0]: χ = ", spec.charpoly,
        " | quadratic extensions: ", [(q.radicand, q.roots) for q in spec.quadratic_extensions])
@assert spec.factorization_verified
@assert length(spec.quadratic_extensions) == 1
@assert spec.quadratic_extensions[1].radicand == 13

# Minimal polynomial divides characteristic polynomial (I_3: m = λ-1, χ = (λ-1)³)
mdiv = verify_minpoly_divides_charpoly([1 0 0; 0 1 0; 0 0 1], RationalDomain(); var=:λ)
println("I_3 minpoly=", mdiv.minpoly, " | charpoly=", mdiv.charpoly, " | quotient=", mdiv.quotient, " | verified=", mdiv.verified)
@assert mdiv.verified

println("=== Symbolic Resolvent & Spectral Bridge Example PASSED ===")
