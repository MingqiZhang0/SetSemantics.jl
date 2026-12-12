# Algebra Phase 3C — Polynomial Arithmetic, Division, Euclidean GCD, Principal Ideals & Content

using Algebra

println("=== Phase 3C Example: Euclidean Algorithm, Bézout & Principal Ideals ===")

# 1. ℚ[x]: Extended GCD & Principal Ideal (x⁴ - 1, x³ - 1) = (x - 1)
Qx = polynomial_ring(RationalDomain(); generators=[:x])
x = generator(Qx, :x)
f = x^4 - 1
g = x^3 - 1
eg = extended_gcd(f, g)
vg = verify_gcd_evidence(eg)
println("ℚ[x] gcd(x⁴-1, x³-1) = ", eg.gcd_val, " | Bézout u=", eg.bezout_u, ", v=", eg.bezout_v, " | verified=", vg.verified)
@assert vg.verified && eg.gcd_val == x - 1

pi_ev = principalize_ideal(f, g)
vpi = verify_principal_ideal_evidence(pi_ev)
println("Principal ideal (x⁴-1, x³-1) = ", pi_ev.principal_ideal.name, " | verified=", vpi.verified)
@assert vpi.verified

# 2. Unified Euclidean Algorithm in ℤ
eg_z = extended_gcd(252, 105)
vgz = verify_gcd_evidence(eg_z)
println("ℤ gcd(252, 105) = ", eg_z.gcd_val, " = (", eg_z.bezout_u, ")*252 + (", eg_z.bezout_v, ")*105 | verified=", vgz.verified)
@assert vgz.verified && eg_z.gcd_val == 21

# 3. ℤ[x]: Content, Primitive Part, Pseudo-Division & Non-PID Counterexample (2, x)
Zx = polynomial_ring(IntegerDomain(); generators=[:x])
xz = generator(Zx, :x)
h = 6 * xz^2 + 9 * xz + 3
pp = primitive_part(h)
vpp = verify_primitive_part(pp)
println("ℤ[x] 6x²+9x+3 = ", pp.content, " * (", pp.primitive_part, ") | verified=", vpp.verified)
@assert vpp.verified && pp.content == 3 && pp.primitive_part == 2 * xz^2 + 3 * xz + 1

# Ordinary division x / (2x) is refused in ℤ[x]; pseudo-division succeeds
div_refused = poly_divrem_verified(xz, 2 * xz)
@assert div_refused.status == :UNSUPPORTED
pdiv = poly_pseudo_divrem(xz^2 + 1, 2 * xz + 1)
vpdiv = verify_pseudo_division(pdiv)
println("ℤ[x] pseudo-division (x²+1) by (2x+1): lc^", pdiv.scaling_exponent, "*f = (", pdiv.pseudo_quotient, ")*g + (", pdiv.pseudo_remainder, ") | verified=", vpdiv.verified)
@assert vpdiv.verified

cex = verify_zx_not_pid_counterexample(Zx)
println("ℤ[x] non-PID counterexample (2, x): verified=", cex.verified)
@assert cex.verified

println("=== Euclidean Algorithm & Ideals Example PASSED ===")
