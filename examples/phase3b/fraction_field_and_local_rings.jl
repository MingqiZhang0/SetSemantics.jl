# Algebra Phase 3B User Example 2:
# Exact Fraction Field Frac(ℤ), RationalDomain + GEN4C Bridge,
# ℤ[1/2], and Local Ring ℤ_(5) with Residue Map to 𝔽_5.

using SetSemantics
using Algebra

# 1. Exact Frac(ℤ)
FQ = construct_integer_fraction_field(; normalize_with_gcd=true)
x = frac_element(FQ, 2, 3)
y = frac_element(FQ, 5, 7)
println("2/3 + 5/7 = ", x + y)
println("(2/3)*(5/7) = ", x * y)
println("(2/3)⁻¹ = ", frac_inv(x))
@assert x + y == frac_element(FQ, 29, 21)
@assert x * y == frac_element(FQ, 10, 21)
@assert frac_inv(x) == frac_element(FQ, 3, 2)

# 2. Bridge to GEN4B RationalDomain & GEN4C exact linear solver
A = [frac_element(FQ, 2, 1) frac_element(FQ, 1, 1);
     frac_element(FQ, 1, 1) frac_element(FQ, -1, 1)]
b = [frac_element(FQ, 5, 1), frac_element(FQ, 1, 1)]
sol = solve_linear_system_over_fraction_field(FQ, A, b)
println("GEN4C solve over Frac(ℤ): ", sol.status, ", x = ", sol.solution_elements)
@assert sol.status == :UNIQUE_SOLUTION
@assert sol.solution_elements == [frac_element(FQ, 2, 1), frac_element(FQ, 1, 1)]

# 3. ℤ[1/2]: 2 is a unit, 3 is NOT a unit (exact divisibility proof)
Zhalf = construct_z_localized_at_element(2)
println("1/2 + 1/4 in ℤ[1/2] = ", zloc_element(Zhalf, 1, 2) + zloc_element(Zhalf, 1, 4))
println("Is 3 a unit in ℤ[1/2]? ", check_zloc_unit(zloc_element(Zhalf, 3, 1)).status)
@assert check_zloc_unit(zloc_element(Zhalf, 3, 1)).status == :REFUTED

# 4. Local ring ℤ_(5) with maximal ideal 5ℤ_(5) and residue map to 𝔽_5
Z5loc = construct_z_localized_at_prime(5)
u = zlocal_element(Z5loc, 1, 2)
m = zlocal_element(Z5loc, 5, 3)
println("1/2 unit in ℤ_(5)? ", is_unit_in_zlocal(u), "; residue mod 5 = ", zlocal_residue_map(u))
println("5/3 in 5ℤ_(5)? ", is_in_local_maximal_ideal(m), "; residue mod 5 = ", zlocal_residue_map(m))
@assert is_unit_in_zlocal(u) && is_in_local_maximal_ideal(m) && zlocal_residue_map(m) == 0
