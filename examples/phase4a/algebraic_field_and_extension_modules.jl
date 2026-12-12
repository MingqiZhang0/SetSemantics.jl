# Algebra Phase 4A Example — Algebraic Field K = ℚ(√2) Free Module Solving & Extension as K-Module
using Algebra

println("=== Phase 4A Example: K = ℚ(√2) Free Module Solving & Extension as ℚ-Module ===")
Q_dom = RationalDomain()
Qx = univariate_polynomial_ring(Q_dom, :x)
x = generator(Qx)
K_ext = algebraic_extension(Q_dom, x^2 - poly_const(Qx, 2 // 1); name="Q(sqrt2)")
K_ring = effective_scalar_ring(effective_coefficient_domain(K_ext))
α = extension_generator(K_ext); oK = ext_one(K_ext); zK = ext_zero(K_ext)

# 1. Free K-module K², T(x, y) = (αx + y, x + αy), solve T(v) = (1, 0) via GEN4C!
FK2 = free_left_module(K_ring, 2; name="Q(sqrt2)^2")
T = extend_generator_map(FK2, FK2, [Any[α, oK], Any[oK, α]]; verify_finite=false).hom
mr = matrix_realization(T; convention=:column_coordinate)
@assert mr.matrix == Any[α oK; oK α]
sol = solve_module_equation(T, Any[oK, zK])
@assert sol.status == :UNIQUE_SOLUTION && sol.verified && sol.particular == Any[α, -oK]
println("1. Solved T(v) = (1, 0) over ℚ(√2) via GEN4C: v = (α, -1), verified=$(sol.verified)")

# 2. L = ℚ(√2) as ℚ-module reproduces Phase 3D multiplication_matrix(1 + α) = [1 2; 1 1]!
L_mod = extension_as_left_module(K_ext)
T_a = left_multiplication_hom(L_mod, oK + α)
mr_a = matrix_realization(T_a; convention=:column_coordinate)
@assert mr_a.matrix == multiplication_matrix(oK + α).matrix
println("2. ℚ(√2) as ℚ-module reproduces multiplication_matrix(1+α) = [1 2; 1 1]: PASS")
