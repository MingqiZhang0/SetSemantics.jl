# JMC-GEN4C User Example 1: Exact Linear Equation Solving over Q and F_p
using Algebra

println("=== JMC-GEN4C Example 1: Exact Linear Solving (Q, F_5, Z rejection, Conditional) ===")

# 1. Exact Q system (underdetermined: x + 2y - z = 1, 2x + 4y - 2z = 2)
qdom = RationalDomain()
x = ScalarUnknown("x", qdom)
y = ScalarUnknown("y", qdom)
z = ScalarUnknown("z", qdom)
eq1 = scalar_equation("eq1", unknown_scalar_poly(x) + scalar_const(2)*unknown_scalar_poly(y) - unknown_scalar_poly(z), scalar_const(1), qdom)
eq2 = scalar_equation("eq2", scalar_const(2)*unknown_scalar_poly(x) + scalar_const(4)*unknown_scalar_poly(y) - scalar_const(2)*unknown_scalar_poly(z), scalar_const(2), qdom)
res_q = solve_equation_task(SolveTask(EquationSystem([eq1, eq2], [x, y, z], qdom)))
println("Q system status: ", res_q.status, " | rank=", res_q.solution_space.rank, " | dim=", res_q.solution_space.dimension, " | verified=", res_q.verified)
@assert res_q.status == :PARAMETRIZED_ALL_SOLUTIONS && res_q.verified

# 2. Finite field F_5 inconsistent system: 2x + y = 1, x + 3y = 4 (mod 5)
# Note: 3*(2x+y) = 6x+3y = x+3y (mod 5), but 3*1 = 3 != 4 (mod 5)
f5 = FiniteFieldPrimeDomain(5)
xf = ScalarUnknown("x", f5; scope_id="f5_incons")
yf = ScalarUnknown("y", f5; scope_id="f5_incons")
eq_f1 = scalar_equation("f1", scalar_const(2)*unknown_scalar_poly(xf) + unknown_scalar_poly(yf), scalar_const(1), f5)
eq_f2 = scalar_equation("f2", unknown_scalar_poly(xf) + scalar_const(3)*unknown_scalar_poly(yf), scalar_const(4), f5)
res_f5_incons = solve_equation_task(SolveTask(EquationSystem([eq_f1, eq_f2], [xf, yf], f5)))
println("F_5 inconsistent status: ", res_f5_incons.status, " | witness y=", res_f5_incons.inconsistency_cert.witness_y, " | verified=", res_f5_incons.verified)
@assert res_f5_incons.status == :NO_SOLUTION && res_f5_incons.verified

# 3. Finite field F_5 consistent system with free variable: 2x + y = 1, x + 3y = 3 (mod 5)
eq_f2c = scalar_equation("f2c", unknown_scalar_poly(xf) + scalar_const(3)*unknown_scalar_poly(yf), scalar_const(3), f5)
res_f5_cons = solve_equation_task(SolveTask(EquationSystem([eq_f1, eq_f2c], [xf, yf], f5)))
println("F_5 consistent status: ", res_f5_cons.status, " | dim=", res_f5_cons.solution_space.dimension, " | verified=", res_f5_cons.verified)
@assert res_f5_cons.status == :PARAMETRIZED_ALL_SOLUTIONS && res_f5_cons.solution_space.dimension == 1 && res_f5_cons.verified

# 4. Conditional scalar linear equation: α * x = β
α = ScalarParameter("alpha", ScalarPolyDomain(); display_name="α")
β = ScalarParameter("beta", ScalarPolyDomain(); display_name="β")
xc = ScalarUnknown("x", ScalarPolyDomain())
eq_c = scalar_equation("cond", param_scalar_poly(α)*unknown_scalar_poly(xc), param_scalar_poly(β), ScalarPolyDomain())
res_c = solve_equation_task(SolveTask(EquationSystem([eq_c], [xc], ScalarPolyDomain(); parameters=[α, β])))
println("Conditional αx=β status: ", res_c.status, " | branches=", length(res_c.conditional_result.branches), " | exhaustive=", res_c.conditional_result.is_exhaustive)
@assert res_c.status == :CONDITIONAL_SOLUTION && res_c.conditional_result.is_exhaustive

println("Example 1 PASSED.")
