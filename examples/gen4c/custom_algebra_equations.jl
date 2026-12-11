# JMC-GEN4C User Example 3: Post-Freeze Generativity Test (Custom Unknown Algebra)
# User defines a brand-new algebra: generators x, y with relation y*x = x*y + x.
# Zero modifications to production solver!
using Algebra

println("=== JMC-GEN4C Example 3: Custom User Algebra (yx = xy + x) ===")

dom = RationalDomain()
xg = nc_generator("x"; algebra_id="custom_affine_lie")
yg = nc_generator("y"; algebra_id="custom_affine_lie")
Ip = gnc_one(dom)
xp = gnc_gen(dom, xg)
yp = gnc_gen(dom, yg)

rel = nc_relation_eq("yx_rule", "yx = xy + x", yp * xp, xp * yp + xp)
pres = presented_nc_algebra("custom_affine_lie", "U(aff_1)", dom, [xg, yg], [rel])
ord = DegLexOrder([xg, yg]) # x < y so yx > xy > x
sys = build_rewrite_system(pres, ord)
comp = complete_rewrite_system(sys)
@assert comp.status == :COMPLETE && comp.certificate.is_confluent
cert = comp.certificate

# Ansatz X = a*I + b*x + c*y + d*x*y
X = linear_ansatz(comp.system, [Ip, xp, yp, xp * yp], ["a", "b", "c", "d"];
    name="X", basis_status=:certified_subspace_basis,
    scope_description="span{I, x, y, xy} in U(aff_1)")

eq = nc_equation("comm_Xx", nc_commutator(X.expr, lift_nc_poly_to_scalar_poly(xp)),
    gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
res = solve_equation_task(SolveTask(EquationSystem([eq], X.unknowns, dom); ansatz=X))

println("[X, x] = 0 status: ", res.status, " | dim=", res.solution_space.dimension, " | verified=", res.verified)
println("Basis solutions: ", res.ansatz_solution.basis_polys)
println("Completeness scope: ", res.completeness_scope)

@assert res.status == :PARAMETRIZED_ALL_SOLUTIONS
@assert res.solution_space.dimension == 2
@assert res.verified
# Expected: c = 0, d = 0 => X = a*I + b*x
@assert res.solution_space.nullspace_basis == [
    Rational{BigInt}[1, 0, 0, 0],
    Rational{BigInt}[0, 1, 0, 0],
]

println("Example 3 PASSED.")
