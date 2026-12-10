# GEN4B Example 1: User-Defined Unknown Algebra & Critical-Pair Completion
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4b/custom_presented_algebra.jl

using Algebra

println("=== GEN4B Example 1: User-Defined Unknown Algebra & Completion ===")
Q = RationalDomain()

# Part A: Critical-pair completion (xy = z, yz = w)
gx = nc_generator("x"; algebra_id="ex1_comp")
gy = nc_generator("y"; algebra_id="ex1_comp")
gz = nc_generator("z"; algebra_id="ex1_comp")
gw = nc_generator("w"; algebra_id="ex1_comp")
x = gnc_gen(Q, gx); y = gnc_gen(Q, gy); z = gnc_gen(Q, gz); w = gnc_gen(Q, gw)

ord = DegLexOrder([gw, gz, gy, gx])
pres = presented_nc_algebra("ex1_comp", "OverlapDemo", Q, [gw, gz, gy, gx], [
    nc_relation_eq("r1", "xy=z", x * y, z),
    nc_relation_eq("r2", "yz=w", y * z, w),
])
sys = build_rewrite_system(pres, ord)
println("Before completion: confluent = ", check_confluence(sys).is_confluent)
println("  decide(z^2 == x*w) without confluence: ", decide_nc_equality(sys, z * z, x * w).decision)

comp = complete_rewrite_system(sys; max_new_rules=10)
println("After completion: status = ", comp.status, ", derived rules = ", length(comp.derived_relations))
eq_res = decide_nc_equality(comp.system, z * z, x * w; cert=comp.certificate)
println("  decide(z^2 == x*w) with certificate: ", eq_res.decision, " (trace verified: ", eq_res.trace_verified, ")")
@assert comp.status == :COMPLETE && eq_res.decision == :EQUAL

# Part B: Post-freeze user unknown algebra (x^2 = x, y^2 = 0, yx = xy + y)
ux = nc_generator("x"; algebra_id="ex1_unknown")
uy = nc_generator("y"; algebra_id="ex1_unknown")
X = gnc_gen(Q, ux); Y = gnc_gen(Q, uy)
pres_u = presented_nc_algebra("ex1_unknown", "UserUnknownAlg", Q, [ux, uy], [
    nc_relation_eq("u1", "x2=x", X^2, X),
    nc_relation_eq("u2", "y2=0", Y^2, gnc_zero(Q)),
    nc_relation_eq("u3", "yx=xy+y", Y * X, X * Y + Y),
])
comp_u = complete_rewrite_system(build_rewrite_system(pres_u, DegLexOrder([ux, uy])); max_new_rules=10)
println("Unknown algebra completion: ", comp_u.status, ", basis size = ", length(enumerate_irreducible_words(comp_u.system, 5)))
@assert comp_u.status == :COMPLETE && decide_nc_equality(comp_u.system, X * Y, gnc_zero(Q); cert=comp_u.certificate).decision == :EQUAL
println("Example 1 PASSED.")
