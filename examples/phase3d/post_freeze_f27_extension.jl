# Phase 3D Strict Post-Freeze Generativity Experiment (After Final Core Freeze)
#
# User supplies ONLY:
#   1. A custom 3-element table defining 𝔽₃ ({:z, :o, :t}).
#   2. A previously unused degree-3 polynomial h(y) = y³ + 2y + 1 ∈ 𝔽₃[y].
#
# ZERO production lines modified after freeze!

using Algebra
using SetSemantics

println("=== Strict Post-Freeze Experiment: Custom 𝔽₃ → 𝔽₂₇ = 𝔽₃[y]/(y³ + 2y + 1) ===")

elems = [:z, :o, :t]
idx = Dict(e => i for (i, e) in enumerate(elems))
add_tbl = [:z :o :t; :o :t :z; :t :z :o]
mul_tbl = [:z :z :z; :z :o :t; :z :t :o]

t = TheorySnapshot(SemanticSetCore())
t, car = algebraic_carrier(t, "pf3d.F3", "CustomF3")
t, add_op = binary_operation(t, car, "pf3d.F3.add", "+")
t, mul_op = binary_operation(t, car, "pf3d.F3.mul", "*")
ec = finite_carrier_representation(t, car, elems)
eff_add = finite_operation_table(t, add_op, [ec, ec], ec, Dict((a, b) => add_tbl[idx[a], idx[b]] for a in elems, b in elems))
eff_mul = finite_operation_table(t, mul_op, [ec, ec], ec, Dict((a, b) => mul_tbl[idx[a], idx[b]] for a in elems, b in elems))
rep = inspect_ring_properties(ring_role_bindings(ec, eff_add, eff_mul, :z; one_val=:o, has_one=true, ring_name="CustomF3"))
@assert rep.is_field.status == :VERIFIED
F3 = effective_coefficient_domain(rep; name="CustomF3")

P = univariate_polynomial_ring(F3, :y)
y = generator(P)
h = y^3 + poly_const(P, :t) * y + poly_one(P)
ev = check_irreducibility(h)
@assert ev.status == :IRREDUCIBLE && verify_irreducibility_evidence(ev).verified

L = algebraic_extension(F3, h; irreducibility_evidence=ev, generator_name=:θ, name="CustomF27")
@assert verify_extension(L).is_field_verified
@assert L.degree == 3 && L.order == BigInt(27) && L.characteristic == BigInt(3)
θ = extension_generator(L)
@assert iszero(θ^3 + ext_const(L, :t) * θ + ext_one(L))

inv_ev = ext_inv_verified(θ + ext_one(L))
@assert verify_extension_inverse(inv_ev).verified

mp = algebraic_minimal_polynomial(θ^2 + θ; var=:u)
@assert verify_algebraic_minimal_polynomial(mp).verified && mp.degree == 3

DL = effective_coefficient_domain(L)
Lz = univariate_polynomial_ring(DL, :z)
z = generator(Lz)
g_ev = extended_gcd((z - poly_const(Lz, θ)) * (z - poly_const(Lz, θ^2)), (z - poly_const(Lz, θ)) * (z + poly_one(Lz)))
@assert verify_gcd_evidence(g_ev).verified && g_ev.gcd_val == (z - poly_const(Lz, θ))

M = Matrix{coeff_type(DL)}([θ ext_one(L); ext_one(L) θ + ext_one(L)])
rhs = coeff_type(DL)[ext_one(L), ext_zero(L)]
unks = [ScalarUnknown("x1", DL), ScalarUnknown("x2", DL)]
sys = ExactLinearSystem{typeof(DL), coeff_type(DL)}(DL, M, rhs, unks, ScalarConstraint[], Dict{Symbol, Any}())
lres = solve_exact_linear_system(sys)
@assert lres.status == :UNIQUE_SOLUTION && verify_linear_solution_space(sys, lres.solution_space).valid

e27 = enumerate_extension_elements(L; max_elements=64)
@assert e27.status == :COMPLETE && length(e27.elements) == 27
@assert all(e -> iszero(e) || (e * inv(e) == ext_one(L)), e27.elements)
@assert verify_frobenius_map(frobenius_map(L; relative_to_base=true)).verified

println("PASS: CustomF27 (|L|=27, char=3) — irreducibility, Bézout inv, minpoly, GCD, GEN4C solve, Frobenius, and all 26 nonzero inverses verified with 0 production edits!")
