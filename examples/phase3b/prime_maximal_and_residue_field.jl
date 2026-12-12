# Algebra Phase 3B User Example 3:
# Prime & Maximal Ideals of ℤ/12ℤ, Residue Field κ((3)) → GEN4C Solving,
# and Prime Ideal Correspondence under Localization.

using SetSemantics
using Algebra

function make_z12()
    t = TheorySnapshot(SemanticSetCore())
    t, S_car = algebraic_carrier(t, "ex3_z12.S", "Z/12Z")
    t, add_op = binary_operation(t, S_car, "ex3_z12.add", "+")
    t, mul_op = binary_operation(t, S_car, "ex3_z12.mul", "*")
    t, neg_op = unary_operation(t, S_car, S_car, "ex3_z12.neg", "-")
    ec = finite_carrier_representation(t, S_car, collect(0:11);
        eq_decider=(x, y) -> mod(x - y, 12) == 0 ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> mod(x + y, 12))
    eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> mod(x * y, 12))
    eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> mod(-x, 12))
    return ring_role_bindings(ec, eff_add, eff_mul, 0; neg_op=eff_neg, one_val=1, has_one=true, ring_name="Z/12Z")
end

z12 = make_z12()
for g in (2, 3, 4, 6)
    I = construct_effective_ideal(z12, [g])
    pe = check_prime_ideal(z12, I)
    me = check_maximal_ideal(z12, I)
    println("Ideal ($(g)): prime=$(pe.status), maximal=$(me.status)")
end

# Construct genuine residue field κ((3)) = (ℤ/12ℤ)/(3) and solve linear system via GEN4C
I3 = construct_effective_ideal(z12, [3])
K3 = construct_residue_field(z12, I3)
c0 = K3.quotient.canonical_projection(0)
c1 = K3.quotient.canonical_projection(1)
c2 = K3.quotient.canonical_projection(2)
sol = solve_linear_system_over_ring(K3, [c2 c1; c1 c1], [c1, c0])
println("GEN4C solve over κ((3)): status=$(sol.status), solution=$(sol.solve_result.solution_space.particular)")
@assert sol.status == :UNIQUE_SOLUTION
@assert sol.solve_result.solution_space.particular == Any[c1, c2]
