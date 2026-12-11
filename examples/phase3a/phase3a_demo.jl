# Algebra Phase 3A — End-to-End User Examples:
# 1. Finite ring properties & unit groups (Z/5Z, Z/12Z)
# 2. Noncommutative matrix ring M_2(F_2) (units, zero divisors, nilpotents, center)
# 3. Quotient rings via Phase 2C: Z/12Z/(4) (non-field) vs Z/12Z/(3) (field)
# 4. Field-to-GEN4C exact linear solving bridge & Z/4Z rejection
# 5. User-defined ring F_2 x F_2 (post-freeze generativity)

using SetSemantics
using Algebra

function build_zmodn(n::Int)
    t = TheorySnapshot(SemanticSetCore())
    t, S_car = algebraic_carrier(t, "ex_z$(n).S", "Z/$(n)Z")
    t, sc = declare_singleton_carrier(t, "ex_z$(n).1", "1")
    t, z_op = declare_nullary_operation(t, sc, S_car, "ex_z$(n).0", "0")
    t, o_op = declare_nullary_operation(t, sc, S_car, "ex_z$(n).one", "1")
    t, neg_op = unary_operation(t, S_car, S_car, "ex_z$(n).neg", "-")
    t, add_op = binary_operation(t, S_car, "ex_z$(n).add", "+")
    t, mul_op = binary_operation(t, S_car, "ex_z$(n).mul", "*")

    ec = finite_carrier_representation(t, S_car, collect(0:(n-1));
        eq_decider=(x, y) -> mod(x - y, n) == 0 ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> mod(x + y, n))
    eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> mod(x * y, n))
    eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> mod(-x, n))
    eff_z   = callback_operation_realization(t, z_op, EffectiveCarrier[], ec, () -> 0)
    eff_o   = callback_operation_realization(t, o_op, EffectiveCarrier[], ec, () -> mod(1, n))

    spec = generative_theory_spec(t, AlgebraicCarrier[S_car],
        UniversalOperation[z_op, o_op, neg_op, add_op, mul_op], EquationalLaw[])
    rep = effective_representation(spec, [ec], [eff_z, eff_o, eff_neg, eff_add, eff_mul])
    b = ring_role_bindings(ec, eff_add, eff_mul, 0;
        neg_op=eff_neg, one_val=mod(1, n), has_one=true, ring_name="Z/$(n)Z")
    return (spec=spec, rep=rep, bindings=b, add_op=add_op, mul_op=mul_op, neg_op=neg_op, zero_op=z_op, one_op=o_op)
end

println("=== 1. Finite Ring Properties & Unit Groups ===")
z5 = build_zmodn(5)
rep5 = inspect_ring_properties(z5.bindings)
println("Z/5Z: field=$(rep5.is_field.status), |R×|=$(rep5.unit_group.order)")

z12 = build_zmodn(12)
rep12 = inspect_ring_properties(z12.bindings)
println("Z/12Z: field=$(rep12.is_field.status), units=$(rep12.unit_group.elements), unit_group_valid=$(verify_unit_group(rep12.unit_group).status)")

println("\n=== 2. Quotient Rings via Phase 2C ===")
q4 = analyze_quotient_ring(z12.spec, z12.rep, z12.bindings, [4];
    add_op=z12.add_op, mul_op=z12.mul_op, zero_op=z12.zero_op, neg_op=z12.neg_op, one_op=z12.one_op)
q3 = analyze_quotient_ring(z12.spec, z12.rep, z12.bindings, [3];
    add_op=z12.add_op, mul_op=z12.mul_op, zero_op=z12.zero_op, neg_op=z12.neg_op, one_op=z12.one_op)
println("Z/12Z/(4): order=$(length(q4.quotient_bindings.carrier.elements)), field=$(q4.report.is_field.status)")
println("Z/12Z/(3): order=$(length(q3.quotient_bindings.carrier.elements)), field=$(q3.report.is_field.status)")

println("\n=== 3. Field-to-GEN4C Exact Linear Solving Bridge ===")
sol5 = solve_linear_system_over_ring(rep5, [2 1; 1 2], [1, 2])
println("Over Z/5Z: status=$(sol5.status), x=$(sol5.solve_result.solution_space.particular)")
z4 = build_zmodn(4)
rep4 = inspect_ring_properties(z4.bindings)
sol4 = solve_linear_system_over_ring(rep4, reshape([2], 1, 1), [1])
println("Over Z/4Z: status=$(sol4.status) ($(sol4.reason))")

println("\n=== 4. User-Defined Ring F_2 x F_2 ===")
t = TheorySnapshot(SemanticSetCore())
t, S_car = algebraic_carrier(t, "ex_f2xf2.S", "F_2 x F_2")
t, ao = binary_operation(t, S_car, "ex_f2xf2.add", "+")
t, mo = binary_operation(t, S_car, "ex_f2xf2.mul", "*")
ec = finite_carrier_representation(t, S_car, [(0,0), (1,0), (0,1), (1,1)])
eff_add = freeze_operation_callback(t, ao, [ec, ec], ec, (u, v) -> (xor(u[1], v[1]), xor(u[2], v[2])))
eff_mul = freeze_operation_callback(t, mo, [ec, ec], ec, (u, v) -> (u[1]*v[1], u[2]*v[2]))
b_f2xf2 = ring_role_bindings(ec, eff_add, eff_mul, (0, 0); one_val=(1, 1), has_one=true, ring_name="F_2 x F_2")
rep_f2xf2 = inspect_ring_properties(b_f2xf2)
println("F_2 x F_2: units=$(rep_f2xf2.unit_group.elements), idempotents=$(length(rep_f2xf2.idempotents)), zero_divisors=$(length(rep_f2xf2.left_zero_divisors)), field=$(rep_f2xf2.is_field.status)")
