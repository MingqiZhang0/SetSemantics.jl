# GEN4A Example 1: Finite Ring Z4, Property-Guided Power, and Quotient Z4/(2) ≅ Z2
#
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4a/finite_ring_and_quotient.jl

using SetSemantics
using Algebra

println("=== GEN4A Example 1: Finite Ring Z4 & Quotient Z4/(2) ≅ Z2 ===")

# 1. Declare formal ring signature & laws in SetSemantics / Algebra
t = TheorySnapshot(SemanticSetCore())
t, R_car = algebraic_carrier(t, "z4.R", "Z4")
t, add_op = binary_operation(t, R_car, "z4.add", "add")
t, mul_op = binary_operation(t, R_car, "z4.mul", "mul")
t, neg_op = unary_operation(t, R_car, R_car, "z4.neg", "neg")
t, T_sing = declare_singleton_carrier(t, "z4.T", "Unit")
t, zero_op = declare_nullary_operation(t, T_sing, R_car, "z4.zero", "0")
t, one_op = declare_nullary_operation(t, T_sing, R_car, "z4.one", "1")

x = alg_var("x", R_car); y = alg_var("y", R_car); z = alg_var("z", R_car)
t, l_add_assoc = declare_equational_law(t, "z4.add_assoc", "add_assoc",
    alg_app(add_op, alg_app(add_op, x, y), z), alg_app(add_op, x, alg_app(add_op, y, z)))
t, l_add_comm = declare_equational_law(t, "z4.add_comm", "add_comm",
    alg_app(add_op, x, y), alg_app(add_op, y, x))
t, l_mul_assoc = declare_equational_law(t, "z4.mul_assoc", "mul_assoc",
    alg_app(mul_op, alg_app(mul_op, x, y), z), alg_app(mul_op, x, alg_app(mul_op, y, z)))
t, l_mul_id_l = declare_equational_law(t, "z4.mul_id_l", "mul_id_l",
    alg_app(mul_op, alg_app(one_op), x), x)
t, l_mul_id_r = declare_equational_law(t, "z4.mul_id_r", "mul_id_r",
    alg_app(mul_op, x, alg_app(one_op)), x)
t, l_ldist = declare_equational_law(t, "z4.ldist", "ldist",
    alg_app(mul_op, x, alg_app(add_op, y, z)),
    alg_app(add_op, alg_app(mul_op, x, y), alg_app(mul_op, x, z)))

spec_z4 = generative_theory_spec(t, [R_car], [add_op, mul_op, neg_op, zero_op, one_op],
    [l_add_assoc, l_add_comm, l_mul_assoc, l_mul_id_l, l_mul_id_r, l_ldist])

# 2. Construct effective finite representation of Z4 = {0, 1, 2, 3}
ec_z4 = finite_carrier_representation(t, R_car, [0, 1, 2, 3])
e_add = freeze_operation_callback(t, add_op, [ec_z4, ec_z4], ec_z4, (a, b) -> mod(a + b, 4))
e_mul = freeze_operation_callback(t, mul_op, [ec_z4, ec_z4], ec_z4, (a, b) -> mod(a * b, 4))
e_neg = freeze_operation_callback(t, neg_op, [ec_z4], ec_z4, a -> mod(-a, 4))
e_zero = freeze_operation_callback(t, zero_op, EffectiveCarrier[], ec_z4, () -> 0)
e_one = freeze_operation_callback(t, one_op, EffectiveCarrier[], ec_z4, () -> 1)
rep_z4 = effective_representation(spec_z4, [ec_z4], [e_add, e_mul, e_neg, e_zero, e_one])

# 3. Verify finite model against actual FormalFormulas of all laws
mv = verify_finite_model(rep_z4)
println("Finite model verification: ", mv.status, " (tier=", mv.evidence.tier, ", evals=", mv.metrics[:formula_evals], ")")
@assert is_success(mv)

# 4. Generic term evaluation: 3+3=2, 3*3=1, -3=1
r_add = evaluate_term(spec_z4, rep_z4, alg_app(add_op, x, x); env=Dict{String,Any}("x" => 3))
r_mul = evaluate_term(spec_z4, rep_z4, alg_app(mul_op, x, x); env=Dict{String,Any}("x" => 3))
r_neg = evaluate_term(spec_z4, rep_z4, alg_app(neg_op, x); env=Dict{String,Any}("x" => 3))
println("3 + 3 = ", r_add.value, ", 3 * 3 = ", r_mul.value, ", -3 = ", r_neg.value)
@assert r_add.value == 2 && r_mul.value == 1 && r_neg.value == 1

# 5. Property-guided power: 3^100 = 1 via AssociativeBinaryPower
r_pow = compute_power(spec_z4, rep_z4, mul_op, 3, 100)
println("3^100 = ", r_pow.value, " via ", r_pow.strategy_name, " (ops=", r_pow.metrics[:op_count], ")")
@assert is_success(r_pow) && r_pow.value == 1 && r_pow.strategy_name == "AssociativeBinaryPower"
@assert r_pow.metrics[:op_count] < 20

# 6. Congruence E(a,b) <=> mod(a - b, 4) in (0, 2) and automatic quotient Z4/(2)
rel_even = (a, b) -> mod(a - b, 4) in (0, 2)
q_res = construct_finite_quotient(spec_z4, rep_z4, Dict(R_car.decl.semantic_key => rel_even))
@assert is_success(q_res)
eqa = q_res.value
classes = eqa.quotient_carriers[R_car.decl.semantic_key]
println("Quotient classes: ", [(c.representative, c.members) for c in classes])
@assert length(classes) == 2

# 7. Verify isomorphism Z4/(2) ≅ Z2
t2 = TheorySnapshot(SemanticSetCore())
t2, R2 = algebraic_carrier(t2, "z2.R", "Z2")
t2, add2 = binary_operation(t2, R2, "z2.add", "add")
t2, mul2 = binary_operation(t2, R2, "z2.mul", "mul")
t2, neg2 = unary_operation(t2, R2, R2, "z2.neg", "neg")
t2, T2 = declare_singleton_carrier(t2, "z2.T", "Unit")
t2, zero2 = declare_nullary_operation(t2, T2, R2, "z2.zero", "0")
t2, one2 = declare_nullary_operation(t2, T2, R2, "z2.one", "1")
spec_z2 = generative_theory_spec(t2, [R2], [add2, mul2, neg2, zero2, one2], EquationalLaw[])
ec_z2 = finite_carrier_representation(t2, R2, [0, 1])
rep_z2 = effective_representation(spec_z2, [ec_z2], [
    freeze_operation_callback(t2, add2, [ec_z2, ec_z2], ec_z2, (a, b) -> mod(a + b, 2)),
    freeze_operation_callback(t2, mul2, [ec_z2, ec_z2], ec_z2, (a, b) -> mod(a * b, 2)),
    freeze_operation_callback(t2, neg2, [ec_z2], ec_z2, a -> mod(-a, 2)),
    freeze_operation_callback(t2, zero2, EffectiveCarrier[], ec_z2, () -> 0),
    freeze_operation_callback(t2, one2, EffectiveCarrier[], ec_z2, () -> 1),
])

iso_res = verify_finite_isomorphism(eqa, rep_z2,
    Dict(R_car.decl.semantic_key => R2.decl.semantic_key),
    Dict(
        operation_key(add_op) => operation_key(add2),
        operation_key(mul_op) => operation_key(mul2),
        operation_key(neg_op) => operation_key(neg2),
        operation_key(zero_op) => operation_key(zero2),
        operation_key(one_op) => operation_key(one2),
    ),
    Dict(R_car.decl.semantic_key => (cls -> mod(cls.representative, 2))))
println("Isomorphism Z4/(2) ≅ Z2: ", iso_res.status, " (checks=", iso_res.metrics[:checks], ")")
@assert is_success(iso_res)
println("Example 1 PASSED.")
