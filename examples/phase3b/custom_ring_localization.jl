# Algebra Phase 3B User Example 4 (Post-Freeze Generativity Experiment):
# User-Defined Unknown Ring R = 𝔽₂ × ℤ/4ℤ localized at S = {1, e} where e = (0, 1).
# Zero specialized production algorithms added!

using SetSemantics
using Algebra

t = TheorySnapshot(SemanticSetCore())
t, R_car = algebraic_carrier(t, "ex4_f2z4.R", "F_2 × Z/4Z")
t, add_op = binary_operation(t, R_car, "ex4_f2z4.add", "+")
t, mul_op = binary_operation(t, R_car, "ex4_f2z4.mul", "*")
t, neg_op = unary_operation(t, R_car, R_car, "ex4_f2z4.neg", "-")

elems = [(a, b) for a in 0:1 for b in 0:3]
ec = finite_carrier_representation(t, R_car, elems)
eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> (mod(x[1] + y[1], 2), mod(x[2] + y[2], 4)))
eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> (mod(x[1] * y[1], 2), mod(x[2] * y[2], 4)))
eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> (mod(-x[1], 2), mod(-x[2], 4)))
R = ring_role_bindings(ec, eff_add, eff_mul, (0, 0);
    neg_op=eff_neg, one_val=(1, 1), has_one=true, ring_name="F_2 × Z/4Z")

e = (0, 1)
println("Idempotent check on e = (0, 1): ", check_idempotent(R, e).status)
S = generate_multiplicative_set(R, [e])
println("Generated multiplicative set S = ", S.elements)
L = localize(R, S)
println("Localization order = ", length(L.equivalence_classes), ", ker(ι) = ", L.kernel_elements)
println("Independent verification = ", verify_localization(L).status)
rep_L = inspect_localization_properties(L)
println("Is S⁻¹(F_2 × Z/4Z) a field? ", rep_L.is_field.status)

@assert length(L.equivalence_classes) == 4
@assert Set(L.kernel_elements) == Set([(0, 0), (1, 0)])
@assert verify_localization(L).status == :VERIFIED
@assert rep_L.is_field.status == :REFUTED
