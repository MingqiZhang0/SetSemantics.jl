# Algebra Phase 3B User Example 1:
# General Finite Localization S⁻¹(ℤ/12ℤ) with Zero-Divisor Denominators,
# Universal Property, and GEN4C Exact Linear Solving over the Localized Field.

using SetSemantics
using Algebra

function make_zmodn(n::Int)
    t = TheorySnapshot(SemanticSetCore())
    t, S_car = algebraic_carrier(t, "ex_z$(n).S", "Z/$(n)Z")
    t, add_op = binary_operation(t, S_car, "ex_z$(n).add", "+")
    t, mul_op = binary_operation(t, S_car, "ex_z$(n).mul", "*")
    t, neg_op = unary_operation(t, S_car, S_car, "ex_z$(n).neg", "-")
    ec = finite_carrier_representation(t, S_car, collect(0:(n-1));
        eq_decider=(x, y) -> mod(x - y, n) == 0 ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> mod(x + y, n))
    eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> mod(x * y, n))
    eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> mod(-x, n))
    return ring_role_bindings(ec, eff_add, eff_mul, 0; neg_op=eff_neg, one_val=mod(1, n), has_one=true, ring_name="Z/$(n)Z")
end

z12 = make_zmodn(12)
z3  = make_zmodn(3)

# 1. Generate multiplicative set S = ⟨2⟩ = {1, 2, 4, 8}
S = generate_multiplicative_set(z12, [2])
println("Generated S = ", S.elements, " (all_regular = ", S.evidence.all_regular, ")")

# 2. General localization equivalence (0,1) ~ (3,1) via zero-divisor witness u = 4
w = check_fraction_equivalence(S, 0, 1, 3, 1)
println("(0,1) ~ (3,1): ", w.equiv, " via witness u = ", w.witness, " (", w.mode, ")")

# 3. Construct localization S⁻¹(ℤ/12ℤ) ≅ ℤ/3ℤ
L = localize(z12, S)
println("Order of S⁻¹(ℤ/12ℤ): ", length(L.equivalence_classes))
println("Kernel of ι : ℤ/12ℤ → S⁻¹(ℤ/12ℤ): ", L.kernel_elements, " (injective = ", L.is_canonical_injective, ")")
println("Independent verification: ", verify_localization(L).status)

# 4. Universal property: f(a) = a mod 3 induces unique f̄ : S⁻¹(ℤ/12ℤ) → ℤ/3ℤ
h = induce_localization_homomorphism(L, z3, a -> mod(a, 3))
println("Induced hom status: ", h.evidence.status, ", f̄(1/2) = ", evaluate_localization_hom(h, fraction(L, 1, 2)))

# 5. Localized ring is verified as a field -> GEN4C exact linear solving: 2x + y = 1, x + y = 0
l0 = canonical_map(L, 0); l1 = canonical_map(L, 1); l2 = canonical_map(L, 2)
sol = solve_linear_system_over_ring(L, [l2 l1; l1 l1], [l1, l0])
println("GEN4C linear solve over S⁻¹(ℤ/12ℤ): status = ", sol.status,
        ", solution class indices = ", sol.solve_result.solution_space.particular)
@assert sol.status == :UNIQUE_SOLUTION
@assert sol.solve_result.solution_space.particular == Any[l1.class_index, l2.class_index]
