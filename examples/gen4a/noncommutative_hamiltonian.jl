# GEN4A Example 3: Theoretical Physics Non-Commutative Hamiltonian H = αA + βB
#
# User defines a non-commutative unital algebra with scalar action:
#   A^2 = I,  B^2 = I,  AB + BA = 0
#   H = αA + βB
# Generic property-guided symbolic reduction computes:
#   H^2 = (α^2 + β^2) I
# Also demonstrates:
#   - Negative case without anticommutation: H^2 = (α^2 + β^2) I + αβ(AB + BA)
#   - Independent exact 2x2 matrix verification (A = σ_z, B = σ_x, α = 2, β = 3 => H^2 = 13 I)
#
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4a/noncommutative_hamiltonian.jl

using SetSemantics
using Algebra

println("=== GEN4A Example 3: Non-Commutative Hamiltonian H = αA + βB ===")

t = TheorySnapshot(SemanticSetCore())
t, K = algebraic_carrier(t, "ham.K", "Scalars")
t, Alg = algebraic_carrier(t, "ham.Alg", "OperatorAlgebra")

t, add_op = binary_operation(t, Alg, "ham.add", "+")
t, mul_op = binary_operation(t, Alg, "ham.mul", "*")
t, neg_op = unary_operation(t, Alg, Alg, "ham.neg", "-")
t, smul_op = heterogeneous_binary_operation(t, K, Alg, Alg, "ham.smul", "·")
t, T_sing = declare_singleton_carrier(t, "ham.T", "Unit")
t, zero_op = declare_nullary_operation(t, T_sing, Alg, "ham.0", "0")
t, one_op = declare_nullary_operation(t, T_sing, Alg, "ham.I", "I")
t, A_op = declare_nullary_operation(t, T_sing, Alg, "ham.A", "A")
t, B_op = declare_nullary_operation(t, T_sing, Alg, "ham.B", "B")

x = alg_var("x", Alg); y = alg_var("y", Alg); z = alg_var("z", Alg)
s = alg_var("s", K)

# Declare algebra axioms (NO commutativity of mul_op!)
t, l_mul_assoc = declare_equational_law(t, "ham.mul_assoc", "mul_assoc",
    alg_app(mul_op, alg_app(mul_op, x, y), z), alg_app(mul_op, x, alg_app(mul_op, y, z)))
t, l_ldist = declare_equational_law(t, "ham.ldist", "ldist",
    alg_app(mul_op, x, alg_app(add_op, y, z)),
    alg_app(add_op, alg_app(mul_op, x, y), alg_app(mul_op, x, z)))
t, l_rdist = declare_equational_law(t, "ham.rdist", "rdist",
    alg_app(mul_op, alg_app(add_op, x, y), z),
    alg_app(add_op, alg_app(mul_op, x, z), alg_app(mul_op, y, z)))
t, l_sc_l = declare_equational_law(t, "ham.sc_l", "scalar_central_left",
    alg_app(mul_op, alg_app(smul_op, s, x), y), alg_app(smul_op, s, alg_app(mul_op, x, y)))
t, l_sc_r = declare_equational_law(t, "ham.sc_r", "scalar_central_right",
    alg_app(mul_op, x, alg_app(smul_op, s, y)), alg_app(smul_op, s, alg_app(mul_op, x, y)))

# Declare generator relations: A^2 = I, B^2 = I, AB + BA = 0
A_t = alg_app(A_op); B_t = alg_app(B_op); I_t = alg_app(one_op); Z_t = alg_app(zero_op)
t, l_A2 = declare_equational_law(t, "ham.A2", "A_squared_eq_I", alg_app(mul_op, A_t, A_t), I_t)
t, l_B2 = declare_equational_law(t, "ham.B2", "B_squared_eq_I", alg_app(mul_op, B_t, B_t), I_t)
t, l_anticomm = declare_equational_law(t, "ham.anticomm", "AB_plus_BA_eq_0",
    alg_app(add_op, alg_app(mul_op, A_t, B_t), alg_app(mul_op, B_t, A_t)), Z_t)

roles = AlgebraicRoleBindings(add_op, mul_op, neg_op, zero_op, one_op, smul_op, nothing, nothing)

# Build H = αA + βB and H^2
α = alg_var("α", K); β = alg_var("β", K)
H = alg_app(add_op, alg_app(smul_op, α, A_t), alg_app(smul_op, β, B_t))
H2 = alg_app(mul_op, H, H)

# 1. Full reduction WITH anticommutation
spec_full = generative_theory_spec(t, [K, Alg],
    [add_op, mul_op, neg_op, smul_op, zero_op, one_op, A_op, B_op],
    [l_mul_assoc, l_ldist, l_rdist, l_sc_l, l_sc_r, l_A2, l_B2, l_anticomm])

res_full = reduce_symbolic_expression(spec_full, H2, roles)
println("With anticommutation: H^2 = ", res_full.value.polynomial)
println("  status=", res_full.status, ", tag=", res_full.value.status_tag, ", tier=", res_full.evidence.tier)
println("  rewrite steps=", res_full.metrics[:rewrite_steps])
for step in res_full.evidence.trace
    println("    step $(step.step) [$(step.rule)]: $(step.expr)")
end
expected_full = nc_term(scalar_var("α") * scalar_var("α") + scalar_var("β") * scalar_var("β"), ())
@assert is_success(res_full) && res_full.value.polynomial == expected_full

# 2. Negative case WITHOUT anticommutation: cross terms AB, BA MUST remain!
spec_no_ac = generative_theory_spec(t, [K, Alg],
    [add_op, mul_op, neg_op, smul_op, zero_op, one_op, A_op, B_op],
    [l_mul_assoc, l_ldist, l_rdist, l_sc_l, l_sc_r, l_A2, l_B2])
res_no_ac = reduce_symbolic_expression(spec_no_ac, H2, roles)
println("Without anticommutation: H^2 = ", res_no_ac.value.polynomial)
@assert is_success(res_no_ac)
@assert haskey(res_no_ac.value.polynomial.terms, ("A", "B"))
@assert haskey(res_no_ac.value.polynomial.terms, ("B", "A"))

# 3. Independent exact 2x2 matrix verification (Rational{BigInt})
A_mat = Rational{BigInt}[1 0; 0 -1]
B_mat = Rational{BigInt}[0 1; 1 0]
I_mat = Rational{BigInt}[1 0; 0 1]
@assert A_mat * A_mat == I_mat
@assert B_mat * B_mat == I_mat
@assert A_mat * B_mat + B_mat * A_mat == zeros(Rational{BigInt}, 2, 2)
H_mat = 2 * A_mat + 3 * B_mat
H2_mat = H_mat * H_mat
println("Exact matrix verification (α=2, β=3): H^2 = ", H2_mat)
@assert H2_mat == 13 * I_mat
println("Example 3 PASSED.")
