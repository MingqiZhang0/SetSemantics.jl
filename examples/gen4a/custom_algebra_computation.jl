# GEN4A Example 2: User-Defined Unknown Finite Algebra (Not a Group or Ring)
#
# Demonstrates that a user can define a brand-new finite algebraic structure
# (a 3-element commutative idempotent band with an endomorphism τ) and
# immediately reuse generic term evaluation, property-guided fast power,
# congruence checking, and quotient algebra computation WITHOUT modifying
# any Algebra.jl production source code.
#
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4a/custom_algebra_computation.jl

using SetSemantics
using Algebra

println("=== GEN4A Example 2: User-Defined Unknown Finite Algebra ===")

t = TheorySnapshot(SemanticSetCore())
t, A = algebraic_carrier(t, "custom.A", "A")
t, star = binary_operation(t, A, "custom.star", "⋆")
t, tau = unary_operation(t, A, A, "custom.tau", "τ")

x = alg_var("x", A); y = alg_var("y", A); z = alg_var("z", A)
# Associativity of ⋆: (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z)
t, l_assoc = declare_equational_law(t, "custom.assoc", "star_assoc",
    alg_app(star, alg_app(star, x, y), z), alg_app(star, x, alg_app(star, y, z)))
# Idempotence: x ⋆ x = x
t, l_idem = declare_equational_law(t, "custom.idem", "star_idem",
    alg_app(star, x, x), x)
# Endomorphism: τ(x ⋆ y) = τ(x) ⋆ τ(y)
t, l_endo = declare_equational_law(t, "custom.endo", "tau_endo",
    alg_app(tau, alg_app(star, x, y)), alg_app(star, alg_app(tau, x), alg_app(tau, y)))

spec = generative_theory_spec(t, [A], [star, tau], [l_assoc, l_idem, l_endo])

# Effective finite representation on {:a, :b, :c} where a < b < c and x ⋆ y = max(x, y)
order = Dict(:a => 1, :b => 2, :c => 3)
ec_A = finite_carrier_representation(t, A, [:a, :b, :c])
star_table = Dict(
    (u, v) => (order[u] >= order[v] ? u : v)
    for u in [:a, :b, :c], v in [:a, :b, :c]
)
tau_table = Dict((:a,) => :a, (:b,) => :b, (:c,) => :b) # collapses c -> b, preserves max!

e_star = finite_operation_table(t, star, [ec_A, ec_A], ec_A, star_table)
e_tau = finite_operation_table(t, tau, [ec_A], ec_A, tau_table)
rep = effective_representation(spec, [ec_A], [e_star, e_tau])

# 1. Verify finite model
mv = verify_finite_model(rep)
println("Custom algebra model check: ", mv.status)
@assert is_success(mv)

# 2. Evaluate composite term τ(x ⋆ y)
term = alg_app(tau, alg_app(star, x, y))
ev_res = evaluate_term(spec, rep, term; env=Dict{String,Any}("x" => :a, "y" => :c))
println("τ(a ⋆ c) = ", ev_res.value)
@assert is_success(ev_res) && ev_res.value == :b

# 3. Fast power via verified associativity: b^50 = b
pow_res = compute_power(spec, rep, star, :b, 50)
println("b^50 = ", pow_res.value, " via ", pow_res.strategy_name, " (ops=", pow_res.metrics[:op_count], ")")
@assert is_success(pow_res) && pow_res.value == :b && pow_res.strategy_name == "AssociativeBinaryPower"

# 4. Quotient by congruence identifying {b, c}
rel_bc = (u, v) -> (u == v) || (u in (:b, :c) && v in (:b, :c))
q_res = construct_finite_quotient(spec, rep, Dict(A.decl.semantic_key => rel_bc))
println("Custom algebra quotient classes: ", length(q_res.value.quotient_carriers[A.decl.semantic_key]))
@assert is_success(q_res) && length(q_res.value.quotient_carriers[A.decl.semantic_key]) == 2
println("Example 2 PASSED.")
