# Phase 3D Post-Freeze Unknown Field Extension Generativity Experiment
#
# User supplies ONLY:
#   1. A custom 4-element finite carrier with addition/multiplication tables (𝔽₄, ω² + ω + 1 = 0).
#   2. A degree-3 polynomial g(y) = y³ + y + 1 ∈ 𝔽₄[y].
#
# ZERO specialized production algorithms are added for 𝔽₆₄ = 𝔽₄[y]/(y³ + y + 1).
# Everything below runs purely through generic Phase 3A–3D + GEN4C engines.

using Algebra
using SetSemantics

println("=== Phase 3D Post-Freeze Generativity Experiment: Custom 𝔽₄ → 𝔽₆₄ = 𝔽₄[y]/(y³ + y + 1) ===")

# 1. User defines custom base field 𝔽₄ from raw finite tables
elems = [:zero, :one, :w, :w1]
idx = Dict(e => i for (i, e) in enumerate(elems))
add_tbl = [
    :zero :one  :w    :w1;
    :one  :zero :w1   :w;
    :w    :w1   :zero :one;
    :w1   :w    :one  :zero
]
mul_tbl = [
    :zero :zero :zero :zero;
    :zero :one  :w    :w1;
    :zero :w    :w1   :one;
    :zero :w1   :one  :w
]

t = TheorySnapshot(SemanticSetCore())
t, car = algebraic_carrier(t, "exp3d.F4", "CustomF4")
t, add_op = binary_operation(t, car, "exp3d.F4.add", "+")
t, mul_op = binary_operation(t, car, "exp3d.F4.mul", "*")
ec = finite_carrier_representation(t, car, elems)
eff_add = finite_operation_table(t, add_op, [ec, ec], ec, Dict((a, b) => add_tbl[idx[a], idx[b]] for a in elems, b in elems))
eff_mul = finite_operation_table(t, mul_op, [ec, ec], ec, Dict((a, b) => mul_tbl[idx[a], idx[b]] for a in elems, b in elems))
bindings = ring_role_bindings(ec, eff_add, eff_mul, :zero; one_val=:one, has_one=true, ring_name="CustomF4")
rep = inspect_ring_properties(bindings)
@assert rep.is_field.status == :VERIFIED
F4 = effective_coefficient_domain(rep; name="CustomF4")
println("1. Verified custom base field: ", coeff_domain_name(F4),
        " (char=", coeff_characteristic(F4), ", order=", coeff_order(F4), ")")

# 2. Form F4[y] and check irreducibility of g(y) = y^3 + y + 1
P = univariate_polynomial_ring(F4, :y)
y = generator(P)
g = y^3 + y + poly_one(P)
ev = check_irreducibility(g)
@assert ev.status == :IRREDUCIBLE
@assert verify_irreducibility_evidence(ev).verified
println("2. Verified irreducibility of g(y) = ", g, " over CustomF4 via :", ev.method)

# 3. Construct L = CustomF4[y]/(g) -> 𝔽₆₄
L = algebraic_extension(F4, g; irreducibility_evidence=ev, generator_name=:γ, name="CustomF64")
@assert verify_extension(L).is_field_verified
@assert L.degree == 3
@assert L.order == BigInt(64)
@assert L.characteristic == BigInt(2)
println("3. Constructed L = ", L.name, " (deg=", L.degree, ", |L|=", L.order, ", char=", L.characteristic, ")")

# 4. Exact arithmetic, defining relation & verified Bézout inverse
γ = extension_generator(L)
ω = ext_const(L, :w)
@assert iszero(γ^3 + γ + ext_one(L))
a = γ + ω
inv_ev = ext_inv_verified(a)
@assert verify_extension_inverse(inv_ev).verified
@assert a * inv_ev.inverse == ext_one(L)
println("4. Defining relation γ³ + γ + 1 = 0 verified; (γ + ω)⁻¹ = ", inv_ev.inverse)

# 5. Minimal polynomial of a = γ + ω over CustomF4 (via GEN4C)
mp_res = algebraic_minimal_polynomial(a; var=:t)
@assert verify_algebraic_minimal_polynomial(mp_res).verified
@assert mp_res.degree == 3
println("5. Minimal polynomial of γ + ω over CustomF4: ", mp_res.polynomial)

# 6. Bridge L to CoefficientDomain -> Polynomial GCD in L[z] (Phase 3C)
DL = effective_coefficient_domain(L)
Lz = univariate_polynomial_ring(DL, :z)
z = generator(Lz)
p1 = (z - poly_const(Lz, γ)) * (z - poly_const(Lz, a))
p2 = (z - poly_const(Lz, a)) * (z - poly_const(Lz, γ^2))
gev = extended_gcd(p1, p2)
@assert verify_gcd_evidence(gev).verified
@assert gev.gcd_val == (z - poly_const(Lz, a))
println("6. Verified polynomial GCD in CustomF64[z]: gcd = ", gev.gcd_val)

# 7. Exact linear system solving over CustomF64 via GEN4C
M = Matrix{coeff_type(DL)}([γ ext_one(L); ω a])
rhs = coeff_type(DL)[ext_one(L), ext_zero(L)]
unks = [ScalarUnknown("x1", DL), ScalarUnknown("x2", DL)]
sys = ExactLinearSystem{typeof(DL), coeff_type(DL)}(DL, M, rhs, unks, ScalarConstraint[], Dict{Symbol, Any}())
lres = solve_exact_linear_system(sys)
@assert lres.status == :UNIQUE_SOLUTION
@assert verify_linear_solution_space(sys, lres.solution_space).valid
println("7. GEN4C exact linear solve over CustomF64: x = ", lres.solution_space.particular)

# 8. Exhaustive 64-element finite field check (every nonzero element invertible!)
enum_res = enumerate_extension_elements(L; max_elements=128)
@assert enum_res.status == :COMPLETE && length(enum_res.elements) == 64
all_nz_inv = all(e -> iszero(e) || (e * inv(e) == ext_one(L)), enum_res.elements)
@assert all_nz_inv
println("8. Exhaustive check: all 63 nonzero elements of CustomF64 have verified exact inverses!")
println("=== PASS: 0 production lines added for CustomF64 ===")
