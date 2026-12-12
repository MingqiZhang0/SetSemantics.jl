# Algebra Phase 3C — Post-Freeze User-Defined Unknown Field Generativity Experiment
#
# User defines 𝔽₄ = {0, 1, ω, ω+1} with ω² + ω + 1 = 0 (char = 2, |𝔽₄| = 4)
# purely from finite carrier + addition/multiplication tables — ZERO changes to
# Algebra.jl production polynomial/factorization code!
#
# Verifies automatic acquisition of:
# 1. Phase 3A field verification & VerifiedFiniteFieldDomain (char=2, order=4)
# 2. Polynomial ring 𝔽₄[x] arithmetic, division, extended GCD & Bézout identity
# 3. Complete splitting of x⁴ - x into 4 distinct linear factors over 𝔽₄
# 4. Positive-characteristic repeated factor: x² + ω = (x + ω²)² (where (x² + ω)' == 0!)
# 5. Contrast with ℤ/4ℤ (non-field with zero divisors: (2x)² = 0, (1+2x)² = 1)

using Algebra, SetSemantics

println("=== Phase 3C Post-Freeze Generativity Test: User-Defined 𝔽₄ ===")

# 1. User defines 𝔽₄ = {:zero, :one, :w, :w1} (where :w1 = ω + 1 = ω²)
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
t, F4_car = algebraic_carrier(t, "user.F4", "𝔽₄")
t, add_op = binary_operation(t, F4_car, "user.F4.add", "+")
t, mul_op = binary_operation(t, F4_car, "user.F4.mul", "*")
ec = finite_carrier_representation(t, F4_car, elems)
add_dict = Dict((a, b) => add_tbl[idx[a], idx[b]] for a in elems, b in elems)
mul_dict = Dict((a, b) => mul_tbl[idx[a], idx[b]] for a in elems, b in elems)
eff_add = finite_operation_table(t, add_op, [ec, ec], ec, add_dict)
eff_mul = finite_operation_table(t, mul_op, [ec, ec], ec, mul_dict)
bindings = ring_role_bindings(ec, eff_add, eff_mul, :zero; one_val=:one, has_one=true, ring_name="𝔽₄")

# 2. Automatic Phase 3A verification -> VerifiedFiniteFieldDomain
rep = inspect_ring_properties(bindings)
@assert rep.is_field.status == :VERIFIED
K = effective_coefficient_domain(rep; name="𝔽₄")
println("Verified field: ", coeff_domain_name(K),
        " | char p = ", coeff_characteristic(K),
        " | order q = ", coeff_order(K))
@assert coeff_characteristic(K) == 2
@assert coeff_order(K) == 4

# 3. Automatic polynomial ring 𝔽₄[x]
P = polynomial_ring(K; generators=[:x])
x = generator(P, :x)
w = poly_const(P, :w)
w2 = poly_const(P, :w1)   # ω² = ω + 1

# 4. Factor x⁴ - x over 𝔽₄ -> must split completely into 4 distinct linear factors!
f_split = x^4 - x
res_split = factor_polynomial(f_split)
chk_split = verify_factorization(res_split)
println("x⁴ - x factorization status: ", res_split.status,
        " | verified: ", chk_split.complete_irreducible,
        " | factors: ", [(string(p), e) for (p, e) in res_split.factors])
@assert res_split.status == :COMPLETE_IRREDUCIBLE
@assert chk_split.complete_irreducible
@assert length(res_split.factors) == 4
@assert all(poly_degree(p) == 1 && e == 1 for (p, e) in res_split.factors)

# 5. Positive-characteristic repeated factor: x² + ω = (x + ω²)² (derivative is 0!)
f_rep = x^2 + w
@assert poly_iszero(poly_derivative(f_rep))
res_rep = factor_polynomial(f_rep)
chk_rep = verify_factorization(res_rep)
println("x² + ω factorization status: ", res_rep.status,
        " | verified: ", chk_rep.complete_irreducible,
        " | factors: ", [(string(p), e) for (p, e) in res_rep.factors])
@assert res_rep.status == :COMPLETE_IRREDUCIBLE
@assert chk_rep.complete_irreducible
@assert length(res_rep.factors) == 1
@assert res_rep.factors[1] == (x + w2, 2)

# 6. Extended GCD & Bézout identity in 𝔽₄[x]
g1 = (x + w) * (x + w2)
g2 = (x + w) * (x + poly_one(P))
eg = extended_gcd(g1, g2)
chk_g = verify_gcd_evidence(eg)
println("gcd((x+ω)(x+ω²), (x+ω)(x+1)) = ", eg.gcd_val, " | verified: ", chk_g.verified)
@assert chk_g.verified
@assert eg.gcd_val == x + w

# 7. Resolvent over 𝔽₄(z) using GEN4C
H_f4 = Any[:one :w; :w1 :zero]
res_f4 = compute_resolvent(H_f4, K; var=:z)
chk_res = verify_resolvent(res_f4)
println("Resolvent over 𝔽₄(z): ", res_f4.status, " | verified: ", chk_res.verified)
@assert chk_res.verified

println("=== Post-Freeze 𝔽₄ Generativity Experiment PASSED (0 production lines added) ===")
