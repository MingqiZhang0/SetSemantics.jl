# Algebra Phase 3C — Rational & Finite-Field Factorization, Positive Characteristic & Quotients

using Algebra

println("=== Phase 3C Example: Factorization & Polynomial Quotient Rings ===")

# 1. ℚ[x] benchmark factorizations
Qx = polynomial_ring(RationalDomain(); generators=[:x])
x = generator(Qx, :x)

for (label, poly, expect_nfactors) in [
    ("x² - 2 (irreducible)", x^2 - 2, 1),
    ("x³ - 2 (irreducible)", x^3 - 2, 1),
    ("x⁴ - 1", x^4 - 1, 3),
    ("x⁴ + 4 (Sophie Germain)", x^4 + 4, 2),
    ("(x - 1)³(x + 2)²", (x - 1)^3 * (x + 2)^2, 2),
]
    res = factor_polynomial(poly)
    chk = verify_factorization(res)
    println("ℚ[x] ", label, " => ", [(string(p), e) for (p, e) in res.factors],
            " | status=", res.status, " | complete_irred=", chk.complete_irreducible)
    @assert chk.complete_irreducible
    @assert length(res.factors) == expect_nfactors
end

# 2. 𝔽₂[x]: formal vs. function distinction + positive-char square-free x⁴ + x² + 1 = (x² + x + 1)²
F2x = polynomial_ring(FiniteFieldPrimeDomain(2); generators=[:x])
t = generator(F2x, :x)
p_vanish = t^2 - t
@assert !poly_iszero(p_vanish)
@assert poly_function_equal_on_finite_domain(p_vanish, poly_zero(F2x))
println("𝔽₂[x] formal x²-x != 0, yet functionally equal to 0 on all of 𝔽₂: verified")

p_sq = t^4 + t^2 + 1
@assert poly_iszero(poly_derivative(p_sq))
res_sq = factor_polynomial(p_sq)
chk_sq = verify_factorization(res_sq)
println("𝔽₂[x] x⁴ + x² + 1 => ", [(string(p), e) for (p, e) in res_sq.factors],
        " | complete_irred=", chk_sq.complete_irreducible)
@assert chk_sq.complete_irreducible && res_sq.factors == [(t^2 + t + 1, 2)]

# 3. Quotient ring 𝔽₂[x]/(x² + x + 1) -> verified field & modular inverse
Q_f4 = poly_quotient_ring(t^2 + t + 1)
@assert Q_f4.is_field_verified
inv_t = poly_mod_inv(Q_f4, t)
println("𝔽₂[x]/(x²+x+1) is_field=", Q_f4.is_field_verified, " | [x]⁻¹ = [", inv_t.inverse, "]")
@assert inv_t.invertible && inv_t.inverse == t + 1

println("=== Factorization & Quotients Example PASSED ===")
