# Phase 3D Example: Algebraic Number Fields ℚ(√2), ℚ(∛2), ℚ(i),
# Minimal Polynomials, Trace, Norm, QuadraticFieldElement Bridge & Selected Real Embeddings

using Algebra

println("=== Phase 3D Example 1: Algebraic Number Fields ===")

Q = RationalDomain()
Qx = univariate_polynomial_ring(Q, :x)
x = generator(Qx)

# 1. Quadratic number field L2 = ℚ[x]/(x² - 2)
L2 = algebraic_extension(Q, x^2 - 2; generator_name=:α, name="ℚ(√2)")
@assert verify_extension(L2).is_field_verified
α = extension_generator(L2)
@assert α^2 == ext_const(L2, 2)
inv_1pa = ext_inv_verified(1 + α)
@assert verify_extension_inverse(inv_1pa).verified
@assert inv_1pa.inverse == α - 1
@assert (3 + 2 * α) * (3 - 2 * α) == ext_one(L2)
println("ℚ(√2): (1 + α)⁻¹ = ", inv_1pa.inverse, "; (3+2α)(3-2α) = ", (3 + 2 * α) * (3 - 2 * α))

# Minimal polynomials in ℚ(√2)
mp_1pa = algebraic_minimal_polynomial(1 + α; var=:t)
@assert verify_algebraic_minimal_polynomial(mp_1pa).verified
@assert mp_1pa.degree == 2   # t² - 2t - 1
mp_2 = algebraic_minimal_polynomial(α^2; var=:t)
@assert verify_algebraic_minimal_polynomial(mp_2).verified
@assert mp_2.degree == 1     # t - 2
println("m_{1+α, ℚ}(t) = ", mp_1pa.polynomial, "; m_{α², ℚ}(t) = ", mp_2.polynomial)

# Multiplication matrix, Trace & Norm in ℚ(√2)
tn_1pa = verify_trace_and_norm(1 + α)
@assert tn_1pa.verified && tn_1pa.trace == 2//1 && tn_1pa.norm == -1//1
println("ℚ(√2): Tr(1+α) = ", tn_1pa.trace, ", N(1+α) = ", tn_1pa.norm)

# Lossless bridge to GEN4D QuadraticFieldElement
q_el = QuadraticFieldElement(1, 1, 2)
@assert to_quadratic_element(from_quadratic_element(L2, q_el)) == q_el
@assert to_quadratic_element(inv(from_quadratic_element(L2, q_el))) == inv(q_el)
println("Lossless QuadraticFieldElement bridge verified.")

# Explicit root-selected real embeddings (distinguishing +√2 vs -√2!)
emb_pos = selected_real_embedding(L2, sqrt(2.0); label="α ↦ +√2")
emb_neg = selected_real_embedding(L2, -sqrt(2.0); label="α ↦ -√2")
println("Selected real embeddings of 1+α: +√2 => ", round(approx_value(emb_pos, 1 + α); digits=6),
        ", -√2 => ", round(approx_value(emb_neg, 1 + α); digits=6))

# 2. Cubic number field L3 = ℚ[x]/(x³ - 2)
L3 = algebraic_extension(Q, x^3 - 2; generator_name=:β, name="ℚ(∛2)")
@assert verify_extension(L3).is_field_verified
β = extension_generator(L3)
@assert β^3 == ext_const(L3, 2)
inv_b = ext_inv_verified(β)
inv_1pb = ext_inv_verified(1 + β)
@assert verify_extension_inverse(inv_b).verified
@assert verify_extension_inverse(inv_1pb).verified
@assert inv_b.inverse == (1//2) * β^2
@assert inv_1pb.inverse == (1//3) * (1 - β + β^2)
@assert field_trace(β) == 0//1
@assert field_norm(β) == 2//1
@assert field_norm(1 + β) == 3//1
println("ℚ(∛2): β⁻¹ = ", inv_b.inverse, ", (1+β)⁻¹ = ", inv_1pb.inverse,
        ", Tr(β) = ", field_trace(β), ", N(1+β) = ", field_norm(1 + β))

# 3. Complex quadratic field ℚ(i) = ℚ[x]/(x² + 1)
Li = algebraic_extension(Q, x^2 + 1; generator_name=:i, name="ℚ(i)")
@assert verify_extension(Li).is_field_verified
im_u = extension_generator(Li)
@assert im_u^2 == -ext_one(Li)
@assert inv(im_u) == -im_u
conj_hom = induce_extension_homomorphism(Li, effective_coefficient_domain(Li), canonical_embedding(Li), -im_u)
@assert verify_extension_homomorphism(conj_hom).verified
z = 3 + 4 * im_u
@assert z * apply_extension_hom(conj_hom, z) == ext_const(Li, 25)
println("ℚ(i): i⁻¹ = ", inv(im_u), ", (3+4i)(3-4i) = ", z * apply_extension_hom(conj_hom, z))
println("=== PASS ===")
