# Phase 3D Example: Finite Field Extensions 𝔽₄, 𝔽₈, Tower 𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆,
# Explicit Isomorphism 𝔽₄[y]/(y²+y+ω) ≅ 𝔽₂[z]/(z⁴+z+1), Frobenius & Orbits

using Algebra

println("=== Phase 3D Example 2: Finite Field Extensions, Towers & Isomorphism ===")

F2 = FiniteFieldPrimeDomain(2)
F2x = univariate_polynomial_ring(F2, :x)
x = generator(F2x)

# 1. Construct 𝔽₄ = 𝔽₂[x]/(x² + x + 1)
F4 = algebraic_extension(F2, x^2 + x + 1; generator_name=:ω, name="𝔽₄")
@assert verify_extension(F4).is_field_verified
ω = extension_generator(F4)
@assert ω^2 == ω + 1 && ω^3 == ext_one(F4) && inv(ω) == ω + 1
@assert F4.characteristic == 2 && F4.order == 4
println("1. 𝔽₄ constructed: char=", F4.characteristic, ", |𝔽₄|=", F4.order, ", ω⁻¹ = ", inv(ω))

# 2. Construct 𝔽₈ = 𝔽₂[x]/(x³ + x + 1)
F8 = algebraic_extension(F2, x^3 + x + 1; generator_name=:α, name="𝔽₈")
@assert verify_extension(F8).is_field_verified
α = extension_generator(F8)
@assert α^3 == α + 1 && α * (α^2 + 1) == ext_one(F8)
e8 = enumerate_extension_elements(F8)
@assert e8.status == :COMPLETE && length(e8.elements) == 8
@assert all(e -> iszero(e) || e * inv(e) == ext_one(F8), e8.elements)
println("2. 𝔽₈ constructed: char=", F8.characteristic, ", |𝔽₈|=", F8.order, ", all 7 nonzero elements invertible.")

# 3. Recursive tower 𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆ with g(y) = y² + y + ω ∈ 𝔽₄[y]
DF4 = effective_coefficient_domain(F4)
F4y = univariate_polynomial_ring(DF4, :y)
y = generator(F4y)
g = y^2 + y + poly_const(F4y, ω)
F16_tower_top = algebraic_extension(DF4, g; generator_name=:β, name="𝔽₁₆(tower)")
@assert verify_extension(F16_tower_top).is_field_verified
β = extension_generator(F16_tower_top)
@assert β^2 + β == ext_const(F16_tower_top, ω)

T = extension_tower(F4, F16_tower_top)
@assert verify_extension_tower(T).verified
@assert tower_degree(T) == 4
println("3. Tower ", T.name, " verified: [𝔽₁₆:𝔽₄]=2, [𝔽₄:𝔽₂]=2, [𝔽₁₆:𝔽₂]=", tower_degree(T))

# 4. Relative minimal polynomials of β over 𝔽₄ vs over 𝔽₂
mp_over_F4 = algebraic_minimal_polynomial(β; tower=T, base_field=DF4, var=:t)
mp_over_F2 = algebraic_minimal_polynomial(β; tower=T, base_field=F2, var=:t)
@assert verify_algebraic_minimal_polynomial(mp_over_F4; tower=T).verified && mp_over_F4.degree == 2
@assert verify_algebraic_minimal_polynomial(mp_over_F2; tower=T).verified && mp_over_F2.degree == 4
println("4. m_{β, 𝔽₄}(t) = ", mp_over_F4.polynomial)
println("   m_{β, 𝔽₂}(t) = ", mp_over_F2.polynomial)

# 5. Explicit isomorphism 𝔽₄[y]/(y²+y+ω) ≅ 𝔽₂[z]/(z⁴+z+1)
F2z = univariate_polynomial_ring(F2, :z)
z = generator(F2z)
F16_direct = algebraic_extension(F2, z^4 + z + 1; generator_name=:γ, name="𝔽₁₆(direct)")
DF16_dir = effective_coefficient_domain(F16_direct)
DF16_tow = effective_coefficient_domain(F16_tower_top)
γ = extension_generator(F16_direct)

# Forward: ω ↦ γ² + γ, β ↦ γ
phi_F4 = induce_extension_homomorphism(F4, DF16_dir, canonical_embedding(F16_direct), γ^2 + γ)
phi_fwd = induce_extension_homomorphism(F16_tower_top, DF16_dir, as_field_embedding(phi_F4), γ)
# Inverse: γ ↦ β
psi_inv = induce_extension_homomorphism(F16_direct, DF16_tow, T.total_embedding, β)

iso_chk = verify_finite_field_isomorphism(phi_fwd, psi_inv)
@assert iso_chk.verified
println("5. Exhaustive finite field isomorphism 𝔽₁₆(tower) ≅ 𝔽₁₆(direct) verified on all 16 elements!")

# 6. Frobenius & conjugate orbits
frob_rel = frobenius_map(F16_tower_top; relative_to_base=true)
@assert verify_frobenius_map(frob_rel).verified
orb = frobenius_orbit(β; relative_to_base=true)
@assert orb.status == :COMPLETE && orb.period == 2
println("6. Relative Frobenius Frob_4 on 𝔽₁₆ verified; orbit of β has period ", orb.period, ": ", orb.orbit)
println("=== PASS ===")
