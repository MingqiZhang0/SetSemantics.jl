# Phase 3D Example: Reusing GEN4B (Noncommutative Symbolic Algebra) &
# GEN4C (Exact Linear Solving) Over Newly Constructed Algebraic Field Extensions

using Algebra

println("=== Phase 3D Example 3: GEN4B & GEN4C Reuse Over New Algebraic Fields ===")

# 1. Construct ℚ(√2) and adapt to CoefficientDomain
Q = RationalDomain()
Qx = univariate_polynomial_ring(Q, :x)
x = generator(Qx)
L2 = algebraic_extension(Q, x^2 - 2; generator_name=:α, name="ℚ(√2)")
DL2 = effective_coefficient_domain(L2)
α = extension_generator(L2)

# 2. GEN4C Exact Linear System over ℚ(√2): [α 1; 1 α] [x, y]ᵀ = [1, 0]ᵀ => x = α, y = -1
M = Matrix{coeff_type(DL2)}([α ext_one(L2); ext_one(L2) α])
b = coeff_type(DL2)[ext_one(L2), ext_zero(L2)]
unks = [ScalarUnknown("x", DL2), ScalarUnknown("y", DL2)]
sys = ExactLinearSystem{typeof(DL2), coeff_type(DL2)}(DL2, M, b, unks, ScalarConstraint[], Dict{Symbol, Any}())
res = solve_exact_linear_system(sys)
@assert res.status == :UNIQUE_SOLUTION
@assert verify_linear_solution_space(sys, res.solution_space).valid
@assert res.solution_space.particular == [α, -ext_one(L2)]
println("1. GEN4C over ℚ(√2): [α 1; 1 α][x,y]ᵀ=[1,0]ᵀ => x = ", res.solution_space.particular[1],
        ", y = ", res.solution_space.particular[2])

# 3. GEN4C Singular System over ℚ(√2) with nontrivial nullspace: [α 2; 1 α] v = 0
M_sing = Matrix{coeff_type(DL2)}([α ext_const(L2, 2); ext_one(L2) α])
b_zero = coeff_type(DL2)[ext_zero(L2), ext_zero(L2)]
sys_sing = ExactLinearSystem{typeof(DL2), coeff_type(DL2)}(DL2, M_sing, b_zero, unks, ScalarConstraint[], Dict{Symbol, Any}())
res_sing = solve_exact_linear_system(sys_sing)
@assert res_sing.status == :PARAMETRIZED_ALL_SOLUTIONS
@assert res_sing.solution_space.dimension == 1
@assert verify_linear_solution_space(sys_sing, res_sing.solution_space).valid
println("2. GEN4C singular nullspace over ℚ(√2): basis = ", res_sing.solution_space.nullspace_basis)

# 4. GEN4C over 𝔽₄ = 𝔽₂[x]/(x² + x + 1): [ω 1; 1 ω] [x, y]ᵀ = [1, 0]ᵀ
F2 = FiniteFieldPrimeDomain(2)
F2x = univariate_polynomial_ring(F2, :x)
t_var = generator(F2x)
F4 = algebraic_extension(F2, t_var^2 + t_var + 1; generator_name=:ω, name="𝔽₄")
DF4 = effective_coefficient_domain(F4)
ω = extension_generator(F4)
M_f4 = Matrix{coeff_type(DF4)}([ω ext_one(F4); ext_one(F4) ω])
b_f4 = coeff_type(DF4)[ext_one(F4), ext_zero(F4)]
unks_f4 = [ScalarUnknown("x", DF4), ScalarUnknown("y", DF4)]
sys_f4 = ExactLinearSystem{typeof(DF4), coeff_type(DF4)}(DF4, M_f4, b_f4, unks_f4, ScalarConstraint[], Dict{Symbol, Any}())
res_f4 = solve_exact_linear_system(sys_f4)
@assert res_f4.status == :UNIQUE_SOLUTION
@assert verify_linear_solution_space(sys_f4, res_f4.solution_space).valid
println("3. GEN4C over 𝔽₄: [ω 1; 1 ω][x,y]ᵀ=[1,0]ᵀ => ", res_f4.solution_space.particular)

# 5. GEN4B Noncommutative Symbolic Computation over ℚ(√2):
#    A² = I, B² = I, AB + BA = 0, H = α*A + B  ==>  H² = (α² + 1)I = 3I!
gA = nc_generator("A"; display_name="A", algebra_id="clifford_qsqrt2")
gB = nc_generator("B"; display_name="B", algebra_id="clifford_qsqrt2")
A = gnc_gen(DL2, gA)
B = gnc_gen(DL2, gB)
I_nc = gnc_one(DL2)
rels = [
    nc_relation_eq("A_sq", "A² = I", A * A, I_nc),
    nc_relation_eq("B_sq", "B² = I", B * B, I_nc),
    nc_relation_eq("anticomm", "AB + BA = 0", A * B + B * A, gnc_zero(DL2))
]
pres = presented_nc_algebra("clifford_qsqrt2", "Clifford(ℚ(√2))", DL2, [gA, gB], rels)
rws = build_rewrite_system(pres, DegLexOrder([gA, gB]))
H_nc = gnc_smul(α, A) + B
nf_H2 = normal_form(rws, H_nc * H_nc)
@assert nf_H2.polynomial == gnc_const(DL2, ext_const(L2, 3))
println("4. GEN4B over ℚ(√2): H = αA + B, H² normal form = ", nf_H2.polynomial, " (= 3I, zero Float64!)")
println("=== PASS ===")
