# GEN4B Example 2: Clifford (3-gen) & Weyl Algebras via the Same Generic Engine
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4b/clifford_and_weyl.jl

using Algebra

println("=== GEN4B Example 2: Clifford (3-gen) & Weyl Normal Ordering ===")

# 1. 3-Generator Clifford Algebra
SP = ScalarPolyDomain()
gA = nc_generator("A"; algebra_id="ex2_cl3")
gB = nc_generator("B"; algebra_id="ex2_cl3")
gC = nc_generator("C"; algebra_id="ex2_cl3")
A = gnc_gen(SP, gA); B = gnc_gen(SP, gB); C = gnc_gen(SP, gC); I_sp = gnc_one(SP)
pres_cl = presented_nc_algebra("ex2_cl3", "Clifford3", SP, [gA, gB, gC], [
    nc_relation_eq("A2", "A^2=I", A^2, I_sp),
    nc_relation_eq("B2", "B^2=I", B^2, I_sp),
    nc_relation_eq("C2", "C^2=I", C^2, I_sp),
    nc_relation_eq("AB", "BA=-AB", B * A, -A * B),
    nc_relation_eq("AC", "CA=-AC", C * A, -A * C),
    nc_relation_eq("BC", "CB=-BC", C * B, -B * C),
])
sys_cl = build_rewrite_system(pres_cl, DegLexOrder([gA, gB, gC]))
cert_cl = check_confluence(sys_cl)
α = scalar_var("α"); β = scalar_var("β"); γ = scalar_var("γ")
nf_cl = normal_form(sys_cl, (α * A + β * B + γ * C)^2; cert=cert_cl)
println("Clifford3: (αA + βB + γC)^2 = ", nf_cl.polynomial, " [", nf_cl.form_status, "]")
println("  Basis words (", length(enumerate_irreducible_words(sys_cl, 5)), "): ",
    join(word_string.(enumerate_irreducible_words(sys_cl, 5)), ", "))
@assert cert_cl.is_confluent && nf_cl.polynomial == (α * α + β * β + γ * γ) * I_sp

# 2. Weyl Algebra: ab - ba = I
Q = RationalDomain()
ga = nc_generator("a"; algebra_id="ex2_weyl")
gb = nc_generator("b"; algebra_id="ex2_weyl")
a = gnc_gen(Q, ga); b = gnc_gen(Q, gb); I_q = gnc_one(Q)
pres_w = presented_nc_algebra("ex2_weyl", "Weyl", Q, [gb, ga], [
    nc_relation_eq("ccr", "ab-ba=I", a * b - b * a, I_q),
])
sys_w = build_rewrite_system(pres_w, DegLexOrder([gb, ga]))
cert_w = check_confluence(sys_w)
nf_a2b2 = normal_form(sys_w, a^2 * b^2; cert=cert_w)
println("Weyl: a^2 b^2 = ", nf_a2b2.polynomial, " [", nf_a2b2.form_status, "]")
@assert cert_w.is_confluent && nf_a2b2.polynomial == b^2 * a^2 + 4 * b * a + 2 * I_q
@assert verify_rewrite_trace(sys_w, nf_a2b2.trace).valid
println("Example 2 PASSED.")
