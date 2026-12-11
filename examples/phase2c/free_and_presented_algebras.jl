# Example 2: Free Monoids, Finite Free Objects & Presentations -> GEN4D Spectrum (Phase 2C)
# Run with: F:\MathConstructsWorkshop\run_julia.ps1 --project=. examples/phase2c/free_and_presented_algebras.jl

using SetSemantics
using Algebra

println("=== Phase 2C Example 2: Free Monoids, Presentations & CAR -> GEN4D Spectrum ===")

# 1. Free monoid on {a, b} extended to 2x2 BigInt matrices
ga = nc_generator("a"; algebra_id="ex_fm", sort_key="M")
gb = nc_generator("b"; algebra_id="ex_fm", sort_key="M")
fm = free_monoid("ex_fm", [ga, gb])
Ma = BigInt[1 1; 0 1]
Mb = BigInt[1 0; 1 1]
ext = extend_free_monoid_map(fm, Dict(ga => Ma, gb => Mb); target_mul=*, target_one=BigInt[1 0; 0 1])
println("f_bar(ab) = ", evaluate_free_extension(ext, free_word(fm, [ga, gb])))
println("f_bar(ba) = ", evaluate_free_extension(ext, free_word(fm, [gb, ga])))

# 2. Finite free involution (sigma^2 = id)
finv = finite_free_involution()
e_fix = extend_involution_map(finv, x -> x, 7)
println("Free involution non-injective hom status=", e_fix.status, " preserves_sigma=", e_fix.preserves_sigma)

# 3. 2-mode CAR presentation -> Jordan-Wigner -> Hamiltonian -> GEN4D Spectrum
dom = RationalDomain()
c1 = nc_generator("c1"; algebra_id="ex_car2", sort_key="R")
c2 = nc_generator("c2"; algebra_id="ex_car2", sort_key="R")
d1 = nc_generator("d1"; algebra_id="ex_car2", sort_key="R")
d2 = nc_generator("d2"; algebra_id="ex_car2", sort_key="R")
pc1, pc2, pd1, pd2 = gnc_gen(dom, c1), gnc_gen(dom, c2), gnc_gen(dom, d1), gnc_gen(dom, d2)
pI = gnc_one(dom)
car_rels = [
    NCRelation("c1c1", "c1^2=0", pc1 * pc1),
    NCRelation("c2c2", "c2^2=0", pc2 * pc2),
    NCRelation("d1d1", "d1^2=0", pd1 * pd1),
    NCRelation("d2d2", "d2^2=0", pd2 * pd2),
    NCRelation("c1c2", "{c1,c2}=0", pc1 * pc2 + pc2 * pc1),
    NCRelation("d1d2", "{d1,d2}=0", pd1 * pd2 + pd2 * pd1),
    NCRelation("c1d1", "{c1,d1}=I", pc1 * pd1 + pd1 * pc1 - pI),
    NCRelation("c2d2", "{c2,d2}=I", pc2 * pd2 + pd2 * pc2 - pI),
    NCRelation("c1d2", "{c1,d2}=0", pc1 * pd2 + pd2 * pc1),
    NCRelation("c2d1", "{c2,d1}=0", pc2 * pd1 + pd1 * pc2),
]
car_pres = presented_nc_algebra("ex_car2", "CAR2", dom, [c1, c2, d1, d2], car_rels)
a_m = Rational{BigInt}[0 1; 0 0]
ad_m = Rational{BigInt}[0 0; 1 0]
Z_m = Rational{BigInt}[1 0; 0 -1]
I_m = Rational{BigInt}[1 0; 0 1]
jw_hom = induce_presentation_homomorphism(car_pres,
    Dict(c1 => kron(a_m, I_m), c2 => kron(Z_m, a_m), d1 => kron(ad_m, I_m), d2 => kron(Z_m, ad_m));
    target_zero=zeros(Rational{BigInt}, 4, 4), target_one=kron(I_m, I_m))
H_poly = gnc_const(dom, 2) * pd1 * pc1 + gnc_const(dom, 3) * pd2 * pc2 +
         pd1 * pc2 + pd2 * pc1 + pd1 * pd2 + pc2 * pc1
H_mat = evaluate_presentation_hom(jw_hom, H_poly)
spec = compute_spectrum(H_mat)
println("CAR2 Jordan-Wigner hom status=", jw_hom.status, " | H spectrum status=", spec.status,
    " | eigenvalues=", round.(spec.numeric_eigenvalues; digits=4))
