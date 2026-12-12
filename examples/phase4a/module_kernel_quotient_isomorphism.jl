# Algebra Phase 4A Example — Submodule Generation, Kernel, Image, Quotient & First Isomorphism Theorem
using Algebra

println("=== Phase 4A Example: Kernel, Image, Quotient & First Isomorphism Theorem ===")
Z4 = zmod_scalar_ring(4)
M = regular_left_module(Z4)

N = generate_effective_submodule(M, [2]; name="2Z4", independent_exhaustive=true)
@assert N.minimality_verified && Set(N.elements) == Set([0, 2])

f = effective_module_hom(M, M, x -> mod(2 * x, 4); name="mul2")
@assert f.evidence.status == :VERIFIED
ker_f = module_kernel(f)
im_f = module_image(f)
@assert Set(ker_f.elements) == Set([0, 2]) && Set(im_f.elements) == Set([0, 2])

fit = effective_first_isomorphism_theorem(f)
@assert fit.is_isomorphism && fit.factoring_verified
println("Generated submodule ⟨2⟩={0,2} (minimal), ker(2x)=im(2x)={0,2}, (ℤ/4ℤ)/2(ℤ/4ℤ) ≅ 2(ℤ/4ℤ) as ℤ/4ℤ-modules: PASS")
