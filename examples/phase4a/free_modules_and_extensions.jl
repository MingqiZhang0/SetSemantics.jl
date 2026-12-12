# Algebra Phase 4A Example — Free Modules R^n, R^0, Coordinates & Universal Extensions
using Algebra

println("=== Phase 4A Example: Free Modules & Universal Extensions ===")
Z4 = zmod_scalar_ring(4)
Z2 = zmod_scalar_ring(2)

F0 = free_left_module(Z4, 0; verify=true)
F2 = free_left_module(Z4, 2; verify=true)
e = standard_basis(F2)
v = module_element(F2, [3, 2])
@assert coordinates(F2, v) == Any[3, 2]
@assert verify_basis(F2, e).verified
println("R^0 size = $(length(F0.elements)) (singleton zero module); R^2 basis verified (IBN=$(verify_basis(F2, e).rank_uniqueness_status)).")

# Extension to M = ℤ/4ℤ: f(e1)=2, f(e2)=1 => f(a,b) = 2a + b
M_Z4 = regular_left_module(Z4)
ext1 = extend_generator_map(F2, M_Z4, [2, 1]; name="f_2a_plus_b")
@assert ext1.hom_verification.status == :VERIFIED
@assert evaluate_hom(ext1.hom, v) == mod(2*3 + 2, 4)

# Same extend_generator_map to NON-FREE M = ℤ/2ℤ over ℤ/4ℤ
M_Z2 = restrict_scalars(regular_left_module(Z2), Z4, r -> mod(r, 2); name="Z2_over_Z4")
ext2 = extend_generator_map(F2, M_Z2, [1, 1]; name="f_to_Z2")
@assert ext2.hom_verification.status == :VERIFIED
@assert check_is_free_of_finite_rank(M_Z2).is_free == false
println("Universal extension to both free ℤ/4ℤ and non-free ℤ/2ℤ verified: PASS")
