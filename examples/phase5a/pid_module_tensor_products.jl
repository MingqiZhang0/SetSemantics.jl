# Phase 5A Experiment B: Finitely Presented PID Module Tensor Products over Z
using Algebra

println("=== Phase 5A Experiment B: PID Module Tensor Products ===")
Z = integer_effective_pid()
zmod(n; name="Z/$(n)Z") = finitely_presented_module(ring_matrix(Z, BigInt[n;;]); name=name)
zfree(r; name="Z^$(r)") = finitely_presented_module(ring_matrix(Z, Matrix{BigInt}(undef, r, 0)); name=name)

Z6, Z4, Z2, Z3 = zmod(6), zmod(4), zmod(2), zmod(3)
Z1, Z_2, Z_3 = zfree(1; name="Z"), zfree(2; name="Z^2"), zfree(3; name="Z^3")

# B1: Z/6Z ⊗ Z/4Z ≅ Z/2Z
T64 = presented_module_tensor_product(Z6, Z4)
@assert verify_presented_tensor_product(T64).verified
@assert T64.decomposition.free_rank == 0 && T64.decomposition.torsion_factors == BigInt[2]
println("B1: Z/6Z ⊗ Z/4Z ≅ Z/$(T64.decomposition.torsion_factors[1])Z")

# B2: Z/2Z ⊗ Z/3Z ≅ 0
T23 = presented_module_tensor_product(Z2, Z3)
@assert verify_presented_tensor_product(T23).verified && T23.decomposition.is_zero
println("B2: Z/2Z ⊗ Z/3Z ≅ 0")

# B3: Z^2 ⊗ Z^3 ≅ Z^6
Tf = presented_module_tensor_product(Z_2, Z_3)
@assert verify_presented_tensor_product(Tf).verified && Tf.decomposition.free_rank == 6
println("B3: Z^2 ⊗ Z^3 ≅ Z^6")

# B4: Z ⊗ Z/6Z ≅ Z/6Z
T16 = presented_module_tensor_product(Z1, Z6)
@assert verify_presented_tensor_product(T16).verified && T16.decomposition.torsion_factors == BigInt[6]
println("B4: Z ⊗ Z/6Z ≅ Z/6Z")

# B5: (Z ⊕ Z/6Z) ⊗ (Z ⊕ Z/4Z) ≅ Z ⊕ Z/2Z ⊕ Z/4Z ⊕ Z/6Z (invariant factors: 2, 2, 12)
M_mix = finitely_presented_module(ring_matrix(Z, BigInt[0; 6;;]); name="Z⊕Z/6Z")
N_mix = finitely_presented_module(ring_matrix(Z, BigInt[0; 4;;]); name="Z⊕Z/4Z")
T_mix = presented_module_tensor_product(M_mix, N_mix)
@assert verify_presented_tensor_product(T_mix).verified
@assert T_mix.decomposition.free_rank == 1 && T_mix.decomposition.torsion_factors == BigInt[2, 2, 12]
println("B5: (Z⊕Z/6Z) ⊗ (Z⊕Z/4Z) ≅ Z ⊕ $(join(["Z/$(d)Z" for d in T_mix.decomposition.torsion_factors], " ⊕ "))")

# B6: Non-diagonal / redundant relation presentation of Z/6Z
M_red = finitely_presented_module(ring_matrix(Z, BigInt[6 12; 0 1]); name="Z/6Z_nondiag")
T_red = presented_module_tensor_product(M_red, Z4)
@assert verify_presented_tensor_product(T_red).verified
@assert T_red.decomposition.free_rank == 0 && T_red.decomposition.torsion_factors == BigInt[2]
println("B6: Non-diagonal redundant presentation Z/6Z_nondiag ⊗ Z/4Z ≅ Z/2Z")

# B7: Non-flatness counterexample: f(x)=2x on Z is injective, but f ⊗ id_{Z/2Z} == 0
f_mul2 = presented_module_hom(Z1, Z1, ring_matrix(Z, BigInt[2;;]); name="mul2")
f_tid = tensor_linear_map(f_mul2, identity_presented_hom(Z2))
@assert is_zero_tensor_linear_map(f_tid)
println("B7: Verified non-flatness: (2·id_Z) ⊗ id_{Z/2Z} is the zero map.")
println("Experiment B: PASS")
