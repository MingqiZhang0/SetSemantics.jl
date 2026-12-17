# Phase 5A Experiment C: Universal Property of Tensor Products
using Algebra

println("=== Phase 5A Experiment C: Tensor Universal Property ===")
Q = RationalDomain()
V = coordinate_vector_space(Q, 2; name="Q^2_L")
W = coordinate_vector_space(Q, 2; name="Q^2_R")
P = coordinate_vector_space(Q, 3; name="Q^3")
T = vector_space_tensor_product(V, W)
BP = canonical_basis(P)

# C1-C3: b((x1,x2),(y1,y2)) = (x1*y1, x1*y2 + x2*y1, x2*y2)
gv = Matrix{Any}(undef, 2, 2)
gv[1, 1] = reconstruct_vector(BP, Any[1//1, 0//1, 0//1])
gv[1, 2] = reconstruct_vector(BP, Any[0//1, 1//1, 0//1])
gv[2, 1] = reconstruct_vector(BP, Any[0//1, 1//1, 0//1])
gv[2, 2] = reconstruct_vector(BP, Any[0//1, 0//1, 1//1])
b = bilinear_map_from_generator_values(V, W, P, gv; name="b_mul")
b_bar = extend_bilinear_map(T, b)
@assert verify_tensor_factorization(T, b, b_bar).verified
b_rec = tensor_linear_map_to_bilinear(T, b_bar)
b_bar2 = extend_bilinear_map(T, b_rec)
@assert verify_tensor_extension_uniqueness(T, b_bar, b_bar2).verified
println("C1-C3: Verified universal extension, round-trip recovery, and uniqueness on Q^2 × Q^2 → Q^3.")

# C4-C5: Z/6Z × Z/4Z -> Z/8Z
Z = integer_effective_pid()
Z6 = finitely_presented_module(ring_matrix(Z, BigInt[6;;]); name="Z/6Z")
Z4 = finitely_presented_module(ring_matrix(Z, BigInt[4;;]); name="Z/4Z")
Z8 = finitely_presented_module(ring_matrix(Z, BigInt[8;;]); name="Z/8Z")
T64 = presented_module_tensor_product(Z6, Z4)
b_ok = bilinear_map_from_generator_values(Z6, Z4, Z8, reshape([BigInt[4]], 1, 1); name="b_4mod8")
L_ok = extend_bilinear_map(T64, b_ok)
@assert verify_tensor_factorization(T64, b_ok, L_ok).verified
println("C4: Verified descent b(1,1) = 4 mod 8 to Z/2Z → Z/8Z.")

rejected = let r = false
    try
        bilinear_map_from_generator_values(Z6, Z4, Z8, reshape([BigInt[2]], 1, 1); name="b_2mod8")
    catch e
        r = true
    end
    r
end
@assert rejected
println("C5: Correctly rejected invalid b(1,1) = 2 mod 8.")

# C6: Exhaustive finite bijection over F2: 16 bilinear maps <-> 16 linear functionals
F2 = FiniteFieldPrimeDomain(2)
VF = coordinate_vector_space(F2, 2; name="F2^2_L")
WF = coordinate_vector_space(F2, 2; name="F2^2_R")
PF = coordinate_vector_space(F2, 1; name="F2")
TF = vector_space_tensor_product(VF, WF)
BPF = canonical_basis(PF)
seen = Set{Any}()
for mask in 0:15
    bits = [(mask >> k) & 1 for k in 0:3]
    gvm = Matrix{Any}(undef, 2, 2)
    for i in 1:2, j in 1:2
        gvm[i, j] = reconstruct_vector(BPF, Any[bits[tensor_pair_index(i, j, 2)]])
    end
    bf = bilinear_map_from_generator_values(VF, WF, PF, gvm)
    lf = extend_bilinear_map(TF, bf)
    @assert verify_tensor_factorization(TF, bf, lf).verified
    push!(seen, tuple(lf.matrix_lift...))
end
@assert length(seen) == 16
println("C6: Verified exhaustive 16-to-16 bijection Hom(F2^2 ⊗ F2^2, F2) ≅ Bil(F2^2, F2^2; F2).")
println("Experiment C: PASS")
