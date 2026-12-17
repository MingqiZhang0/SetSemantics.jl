# Phase 5A Experiment F: Composite Quantum System Tensor Operator & Spectrum
using Algebra

println("=== Phase 5A Experiment F: Composite Quantum Operator ===")
Q = RationalDomain()
V = coordinate_vector_space(Q, 2; name="V_spin1")
W = coordinate_vector_space(Q, 2; name="W_spin2")
T = vector_space_tensor_product(V, W)
@assert vector_space_dimension(T.space).dimension == 4

BV, BW = canonical_basis(V), canonical_basis(W)
I2 = Any[1//1 0//1; 0//1 1//1]
h_V = as_sesquilinear(bilinear_form(V, I2; name="h_V"))
h_W = as_sesquilinear(bilinear_form(W, I2; name="h_W"))
h_T = tensor_sesquilinear_form(h_V, h_W; tensor_space=T)

H1 = linear_map_from_matrix(V, V, BV, BV, Any[1//1 0//1; 0//1 -1//1]; name="H1")
H2 = linear_map_from_matrix(W, W, BW, BW, Any[0//1 2//1; 2//1 0//1]; name="H2")
H  = composite_sum_operator(H1, H2; tensor_space=T, name="H")

@assert verify_tensor_adjoint(H1, H2, h_V, h_W; tensor_space=T).verified
spec = compute_form_operator_spectrum(H, h_T)
@assert spec.operator_properties.is_self_adjoint
@assert spec.used_positive_definite_gram
evals = sort([Int(e[1]) for e in spec.spectrum.exact_rational_eigenvalues])
@assert evals == [-3, -1, 1, 3]
println("Verified dim(V⊗W) = 4, H self-adjoint, exact spec(H) = $(evals).")

# Non-pure (entangled) state ψ = e1⊗f1 + e2⊗f2
psi = tensor_add(pure_tensor(T, BV.vectors[1], BW.vectors[1]),
                 pure_tensor(T, BV.vectors[2], BW.vectors[2]))
dec = check_pure_tensor_decomposable(psi)
@assert dec.status == :VERIFIED && dec.is_pure == false && dec.rank == 2
println("Verified ψ = e1⊗f1 + e2⊗f2 is non-pure (rank 2).")

# Non-standard basis on both V and W: verify self-adjointness and spectrum invariance
BV2 = extract_basis(V, Any[vector_add(V, BV.vectors[1], BV.vectors[2]), BV.vectors[2]]; labels=["u1", "u2"]).basis
BW2 = extract_basis(W, Any[vector_add(W, BW.vectors[1], BW.vectors[2]), BW.vectors[2]]; labels=["w1", "w2"]).basis
bc = tensor_basis_change(T, BV2, BW2)
h_T2 = change_basis_sesquilinear(h_T, bc.new_tensor_basis, bc.new_tensor_basis).transformed
spec2 = compute_form_operator_spectrum(H, h_T2)
@assert spec2.operator_properties.is_self_adjoint
evals2 = sort([Int(e[1]) for e in spec2.spectrum.exact_rational_eigenvalues])
@assert evals2 == [-3, -1, 1, 3]
println("Verified self-adjointness and spectrum invariance under non-standard tensor basis change: $(evals2).")
println("Experiment F: PASS")
