# Phase 4D — Post-Freeze Experiment F: User-Defined 5-Dimensional Form Space over Q
# Written strictly AFTER freezing src/ — 0 production lines modified.
using Algebra

Q = RationalDomain()
V5 = coordinate_vector_space(Q, 5; name="User5D_Q")

# Non-standard basis of Q^5 (upper-triangular shear)
B5_vecs = Any[
    Rational{BigInt}[1, 0, 0, 0, 0],
    Rational{BigInt}[1, 1, 0, 0, 0],
    Rational{BigInt}[0, 1, 1, 0, 0],
    Rational{BigInt}[0, 0, 1, 1, 0],
    Rational{BigInt}[0, 0, 0, 1, 1],
]
B5 = extract_basis(V5, B5_vecs; scope=:full_space).basis

# 1. Dual space & dual basis
V5s = construct_dual_space(V5; basis=B5, name="User5D_Q*")
@assert V5s.verified && verify_dual_basis(V5s).passed

# 2. 2D subspace & 3D annihilator
U = span_subspace(V5, Any[B5_vecs[1], B5_vecs[3]]; name="U_5D_2")
ann = construct_annihilator(U, V5s)
@assert ann.verified && ann.dim_annihilator == 3

# 3. User-defined positive-definite symmetric form G in basis B5 (tridiagonal SPD)
G5 = Rational{BigInt}[
    3 1 0 0 0;
    1 3 1 0 0;
    0 1 3 1 0;
    0 0 1 3 1;
    0 0 0 1 3
]
B_form = bilinear_form(V5, G5; basis=B5, name="G5_user")
@assert inspect_bilinear_properties(B_form).is_symmetric
@assert inspect_bilinear_properties(B_form).is_nondegenerate
@assert qualify_inner_product_space(B_form).status == :VERIFIED_INNER_PRODUCT

# 4. Orthogonal complement & orthogonal projection onto U
oc = orthogonal_complement(B_form, U)
@assert oc.verified && oc.dimension == 3 && oc.is_orthogonal_direct_sum
proj = orthogonal_projection(B_form, U)
@assert proj.status == :VERIFIED && proj.verified

# 5. User-defined operator T = P_U (orthogonal projection) -> self-adjoint, normal, idempotent + spectrum
props_T = inspect_operator_adjoint_properties(proj.projection, B_form)
@assert props_T.is_self_adjoint && props_T.is_normal && props_T.is_orthogonal_projection
spec = compute_form_operator_spectrum(proj.projection, B_form)
@assert spec.used_positive_definite_gram
evals = sort(real.(spec.spectrum.numeric_eigenvalues))
# Eigenvalues of a rank-2 projection on a 5D space are {0, 0, 0, 1, 1}
@assert count(λ -> isapprox(λ, 0.0; atol=1e-9), evals) == 3
@assert count(λ -> isapprox(λ, 1.0; atol=1e-9), evals) == 2

println("Experiment F PASS: 5D user space, dual/annihilator dim=3, SPD form, U^perp dim=3, orthogonal projection & spectrum {0,0,0,1,1} verified")
