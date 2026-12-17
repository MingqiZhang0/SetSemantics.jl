# Phase 4D — Example C: Forms Over Different Fields (Q positive-definite, Q indefinite, F5 isotropic, F2 alternating)
using Algebra

# C1: Q positive-definite G = [2 1; 1 2]
Q = RationalDomain()
V_Q = coordinate_vector_space(Q, 2; name="Q^2")
B_pd = bilinear_form(V_Q, Rational{BigInt}[2 1; 1 2]; name="G_pd")
@assert qualify_inner_product_space(B_pd).status == :VERIFIED_INNER_PRODUCT
@assert gram_schmidt_orthogonalize(B_pd, Any[Rational{BigInt}[1, 0], Rational{BigInt}[0, 1]]).verified
@assert orthogonal_projection(B_pd, span_subspace(V_Q, Any[Rational{BigInt}[1, 0]])).verified

# C2: Q indefinite G = [1 0; 0 -1]
B_ind = bilinear_form(V_Q, Rational{BigInt}[1 0; 0 -1]; name="G_ind")
@assert qualify_inner_product_space(B_ind).status == :REJECTED_NOT_POSITIVE_DEFINITE
q_ind = quadratic_form_from_bilinear(B_ind)
@assert is_isotropic_vector(q_ind, Rational{BigInt}[1, 1]).is_isotropic
U_iso = span_subspace(V_Q, Any[Rational{BigInt}[1, 1]]; name="U_iso")
oc_iso = orthogonal_complement(B_ind, U_iso)
@assert oc_iso.verified && !oc_iso.is_orthogonal_direct_sum
@assert orthogonal_projection(B_ind, U_iso).status == :DEGENERATE_RESTRICTION

# C3: F5 form G = I_2 (nondegenerate yet isotropic with (1, 2))
F5 = FiniteFieldPrimeDomain(5)
V_F5 = coordinate_vector_space(F5, 2; name="F5^2")
B_F5 = bilinear_form(V_F5, [1 0; 0 1]; name="I_F5")
@assert inspect_bilinear_properties(B_F5).is_nondegenerate
@assert is_isotropic_vector(quadratic_form_from_bilinear(B_F5), Any[BigInt(1), BigInt(2)]).is_isotropic

# C4: F2 alternating form G = [0 1; 1 0] (char 2 guard)
F2 = FiniteFieldPrimeDomain(2)
V_F2 = coordinate_vector_space(F2, 2; name="F2^2")
B_F2 = bilinear_form(V_F2, [0 1; 1 0]; name="ω_F2")
props_F2 = inspect_bilinear_properties(B_F2)
@assert props_F2.is_alternating && props_F2.is_symmetric && props_F2.is_nondegenerate
@assert recover_symmetric_bilinear(quadratic_form_from_bilinear(B_F2)).status == :UNSUPPORTED_CHAR_2

println("Example C PASS: C1(Q pd), C2(Q indef), C3(F5 nondeg+iso), C4(F2 alt+char2 guard) all verified")
