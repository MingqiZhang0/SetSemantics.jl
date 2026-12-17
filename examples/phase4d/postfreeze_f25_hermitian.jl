# Phase 4D — Post-Freeze Experiment E: F_25 Hermitian Space with Non-Trivial Frobenius Involution σ(a) = a^5
# Written strictly AFTER freezing src/ — 0 production lines modified.
using Algebra

F5 = FiniteFieldPrimeDomain(5)
P_F5 = univariate_polynomial_ring(F5, :t)
# t^2 - 2 = t^2 + 3 is irreducible over F_5 (2 is a quadratic non-residue mod 5)
f_irr = univariate_poly(P_F5, [3, 0, 1])
ext_F25 = algebraic_extension(F5, f_irr; name="F25_postfreeze")
F25 = AlgebraicExtensionDomain(ext_F25)

# Complete enumeration of all 25 elements of F_25
f25_elts = [ext_element(ext_F25, [a, b]) for a in 0:4 for b in 0:4]
pow5(x) = begin
    x2 = coeff_mul(F25, x, x)
    x4 = coeff_mul(F25, x2, x2)
    coeff_mul(F25, x4, x)
end

σ = coefficient_involution(F25, pow5; name="Frob_5", elements=f25_elts)
@assert σ.status == :VERIFIED_EXHAUSTIVE && !σ.is_identity

# 3-dimensional vector space over F_25 with nondegenerate Hermitian pairing
V3 = coordinate_vector_space(F25, 3; name="F25^3")
ω = ext_element(ext_F25, [0, 1])
z0 = ext_zero(ext_F25)
o1 = ext_one(ext_F25)
G = [o1    ω      z0;
     σ(ω)  o1     z0;
     z0    z0     o1]

h = sesquilinear_form(V3, G, σ; name="h_F25_3D")
props = inspect_sesquilinear_properties(h)
@assert props.is_hermitian && props.is_nondegenerate && props.verified

# Must NOT be treated as a real positive-definite inner product
@assert qualify_inner_product_space(h).status == :UNSUPPORTED_DOMAIN

# Orthogonal complement of U = span{e_1}
e1 = V3.representation.basis_elements[1]
U = span_subspace(V3, Any[e1]; name="U_e1")
oc = orthogonal_complement(h, U)
@assert oc.verified && oc.dimension == 2

# Adjoint of a nontrivial operator T on F_25^3
A_T = [o1  z0  ω;
       z0  o1  z0;
       z0  z0  o1]
T = linear_map_from_matrix(V3, V3, canonical_basis(V3), canonical_basis(V3), A_T; name="T_F25")
adj = compute_adjoint(T, h)
@assert adj.status == :UNIQUE_ADJOINT && adj.verified

println("Experiment E PASS: F_25 Frobenius involution exhaustively verified (25 elts), 3D Hermitian form, U^perp dim=2, unique adjoint verified, inner-product refused cleanly")
