# Algebra Phase 4B — Strict Post-Freeze Unknown User Space Experiment
#
# User-defined mathematical space NEVER seen during production development:
#   K = F_3[α] / (α² + 1) ≅ F_9  (verified irreducible via Phase 3D)
#   V = { p ∈ K[x] : deg(p) ≤ 3, p(1) = 0 }
#   T(p) = (x - 1) * p'(x)  (characteristic 3 differential operator)
#
# Zero modifications to Algebra.jl/src/**!

using Algebra

println("=== Phase 4B Post-Freeze Experiment: K = F_3[α]/(α²+1), V = {p ∈ K[x]: deg≤3, p(1)=0} ===")

# 1. Construct K = F_3[α]/(α² + 1) via Phase 3D irreducibility verification
F3 = FiniteFieldPrimeDomain(3)
PR_alpha = univariate_polynomial_ring(F3, :α)
α_poly = generator(PR_alpha)
mod_poly = α_poly^2 + poly_one(PR_alpha)
irr = check_irreducibility(mod_poly)
@assert irr.status == :IRREDUCIBLE "α² + 1 must be irreducible over F_3"
K_ext = algebraic_extension(F3, mod_poly; irreducibility_evidence=irr, name="F_9", generator_name=:α)
K_dom = effective_coefficient_domain(K_ext)
K_ring = effective_scalar_ring(K_dom)
println("Constructed field K = F_3[α]/(α²+1) of order $(coeff_order(K_dom)) (char $(coeff_characteristic(K_dom))).")

# 2. Construct ambient polynomial ring K[x] and user-defined constrained space V
PR_x = univariate_polynomial_ring(K_dom, :x)
x = generator(PR_x)
one_K = coeff_one(K_dom)
u = x - poly_one(PR_x)
u2 = u^2
u3 = u^3

# User defines V = {p ∈ K[x] : deg(p) ≤ 3, p(1) = 0} with faithful coefficient coordinates
V_mod = effective_left_module(
    K_ring, "V_vanishing_at_1";
    is_complete_finite = false,
    is_valid = p -> (p isa UnivariatePolynomial && p.ring == PR_x &&
                     (iszero(p) || poly_degree_or_neg_inf(p) <= 3) &&
                     coeff_iszero(K_dom, foldl((a, b) -> coeff_add(K_dom, a, b), [poly_coeff(p, k) for k in 0:3]; init=coeff_zero(K_dom)))),
    eq_decider = (p, q) -> (p == q ? :EQUAL : :NOT_EQUAL),
    add = (p, q) -> p + q,
    neg = p -> -p,
    zero = poly_zero(PR_x),
    action = (a, p) -> poly_const(PR_x, coeff_coerce(K_dom, a)) * p,
    kind = :user_custom_polynomial_space,
    verify = false
)

# Faithful coordinate embedding into K^4 (monomial coefficients 1, x, x^2, x^3)
C_K = coeff_type(K_dom)
V_emb = effective_vector_space(
    V_mod;
    representation = faithful_embedding_representation(
        p -> C_K[poly_coeff(p, k) for k in 0:3], 4;
        description = "Faithful monomial coefficient embedding V → K^4"
    ),
    name = "V_vanishing_at_1"
)

# 3. Automatic basis extraction from redundant generators {u, u^2, u^3, u+u^2, u^2+u^3}
gens = Any[u, u2, u3, u + u2, u2 + u3]
ex = extract_basis(V_emb, gens; scope=:full_space)
@assert ex.verified
@assert length(ex.basis) == 3
@assert all(b -> b isa UnivariatePolynomial, ex.basis.vectors)
println("Extracted verified basis of dim $(length(ex.basis)) from $(length(gens)) generators (original polynomials preserved!).")

# Attach extracted global basis to V for full operator/quotient analysis
B_V_vecs = ex.basis.vectors
V = effective_vector_space(
    V_mod;
    representation = global_basis_representation(
        B_V_vecs,
        p -> basis_coordinates(ex.basis, p).coordinates,
        cs -> reconstruct_vector(ex.basis, cs);
        basis_labels = ["u", "u^2", "u^3"]
    ),
    dimension_status = :KNOWN_FINITE,
    known_dimension = 3,
    name = "V_vanishing_at_1"
)
B_V = canonical_basis(V)

# 4. Subspace sum, intersection & Grassmann formula
U1 = span_subspace(V, Any[u, u2]; name="span(u, u^2)")
U2 = span_subspace(V, Any[u2, u3]; name="span(u^2, u^3)")
gr = verify_grassmann_formula(U1, U2)
@assert gr.verified && gr.dim_U == 2 && gr.dim_W == 2 && gr.dim_intersection == 1 && gr.dim_sum == 3
println("Grassmann verified: dim(U1+U2) + dim(U1∩U2) = $(gr.dim_sum) + $(gr.dim_intersection) = $(gr.dim_U) + $(gr.dim_W).")

# 5. User-defined linear operator T(p) = (x - 1) * p'(x) in char 3
T = effective_linear_map(V, V, p -> u * poly_derivative(p);
    name="T_euler_char3", qualification=:algebraic_derivation)

M_T = linear_map_matrix(T; domain_basis=B_V, codomain_basis=B_V).matrix
println("Matrix of T(p) = (x-1)p'(x) in (u, u^2, u^3):")
display(M_T); println()

# 6. Complete kernel, image, quotient V/ker(T) ≅ im(T) & Rank-Nullity
rn = verify_rank_nullity_and_first_isomorphism(T)
@assert rn.verified
@assert rn.rank == 2
@assert rn.nullity == 1
@assert rn.dim_quotient == 2
@assert rn.isomorphism_verified
@assert subspace_contains(rn.kernel, u3).in_subspace === true
@assert subspace_contains(rn.image, u).in_subspace === true
@assert subspace_contains(rn.image, u2).in_subspace === true
println("Rank-Nullity & First Isomorphism verified: dim V = $(rn.dim_domain) = $(rn.rank) + $(rn.nullity).")
println("ker(T) = span($(rn.kernel.basis.vectors[1])) (dim 1), im(T) dim = $(rn.rank).")

# 7. Invariant subspace U = ker(T) = span(u^3)
inv_u = check_operator_invariant_subspace(T, rn.kernel)
@assert inv_u.is_invariant && inv_u.verified
println("Invariant subspace ker(T) verified; block_upper_triangular=$(inv_u.is_block_upper_triangular), block_diagonal=$(inv_u.is_block_diagonal).")

# 8. Reuse GEN4D exact_eigenspace over K = F_9 + reconstruct eigenvectors in original polynomials!
println("GEN4D exact eigenspaces over F_9 (reconstructed as original polynomials in V):")
for lam_int in (0, 1, 2)
    lam = coeff_coerce(K_dom, lam_int)
    es = exact_eigenspace(M_T, lam, K_dom)
    @assert es.verified && es.is_eigenvalue && es.geometric_multiplicity == 1
    ev_poly = reconstruct_vector(B_V, es.basis_vectors[1])
    @assert vector_eq(V, T(ev_poly), vector_scale(V, lam, ev_poly)) == :EQUAL
    println("  λ = $(lam) => $(ev_poly) (verified T(v) = λv)")
end

println("=== POST-FREEZE EXPERIMENT PASSED 100% ===")
