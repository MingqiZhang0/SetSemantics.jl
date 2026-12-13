# Algebra Phase 4C — Post-Freeze P0 Generality Experiment:
# Unknown Coefficient Field K = F_5[α]/(α^2 + 2) ≅ F_25, Polynomial PID R = K[t],
# 3×4 Scrambled Matrix A, Generic SNF, Finitely Presented Module M = R^3 / im(A)
#
# Zero production code modifications after freeze!

using Algebra

println("=== Phase 4C Post-Freeze P0 Experiment: F_25[t]-Module ===")

# 1. Construct K = F_5[α]/(α^2 + 2) via Phase 3D algebraic_extension
F5 = FiniteFieldPrimeDomain(5)
F5_a = univariate_polynomial_ring(F5, :α)
α_poly = generator(F5_a)
min_poly = poly_add(poly_mul(α_poly, α_poly), poly_const(F5_a, BigInt(2))) # α^2 + 2
irr_ev = check_irreducibility(min_poly)
@assert irr_ev.status == :IRREDUCIBLE "α^2 + 2 must be irreducible over F_5"

ext = algebraic_extension(F5, min_poly; irreducibility_evidence=irr_ev, name="F_25")
K = AlgebraicExtensionDomain(ext)
α = extension_generator(ext)

# 2. Construct R = K[t] via Phase 3C + Phase 4C generic polynomial_effective_pid
Kt = univariate_polynomial_ring(K, :t)
R = polynomial_effective_pid(Kt)
t = generator(Kt)
α_const = poly_const(Kt, α)
one_t = poly_one(Kt)

# 3. Target diagonal D = diag(d_1, d_2, 0) of size 3×4
d1 = poly_add(t, α_const)                                        # t + α
d2 = poly_mul(poly_mul(d1, d1), poly_add(t, one_t))              # (t + α)^2 (t + 1)
D_target = ring_diag_matrix(R, [d1, d2], 3, 4)

# 4. Scramble D_target with nontrivial unimodular row/col operations to produce A
A = copy(D_target)
apply_elementary_op!(A, elem_row_add(R, 1, 2, poly_add(t, one_t)))
apply_elementary_op!(A, elem_row_add(R, 3, 1, α_const))
apply_elementary_op!(A, elem_col_add(R, 2, 1, one_t))
apply_elementary_op!(A, elem_col_add(R, 4, 2, t))
apply_elementary_op!(A, elem_col_swap(R, 1, 3))

# 5. Run generic Smith Normal Form on A (solver sees ONLY A!)
snf = smith_normal_form(A)
@assert snf.status == :VERIFIED
@assert verify_smith_normal_form(snf).verified
@assert snf.rank == 2
@assert snf.invariant_factors == [d1, d2]

# 6. Decompose M = R^3 / im(A) ≅ R ⊕ R/(d_1) ⊕ R/(d_2)
M = finitely_presented_module(A; name="F25_t_mod", snf=snf)
dec = decompose_presented_module(M)
@assert dec.free_rank == 1
@assert dec.torsion_factors == [d1, d2]
@assert verify_module_decomposition(dec).verified

torsion_k_dim = sum(poly_degree(f) for f in dec.torsion_factors)
@assert torsion_k_dim == 4
println("Verified M ≅ K[t] ⊕ K[t]/(d1) ⊕ K[t]/(d2) over F_25[t]!")
println("  Free rank = $(dec.free_rank), torsion K-dim = $(torsion_k_dim) (25^4 = $(25^4) elements, not enumerated).")
println("  SNF ops = $(snf.op_count), GCD steps = $(snf.gcd_steps). PASS!")
