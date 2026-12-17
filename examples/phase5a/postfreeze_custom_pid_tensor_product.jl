# Phase 5A Post-Freeze Experiment G: Tensor Product over Custom PID F_25[t]
# Written AFTER src/ freeze — 0 production bytes modified.
using Algebra

println("=== Phase 5A Post-Freeze Experiment G: F_25[t] PID Tensor Product ===")
F5 = FiniteFieldPrimeDomain(5)
P_F5 = univariate_polynomial_ring(F5, :w)
f_irr = univariate_poly(P_F5, [3, 0, 1]) # w^2 - 2 irreducible over F_5
ext_F25 = algebraic_extension(F5, f_irr; name="F25_postfreeze_5a")
F25 = AlgebraicExtensionDomain(ext_F25)

Rt = univariate_polynomial_ring(F25, :t)
R_pid = polynomial_effective_pid(Rt)
z0 = ext_zero(ext_F25)
o1 = ext_one(ext_F25)
neg1 = coeff_neg(F25, o1)

# M = R/(t^2 - 1), N = R/((t - 1)^2)
p_M = univariate_poly(Rt, [neg1, z0, o1])           # t^2 - 1
t_minus_1 = univariate_poly(Rt, [neg1, o1])         # t - 1
t_plus_1  = univariate_poly(Rt, [o1, o1])           # t + 1
p_N = poly_mul(t_minus_1, t_minus_1)                # (t - 1)^2

M = finitely_presented_module(ring_matrix(R_pid, reshape([p_M], 1, 1)); name="F25[t]/(t^2-1)")
N = finitely_presented_module(ring_matrix(R_pid, reshape([p_N], 1, 1)); name="F25[t]/((t-1)^2)")

T = presented_module_tensor_product(M, N; name="M⊗N")
v_res = verify_presented_tensor_product(T)
@assert v_res.verified
@assert T.decomposition.free_rank == 0
@assert length(T.decomposition.torsion_factors) == 1
d1 = T.decomposition.torsion_factors[1]
@assert pid_are_associates(R_pid, d1, t_minus_1)
println("Verified M ⊗_{F25[t]} N ≅ F25[t]/(t - 1) (invariant factor associate to t - 1).")

# Non-trivial universal extension: b : M × N -> M = R/(t^2 - 1), b(1, 1) = (t + 1) mod (t^2 - 1)
b = bilinear_map_from_generator_values(M, N, M, reshape([[t_plus_1]], 1, 1); name="b_F25t")
b_bar = extend_bilinear_map(T, b)
@assert verify_tensor_factorization(T, b, b_bar).verified
println("Verified non-trivial universal extension b̄ : F25[t]/(t-1) → F25[t]/(t^2-1) sending 1 ↦ t + 1.")
println("Experiment G: PASS")
