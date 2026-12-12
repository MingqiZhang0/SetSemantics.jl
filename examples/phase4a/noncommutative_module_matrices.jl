# Algebra Phase 4A Example — Noncommutative Matrix Ring M₂(𝔽₂) Modules & Matrix Realizations
using Algebra

println("=== Phase 4A Example: Noncommutative M₂(𝔽₂) Modules & Matrix Realizations ===")
M2F2 = matrix_ring_2x2_f2()
L_M2 = regular_left_module(M2F2)
E12 = (0, 1, 0, 0); E21 = (0, 0, 1, 0); I2 = M2F2.one; Z0 = M2F2.zero

# T(X) = X * E12 is left M₂(𝔽₂)-linear; U(X) = E12 * X is NOT!
T = effective_module_hom(L_M2, L_M2, X -> M2F2.mul(X, E12); name="T_XE12")
U = effective_module_hom(L_M2, L_M2, X -> M2F2.mul(E12, X); name="U_E12X")
@assert T.evidence.status == :VERIFIED
@assert U.evidence.status == :REFUTED

# Left free module M₂(𝔽₂)² uses :left_row_coordinate; right free module uses :right_column_coordinate
F2L = free_left_module(M2F2, 2)
S_L = extend_generator_map(F2L, F2L, [Any[E12, I2], Any[Z0, E21]]; verify_finite=false).hom
T_L = extend_generator_map(F2L, F2L, [Any[E21, Z0], Any[I2, E12]]; verify_finite=false).hom
mr_SL = matrix_realization(S_L; convention=:left_row_coordinate)
mr_TL = matrix_realization(T_L; convention=:left_row_coordinate)
@assert compose_matrix_realizations(mr_TL, mr_SL).agrees_with_composition
println("Noncommutative M₂(𝔽₂) left/right action order & :left_row_coordinate composition verified: PASS")
