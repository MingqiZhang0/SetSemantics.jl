# Algebra Phase 4A Example — External/Internal Direct Sums & Non-Split Short Exact Sequence
using Algebra

println("=== Phase 4A Example: Direct Sums & Non-Split Short Exact Sequence ===")
Z4 = zmod_scalar_ring(4)
Z2 = zmod_scalar_ring(2)
M_Z4 = regular_left_module(Z4)
M_Z2 = restrict_scalars(regular_left_module(Z2), Z4, r -> mod(r, 2); name="Z2_over_Z4")

DS = external_direct_sum(M_Z4, M_Z2)
@assert DS.identities_verified
@assert module_scalar_ring(DS.direct_sum).ring_id == Z4.ring_id

# Non-split SES: 0 → ℤ/2ℤ —(1↦2)→ ℤ/4ℤ —(mod 2)→ ℤ/2ℤ → 0
i_hom = effective_module_hom(M_Z2, M_Z4, a -> mod(2 * a, 4); name="i")
q_hom = effective_module_hom(M_Z4, M_Z2, a -> mod(a, 2); name="q")
@assert check_short_exact_sequence(i_hom, q_hom).is_exact
sp = check_right_splitting(q_hom)
@assert sp.status == :DOES_NOT_SPLIT && sp.splits == false
println("Direct sum identities verified; 0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0 exact & provably DOES NOT SPLIT: PASS")
