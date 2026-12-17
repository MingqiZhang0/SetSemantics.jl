# Phase 4D — Example B: PID Module Duality & Reflexivity (M = Z ⊕ Z/6Z, Z/6Z, Z^2)
using Algebra

Z = integer_effective_pid()

# 1. Mixed module M = Z ⊕ Z/6Z
M_mixed = finitely_presented_module(ring_matrix(Z, BigInt[0; 6;;]); name="Z⊕Z/6Z")
bid_mixed = pid_biduality_analysis(M_mixed)
@assert bid_mixed.dual.verified && bid_mixed.dual.dual_rank == 1
@assert bid_mixed.double_dual.dual_rank == 1
@assert bid_mixed.torsion_in_kernel && !bid_mixed.is_reflexive

# 2. Pure torsion module M = Z/6Z
M_tor = finitely_presented_module(ring_matrix(Z, BigInt[6;;]); name="Z/6Z")
bid_tor = pid_biduality_analysis(M_tor)
@assert bid_tor.dual.verified && bid_tor.dual.dual_rank == 0
@assert !bid_tor.is_reflexive

# 3. Free module M = Z^2
M_free = finitely_presented_module(ring_matrix(Z, Matrix{BigInt}(undef, 2, 0)); name="Z^2")
bid_free = pid_biduality_analysis(M_free)
@assert bid_free.dual.verified && bid_free.dual.dual_rank == 2
@assert bid_free.is_reflexive

println("Example B PASS: rank((Z⊕Z/6Z)*)=1 (non-reflexive), rank((Z/6Z)*)=0 (non-reflexive), rank((Z^2)*)=2 (reflexive)")
