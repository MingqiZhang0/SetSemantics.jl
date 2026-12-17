# Phase 5A Experiment D: Canonical Isomorphisms, Functoriality & Coherence
using Algebra

println("=== Phase 5A Experiment D: Canonical Isomorphisms & Coherence ===")
Q = RationalDomain()
A = coordinate_vector_space(Q, 2; name="A")
B = coordinate_vector_space(Q, 3; name="B")
C = coordinate_vector_space(Q, 2; name="C")
D = coordinate_vector_space(Q, 2; name="D")

@assert tensor_commutativity_iso(A, B).verified
@assert tensor_associativity_iso(A, B, C).verified
@assert tensor_left_unit_iso(A).verified
@assert tensor_right_unit_iso(A).verified
@assert tensor_left_distributivity_iso(A, B, C).verified
@assert tensor_right_distributivity_iso(A, B, C).verified
println("Verified commutativity, associativity, left/right units, left/right distributivity on vector spaces.")

@assert verify_pentagon_coherence(A, B, C, D).verified
@assert verify_triangle_coherence(A, B).verified
@assert verify_hexagon_coherence(A, B, C).verified
println("Verified Pentagon, Triangle, and Hexagon coherence diagrams.")

# Presented torsion modules
Z = integer_effective_pid()
Z6 = finitely_presented_module(ring_matrix(Z, BigInt[6;;]); name="Z/6Z")
Z4 = finitely_presented_module(ring_matrix(Z, BigInt[4;;]); name="Z/4Z")
Z2 = finitely_presented_module(ring_matrix(Z, BigInt[2;;]); name="Z/2Z")
@assert tensor_commutativity_iso(Z6, Z4).verified
@assert tensor_associativity_iso(Z6, Z4, Z2).verified
@assert tensor_left_distributivity_iso(Z6, Z4, Z2).verified
println("Verified commutativity, associativity, and distributivity on torsion PID modules.")
println("Experiment D: PASS")
