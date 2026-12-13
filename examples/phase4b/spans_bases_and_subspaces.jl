# Algebra Phase 4B — Spans, Basis Extraction, Basis Extension & Subspace Operations
using Algebra

Q = RationalDomain()
qvec(xs...) = Any[Rational{BigInt}(x) for x in xs]

V3 = coordinate_vector_space(Q, 3; name="Q^3")
v1, v2, v3 = qvec(1, 0, 1), qvec(0, 1, 1), qvec(1, 1, 2)
rel = solve_linear_relations(V3, Any[v1, v2, v3])
@assert rel.status == :DEPENDENT && rel.rank == 2 && rel.nullity == 1 && rel.verified
ex = extract_basis(V3, Any[v1, v2, v3])
@assert ex.verified && length(ex.basis) == 2

ext = extend_basis(V3, Any[qvec(1, 1, 0)], canonical_basis(V3).vectors)
@assert ext.verified && length(ext.basis) == 3

V4 = coordinate_vector_space(Q, 4; name="Q^4")
U = span_subspace(V4, Any[qvec(1, 0, 1, 0), qvec(0, 1, 1, 0)]; name="U")
W = span_subspace(V4, Any[qvec(1, 1, 2, 0), qvec(0, 0, 0, 1)]; name="W")
gr = verify_grassmann_formula(U, W)
@assert gr.verified && gr.dim_intersection == 1 && gr.dim_sum == 3
println("Spans, bases, extension & Grassmann example PASSED!")
