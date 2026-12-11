# JMC-GEN4C User Example 2: Definition-Driven Clifford-Type Algebra Centralizer
# No Clifford-specific solver is used: only PresentedNCAlgebra + GEN4B + GEN4C generic solver.
using Algebra

println("=== JMC-GEN4C Example 2: Clifford-Type Algebra Centralizer [X, H] = 0 ===")

dom = RationalDomain()
A_g = nc_generator("A"; algebra_id="clifford_ex")
B_g = nc_generator("B"; algebra_id="clifford_ex")
I_p = gnc_one(dom)
A = gnc_gen(dom, A_g)
B = gnc_gen(dom, B_g)

rels = [
    nc_relation_eq("r1", "A^2 = I", A * A, I_p),
    nc_relation_eq("r2", "B^2 = I", B * B, I_p),
    nc_relation_eq("r3", "BA = -AB", B * A, -A * B),
]
pres = presented_nc_algebra("clifford_ex", "Clifford(A,B)", dom, [A_g, B_g], rels)
ord = DegLexOrder([A_g, B_g])
sys = build_rewrite_system(pres, ord)
comp = complete_rewrite_system(sys)
@assert comp.status == :COMPLETE && comp.certificate.is_confluent
cert = comp.certificate

# Verify normal word basis {I, A, B, AB}
irred = enumerate_irreducible_words(comp.system, 4)
println("Certified irreducible basis words: ", [word_string(w) for w in irred])
@assert length(irred) == 4

basis = [I_p, A, B, A * B]
X = linear_ansatz(comp.system, basis, ["x0", "x1", "x2", "x3"];
    name="X", basis_status=:certified_algebra_basis)

H = gnc_smul(Rational{BigInt}(2), A) + gnc_smul(Rational{BigInt}(3), B)
H_lifted = lift_nc_poly_to_scalar_poly(H)

# 1. Centralizer: [X, H] = 0
eq_comm = nc_equation("comm_XH", nc_commutator(X.expr, H_lifted), gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
res_comm = solve_equation_task(SolveTask(EquationSystem([eq_comm], X.unknowns, dom); goal=:centralizer, ansatz=X))
println("[X, H] = 0 status: ", res_comm.status, " | dim=", res_comm.solution_space.dimension, " | verified=", res_comm.verified)
println("Basis solutions: ", res_comm.ansatz_solution.basis_polys)
println("Completeness scope: ", res_comm.completeness_scope)
@assert res_comm.status == :PARAMETRIZED_ALL_SOLUTIONS && res_comm.solution_space.dimension == 2 && res_comm.verified

# Solutions re-enter computation: verify [v, H] == 0 and compute v^2
for bp in res_comm.ansatz_solution.basis_polys
    @assert decide_nc_equality(comp.system, nc_commutator(bp, H), gnc_zero(dom); cert=cert).decision == :EQUAL
    sq = normal_form(comp.system, bp * bp; cert=cert).polynomial
    println("  basis solution: ", bp, " | square = ", sq)
end

# 2. Anticommutator: {X, H} = 0
eq_anti = nc_equation("anti_XH", nc_anticommutator(X.expr, H_lifted), gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
res_anti = solve_equation_task(SolveTask(EquationSystem([eq_anti], X.unknowns, dom); ansatz=X))
println("{X, H} = 0 status: ", res_anti.status, " | dim=", res_anti.solution_space.dimension, " | verified=", res_anti.verified)
@assert res_anti.status == :PARAMETRIZED_ALL_SOLUTIONS && res_anti.solution_space.dimension == 2 && res_anti.verified

# 3. Joint system: [X, H] = 0 AND {X, H} = 0 => unique solution X = 0
res_joint = solve_equation_task(SolveTask(EquationSystem([eq_comm, eq_anti], X.unknowns, dom); ansatz=X))
println("[X, H]=0 & {X, H}=0 status: ", res_joint.status, " | particular=", res_joint.ansatz_solution.particular_poly, " | verified=", res_joint.verified)
@assert res_joint.status == :UNIQUE_SOLUTION && iszero(res_joint.ansatz_solution.particular_poly) && res_joint.verified

# 4. Inconsistent operator equation: [X, A] = I => NO_SOLUTION with Farkas witness
A_lifted = lift_nc_poly_to_scalar_poly(A)
eq_incons = nc_equation("incons_XA", nc_commutator(X.expr, A_lifted), gnc_one(ScalarPolyDomain()), comp.system; cert=cert)
res_incons = solve_equation_task(SolveTask(EquationSystem([eq_incons], X.unknowns, dom); ansatz=X))
println("[X, A] = I status: ", res_incons.status, " | verified=", res_incons.verified)
@assert res_incons.status == :NO_SOLUTION && res_incons.verified

# 5. Independent exact 2x2 matrix representation check: A = diag(1,-1), B = [0 1; 1 0]
M_I = Rational{BigInt}[1 0; 0 1]
M_A = Rational{BigInt}[1 0; 0 -1]
M_B = Rational{BigInt}[0 1; 1 0]
M_H = 2 * M_A + 3 * M_B
function eval_clifford_mat(p::GeneralNCPoly)
    acc = zeros(Rational{BigInt}, 2, 2)
    for (w, c) in p.terms
        mw = copy(M_I)
        for g in w
            mw = mw * (g == A_g ? M_A : M_B)
        end
        acc += c * mw
    end
    return acc
end
for bp in res_comm.ansatz_solution.basis_polys
    M_bp = eval_clifford_mat(bp)
    @assert M_bp * M_H - M_H * M_bp == zeros(Rational{BigInt}, 2, 2)
end
println("Independent 2x2 exact matrix verification PASSED.")
println("Example 2 PASSED.")
