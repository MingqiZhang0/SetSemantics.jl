# JMC-GEN4C User Example 4: Two-Mode CAR Fermion Heisenberg Equations & Conserved Operators
# Reuses GEN4B CAR presentation + GEN4C generic operator representation & linear solver.
using Algebra

println("=== JMC-GEN4C Example 4: 2-Mode CAR Heisenberg Equations & Conserved Operators ===")

dom = RationalDomain()
c1g = nc_generator("c1"; algebra_id="car2")
c2g = nc_generator("c2"; algebra_id="car2")
d1g = nc_generator("d1"; algebra_id="car2")
d2g = nc_generator("d2"; algebra_id="car2")
gens = [c1g, c2g, d1g, d2g]

Ip = gnc_one(dom)
c1 = gnc_gen(dom, c1g); c2 = gnc_gen(dom, c2g)
d1 = gnc_gen(dom, d1g); d2 = gnc_gen(dom, d2g)

rels = [
    nc_relation_eq("c1c1", "c1^2=0", c1*c1, gnc_zero(dom)),
    nc_relation_eq("c2c2", "c2^2=0", c2*c2, gnc_zero(dom)),
    nc_relation_eq("d1d1", "d1^2=0", d1*d1, gnc_zero(dom)),
    nc_relation_eq("d2d2", "d2^2=0", d2*d2, gnc_zero(dom)),
    nc_relation_eq("c2c1", "c2c1=-c1c2", c2*c1, -c1*c2),
    nc_relation_eq("d2d1", "d2d1=-d1d2", d2*d1, -d1*d2),
    nc_relation_eq("d1c1", "d1c1=I-c1d1", d1*c1, Ip - c1*d1),
    nc_relation_eq("d1c2", "d1c2=-c2d1", d1*c2, -c2*d1),
    nc_relation_eq("d2c1", "d2c1=-c1d2", d2*c1, -c1*d2),
    nc_relation_eq("d2c2", "d2c2=I-c2d2", d2*c2, Ip - c2*d2),
]
pres = presented_nc_algebra("car2", "CAR(2)", dom, gens, rels)
ord = DegLexOrder(gens) # c1 < c2 < d1 < d2
sys = build_rewrite_system(pres, ord)
comp = complete_rewrite_system(sys)
@assert comp.status == :COMPLETE && comp.certificate.is_confluent
cert = comp.certificate

# 1. Quadratic Hamiltonian H = ε1 d1c1 + ε2 d2c2 + t d1c2 + s d2c1
ε1, ε2, t, s = Rational{BigInt}(2), Rational{BigInt}(3), Rational{BigInt}(5), Rational{BigInt}(7)
H = gnc_smul(ε1, d1*c1) + gnc_smul(ε2, d2*c2) + gnc_smul(t, d1*c2) + gnc_smul(s, d2*c1)

basis_nambu = [c1, c2, d1, d2]
rep = linear_operator_representation(x -> nc_commutator(x, H), basis_nambu, comp.system; cert=cert)
println("Quadratic H representation status: ", rep.status, " | verified=", rep.verified)
println("M = ", rep.matrix)
expected_M = Rational{BigInt}[
    ε1  t   0   0;
    s  ε2   0   0;
    0   0 -ε1  -s;
    0   0  -t -ε2
]
@assert rep.status == :CLOSED && rep.verified && rep.matrix == expected_M

# 2. Pairing Hamiltonian H_total = H + Δ d1 d2 + Γ c2 c1
Δ, Γ = Rational{BigInt}(11), Rational{BigInt}(13)
H_pair = gnc_smul(Δ, d1*d2) + gnc_smul(Γ, c2*c1)
H_total = H + H_pair
rep_pair = linear_operator_representation(x -> nc_commutator(x, H_total), basis_nambu, comp.system; cert=cert)
println("Pairing H_total status: ", rep_pair.status, " | verified=", rep_pair.verified)
expected_M_total = Rational{BigInt}[
    ε1   t   0   Δ;
    s   ε2  -Δ   0;
    0   -Γ -ε1  -s;
    Γ    0  -t -ε2
]
@assert rep_pair.status == :CLOSED && rep_pair.verified && rep_pair.matrix == expected_M_total

# 3. Non-closed interacting Hamiltonian H_int = U n1 n2
U = Rational{BigInt}(4)
H_int = gnc_smul(U, d1*c1*d2*c2)
rep_int = linear_operator_representation(x -> nc_commutator(x, H + H_int), basis_nambu, comp.system; cert=cert)
println("Interacting H + U n1 n2 status: ", rep_int.status, " | missing_directions=", length(rep_int.missing_directions))
@assert rep_int.status == :NOT_CLOSED && !isempty(rep_int.missing_directions)

# 4. Quadratic conserved operator search: H_cons = 2 d1c1 + 3 d2c2 + d1c2 + d2c1
H_cons = gnc_smul(Rational{BigInt}(2), d1*c1) + gnc_smul(Rational{BigInt}(3), d2*c2) + d1*c2 + d2*c1
quad_basis = [Ip, d1*c1, d1*c2, d2*c1, d2*c2]
X_quad = linear_ansatz(comp.system, quad_basis, ["x0", "x1", "x2", "x3", "x4"];
    name="X_quad", basis_status=:certified_subspace_basis,
    scope_description="span{I, d1c1, d1c2, d2c1, d2c2} in CAR(2)")
eq_cons = nc_equation("comm_quad", nc_commutator(X_quad.expr, lift_nc_poly_to_scalar_poly(H_cons)),
    gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
res_cons = solve_equation_task(SolveTask(EquationSystem([eq_cons], X_quad.unknowns, dom); goal=:centralizer, ansatz=X_quad))
println("Quadratic centralizer status: ", res_cons.status, " | dim=", res_cons.solution_space.dimension, " | verified=", res_cons.verified)
@assert res_cons.status == :PARAMETRIZED_ALL_SOLUTIONS && res_cons.solution_space.dimension == 3 && res_cons.verified

# Verify I, N = d1c1 + d2c2, and H_cons all lie in the solution span
N_op = d1*c1 + d2*c2
sol_polys = res_cons.ansatz_solution.basis_polys
for target_op in [Ip, N_op, H_cons]
    cr = solve_coordinates(target_op, sol_polys, comp.system; cert=cert)
    @assert cr.status == :UNIQUE_COORDINATES && cr.verified
end
println("Verified I, N, and H_cons all lie in the 3D centralizer span!")

# 5. Independent 4x4 Jordan-Wigner matrix verification of M_total
# Basis: |00>, |10>, |01>, |11>
JW_c1 = Rational{BigInt}[0 1 0 0; 0 0 0 0; 0 0 0 1; 0 0 0 0]
JW_c2 = Rational{BigInt}[0 0 1 0; 0 0 0 -1; 0 0 0 0; 0 0 0 0]
JW_d1 = Matrix(transpose(JW_c1))
JW_d2 = Matrix(transpose(JW_c2))
JW_I  = Rational{BigInt}[1 0 0 0; 0 1 0 0; 0 0 1 0; 0 0 0 1]
JW_H_total = ε1*(JW_d1*JW_c1) + ε2*(JW_d2*JW_c2) + t*(JW_d1*JW_c2) + s*(JW_d2*JW_c1) + Δ*(JW_d1*JW_d2) + Γ*(JW_c2*JW_c1)
JW_ops = [JW_c1, JW_c2, JW_d1, JW_d2]
for i in 1:4
    lhs_m = JW_ops[i] * JW_H_total - JW_H_total * JW_ops[i]
    rhs_m = sum(rep_pair.matrix[i, j] * JW_ops[j] for j in 1:4)
    @assert lhs_m == rhs_m
end
println("Independent 4x4 Jordan-Wigner verification of M_total PASSED.")
println("Example 4 PASSED.")
