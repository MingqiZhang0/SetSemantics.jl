using Test
using Algebra

@testset "JMC-GEN4C: Definition-Driven Equation Solving, Constraint Extraction & Exact Linear Algebra" begin

    @testset "1. Mathematical Unknowns, Parameters & Identity Contracts" begin
        q = RationalDomain()
        u1 = ScalarUnknown("x1", q; display_name="x", scope_id="s1")
        u2 = ScalarUnknown("x2", q; display_name="x", scope_id="s1")
        u3 = ScalarUnknown("x1", q; display_name="x", scope_id="s2")
        u4 = ScalarUnknown("x1", q; display_name="different_name", scope_id="s1")

        # Identity depends on (id, domain, scope_id, is_central), NEVER display_name
        @test u1 != u2
        @test u1 != u3
        @test u1 == u4
        @test unknown_poly_key(u1) != unknown_poly_key(u2)
        @test unknown_poly_key(u1) != unknown_poly_key(u3)

        # Parameters are strictly distinct from unknowns even with same id & scope
        p1 = ScalarParameter("x1", q; display_name="x", scope_id="s1")
        @test unknown_poly_key(u1) != param_poly_key(p1)

        # Non-central unknown is rejected by LinearAnsatz
        u_nc = ScalarUnknown("nc", q; is_central=false)
        Ag = nc_generator("A"; algebra_id="id_test")
        @test_throws ArgumentError linear_ansatz("X", q, [u_nc], [gnc_gen(q, Ag)])
    end

    @testset "2. Exact Linear Solver over Q & F_p + Degenerate Cases" begin
        q = RationalDomain()
        f5 = FiniteFieldPrimeDomain(5)

        # 2a. Unique solution over Q: 2x + y = 5, x - y = 1 => x=2, y=1
        ux = ScalarUnknown("x", q); uy = ScalarUnknown("y", q)
        A = Rational{BigInt}[2 1; 1 -1]
        b = Rational{BigInt}[5, 1]
        sys = ExactLinearSystem{RationalDomain, Rational{BigInt}}(q, A, b, [ux, uy], ScalarConstraint[], Dict{Symbol, Any}())
        res = solve_exact_linear_system(sys)
        @test res.status == :UNIQUE_SOLUTION
        @test res.solution_space.particular == Rational{BigInt}[2, 1]
        @test res.solution_space.is_unique
        @test res.solution_space.dimension == 0
        @test verify_linear_solution_space(sys, res.solution_space).valid

        # 2b. Degenerate: 0 equations, 2 unknowns => 2D solution space
        sys0 = ExactLinearSystem{RationalDomain, Rational{BigInt}}(q, zeros(Rational{BigInt}, 0, 2), Rational{BigInt}[], [ux, uy], ScalarConstraint[], Dict{Symbol, Any}())
        res0 = solve_exact_linear_system(sys0)
        @test res0.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test res0.solution_space.dimension == 2
        @test verify_linear_solution_space(sys0, res0.solution_space).valid

        # 2c. Degenerate: 0 unknowns, inconsistent 0 = 1
        sys_no_unk = ExactLinearSystem{RationalDomain, Rational{BigInt}}(q, zeros(Rational{BigInt}, 1, 0), Rational{BigInt}[1], ScalarUnknown[], ScalarConstraint[], Dict{Symbol, Any}())
        res_nu = solve_exact_linear_system(sys_no_unk)
        @test res_nu.status == :NO_SOLUTION
        @test verify_inconsistency_certificate(sys_no_unk, res_nu.inconsistency_cert).valid

        # 2d. F_5 inconsistent: 2x + y = 1, x + 3y = 4 (mod 5)
        fx = ScalarUnknown("x", f5); fy = ScalarUnknown("y", f5)
        Af = BigInt[2 1; 1 3]
        bf = BigInt[1, 4]
        sys_f5_inc = ExactLinearSystem{FiniteFieldPrimeDomain, BigInt}(f5, Af, bf, [fx, fy], ScalarConstraint[], Dict{Symbol, Any}())
        res_f5_inc = solve_exact_linear_system(sys_f5_inc)
        @test res_f5_inc.status == :NO_SOLUTION
        @test verify_inconsistency_certificate(sys_f5_inc, res_f5_inc.inconsistency_cert).valid

        # 2e. F_5 consistent with free variable: 2x + y = 1, x + 3y = 3 (mod 5)
        sys_f5_c = ExactLinearSystem{FiniteFieldPrimeDomain, BigInt}(f5, Af, BigInt[1, 3], [fx, fy], ScalarConstraint[], Dict{Symbol, Any}())
        res_f5_c = solve_exact_linear_system(sys_f5_c)
        @test res_f5_c.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test res_f5_c.solution_space.dimension == 1
        @test verify_linear_solution_space(sys_f5_c, res_f5_c.solution_space).valid

        # 2f. IntegerDomain rejected (NEVER silently promoted to Q)
        zdom = IntegerDomain()
        uz = ScalarUnknown("x", zdom)
        sys_z = ExactLinearSystem{IntegerDomain, BigInt}(zdom, BigInt[2;;], BigInt[1], [uz], ScalarConstraint[], Dict{Symbol, Any}())
        res_z = solve_exact_linear_system(sys_z)
        @test res_z.status == :UNSUPPORTED
    end

    @testset "3. Negative Verification: Completeness, Forged Certs, Nonlinear & Tampering" begin
        q = RationalDomain()
        ux = ScalarUnknown("x", q); uy = ScalarUnknown("y", q); uz = ScalarUnknown("z", q)
        # x + y + z = 0 => 2D nullspace
        A = Rational{BigInt}[1 1 1]
        b = Rational{BigInt}[0]
        sys = ExactLinearSystem{RationalDomain, Rational{BigInt}}(q, A, b, [ux, uy, uz], ScalarConstraint[], Dict{Symbol, Any}())
        res = solve_exact_linear_system(sys)
        sol = res.solution_space
        @test verify_linear_solution_space(sys, sol).valid

        # Deleting a nullspace basis vector MUST be rejected even though remaining vector satisfies Av=0
        incomplete_sol = LinearSolutionSpace{RationalDomain, Rational{BigInt}}(
            q, sol.unknowns, sol.particular, sol.nullspace_basis[1:1],
            sol.pivot_cols, sol.free_cols, sol.rank, 1, false, sol.completeness_scope, sol.elimination_trace)
        @test !verify_linear_solution_space(sys, incomplete_sol).valid

        # Duplicate / linearly dependent nullspace basis MUST be rejected
        dup_sol = LinearSolutionSpace{RationalDomain, Rational{BigInt}}(
            q, sol.unknowns, sol.particular, [sol.nullspace_basis[1], sol.nullspace_basis[1]],
            sol.pivot_cols, sol.free_cols, sol.rank, 2, false, sol.completeness_scope, sol.elimination_trace)
        @test !verify_linear_solution_space(sys, dup_sol).valid

        # Fake inconsistency witness MUST be rejected
        fake_inc = InconsistencyCertificate{RationalDomain, Rational{BigInt}}(q, Rational{BigInt}[1], Rational{BigInt}(0), sol.elimination_trace)
        @test !verify_inconsistency_certificate(sys, fake_inc).valid

        # Nonlinear equations xy = 0 and x^2 = 1 MUST be rejected with :NONLINEAR_UNSUPPORTED
        eq_xy = scalar_equation("xy", unknown_scalar_poly(ux) * unknown_scalar_poly(uy), scalar_zero(), q)
        res_nl1 = solve_equation_task(SolveTask(EquationSystem([eq_xy], [ux, uy], q)))
        @test res_nl1.status == :NONLINEAR_UNSUPPORTED

        eq_x2 = scalar_equation("x2", unknown_scalar_poly(ux) * unknown_scalar_poly(ux), scalar_const(1), q)
        res_nl2 = solve_equation_task(SolveTask(EquationSystem([eq_x2], [ux], q)))
        @test res_nl2.status == :NONLINEAR_UNSUPPORTED

        # Forged ConfluenceCertificate(true, ...) on a non-confluent system MUST be rejected
        Ag = nc_generator("A"; algebra_id="nonconf")
        Bg = nc_generator("B"; algebra_id="nonconf")
        Ap = gnc_gen(q, Ag); Bp = gnc_gen(q, Bg)
        # Non-confluent: A*B -> A, B*A -> B (overlap A*B*A reduces to A*A or A*B->A)
        pres_nc = presented_nc_algebra("nonconf", "NonConf", q, [Ag, Bg], [
            nc_relation_eq("r1", "AB=A", Ap*Bp, Ap),
            nc_relation_eq("r2", "BA=B", Bp*Ap, Bp),
        ])
        sys_nc = build_rewrite_system(pres_nc, DegLexOrder([Ag, Bg]))
        forged_cert = ConfluenceCertificate{RationalDomain, Rational{BigInt}}(
            true, sys_nc.system_hash, pres_nc.presentation_hash, "Q",
            "Forged", 0, 0, CriticalPairResolution{RationalDomain, Rational{BigInt}}[],
            "Forged", String[])
        @test !verify_confluence_certificate(sys_nc, forged_cert).valid

        # Without valid confluence, solving yields :SUFFICIENT_CONDITION_ONLY (never complete)
        X_nc = linear_ansatz(sys_nc, [Ap, Bp], ["a", "b"])
        eq_nc = nc_equation("nc_eq", X_nc.expr * lift_nc_poly_to_scalar_poly(Ap), gnc_zero(ScalarPolyDomain()), sys_nc; cert=forged_cert)
        res_nc = solve_equation_task(SolveTask(EquationSystem([eq_nc], X_nc.unknowns, q); ansatz=X_nc))
        @test res_nc.status == :SUFFICIENT_CONDITION_ONLY
    end

    @testset "4. Conditional Parametric Linear Solving (αx = β)" begin
        sdom = ScalarPolyDomain()
        α = ScalarParameter("alpha", sdom; display_name="α")
        β = ScalarParameter("beta", sdom; display_name="β")
        x = ScalarUnknown("x", sdom)

        eq = scalar_equation("ax_b", param_scalar_poly(α) * unknown_scalar_poly(x), param_scalar_poly(β), sdom)
        res_all = solve_equation_task(SolveTask(EquationSystem([eq], [x], sdom; parameters=[α, β])))
        @test res_all.status == :CONDITIONAL_SOLUTION
        @test res_all.conditional_result.is_exhaustive
        @test length(res_all.conditional_result.branches) == 3

        res_nz = solve_equation_task(SolveTask(EquationSystem([eq], [x], sdom; parameters=[α, β]);
            parameter_assumptions=Dict(α => :nonzero)))
        @test res_nz.status == :CONDITIONAL_SOLUTION
        @test !res_nz.conditional_result.is_exhaustive
        @test length(res_nz.conditional_result.branches) == 1
    end

    @testset "5. Clifford-Type Algebra Centralizer, Anticommutator, Joint & Inconsistent" begin
        q = RationalDomain()
        Ag = nc_generator("A"; algebra_id="cliff_t")
        Bg = nc_generator("B"; algebra_id="cliff_t")
        Ip = gnc_one(q); Ap = gnc_gen(q, Ag); Bp = gnc_gen(q, Bg)
        pres = presented_nc_algebra("cliff_t", "Clifford(A,B)", q, [Ag, Bg], [
            nc_relation_eq("r1", "A^2=I", Ap*Ap, Ip),
            nc_relation_eq("r2", "B^2=I", Bp*Bp, Ip),
            nc_relation_eq("r3", "BA=-AB", Bp*Ap, -Ap*Bp),
        ])
        comp = complete_rewrite_system(build_rewrite_system(pres, DegLexOrder([Ag, Bg])))
        @assert comp.status == :COMPLETE
        cert = comp.certificate

        X = linear_ansatz(comp.system, [Ip, Ap, Bp, Ap*Bp], ["x0", "x1", "x2", "x3"];
            basis_status=:certified_algebra_basis)
        H = gnc_smul(Rational{BigInt}(2), Ap) + gnc_smul(Rational{BigInt}(3), Bp)
        Hl = lift_nc_poly_to_scalar_poly(H)

        # [X, H] = 0 => span{I, H} (dim 2)
        eq_c = nc_equation("comm", nc_commutator(X.expr, Hl), gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
        rc = solve_equation_task(SolveTask(EquationSystem([eq_c], X.unknowns, q); goal=:centralizer, ansatz=X))
        @test rc.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test rc.solution_space.dimension == 2
        @test rc.verified
        @test solve_coordinates(H, rc.ansatz_solution.basis_polys, comp.system; cert=cert).status == :UNIQUE_COORDINATES
        @test solve_coordinates(Ip, rc.ansatz_solution.basis_polys, comp.system; cert=cert).status == :UNIQUE_COORDINATES

        # {X, H} = 0 => span{3A - 2B, AB} (dim 2)
        eq_a = nc_equation("anti", nc_anticommutator(X.expr, Hl), gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
        ra = solve_equation_task(SolveTask(EquationSystem([eq_a], X.unknowns, q); ansatz=X))
        @test ra.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test ra.solution_space.dimension == 2
        @test ra.verified

        # Joint [X, H] = 0 and {X, H} = 0 => unique X = 0
        rj = solve_equation_task(SolveTask(EquationSystem([eq_c, eq_a], X.unknowns, q); ansatz=X))
        @test rj.status == :UNIQUE_SOLUTION
        @test iszero(rj.ansatz_solution.particular_poly)
        @test rj.verified

        # Inconsistent [X, A] = I => NO_SOLUTION
        eq_i = nc_equation("incons", nc_commutator(X.expr, lift_nc_poly_to_scalar_poly(Ap)),
            gnc_one(ScalarPolyDomain()), comp.system; cert=cert)
        ri = solve_equation_task(SolveTask(EquationSystem([eq_i], X.unknowns, q); ansatz=X))
        @test ri.status == :NO_SOLUTION
        @test ri.verified
    end

    @testset "6. Post-Freeze Generativity: Custom User Algebra (yx = xy + x)" begin
        q = RationalDomain()
        xg = nc_generator("x"; algebra_id="aff1_t")
        yg = nc_generator("y"; algebra_id="aff1_t")
        Ip = gnc_one(q); xp = gnc_gen(q, xg); yp = gnc_gen(q, yg)
        pres = presented_nc_algebra("aff1_t", "U(aff_1)", q, [xg, yg], [
            nc_relation_eq("yx", "yx=xy+x", yp*xp, xp*yp + xp),
        ])
        comp = complete_rewrite_system(build_rewrite_system(pres, DegLexOrder([xg, yg])))
        @assert comp.status == :COMPLETE
        cert = comp.certificate

        X = linear_ansatz(comp.system, [Ip, xp, yp, xp*yp], ["a", "b", "c", "d"];
            basis_status=:certified_subspace_basis)
        eq = nc_equation("comm_Xx", nc_commutator(X.expr, lift_nc_poly_to_scalar_poly(xp)),
            gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
        res = solve_equation_task(SolveTask(EquationSystem([eq], X.unknowns, q); ansatz=X))
        @test res.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test res.solution_space.dimension == 2
        @test res.verified
        @test res.ansatz_solution.basis_polys == [Ip, xp]
    end

    @testset "7. General Coordinate Solving, Linear Independence & Basis Extraction" begin
        q = RationalDomain()
        Ag = nc_generator("A"; algebra_id="coord_t")
        Bg = nc_generator("B"; algebra_id="coord_t")
        Ip = gnc_one(q); Ap = gnc_gen(q, Ag); Bp = gnc_gen(q, Bg)
        pres = presented_nc_algebra("coord_t", "Free2", q, [Ag, Bg], NCRelation{RationalDomain, Rational{BigInt}}[])
        sys = build_rewrite_system(pres, DegLexOrder([Ag, Bg]))
        cert = check_confluence(sys)
        @test cert.is_confluent

        # Non-generator basis {A + B, A - B}
        b1 = Ap + Bp
        b2 = Ap - Bp
        cr = solve_coordinates(Ap, [b1, b2], sys; cert=cert)
        @test cr.status == :UNIQUE_COORDINATES
        @test cr.coordinates == Rational{BigInt}[1//2, 1//2]
        @test cr.verified

        # Linear dependence & basis extraction on {A, B, A + B}
        li = check_linear_independence([Ap, Bp, Ap + Bp], sys; cert=cert)
        @test !li.is_independent
        @test li.rank == 2
        @test li.dependence_witness !== nothing
        ext_basis, idxs = extract_linear_basis([Ap, Bp, Ap + Bp], sys; cert=cert)
        @test length(ext_basis) == 2 && idxs == [1, 2]
    end

    @testset "8. 2-Mode CAR Heisenberg Matrix, Pairing, Non-Closure & Conserved Operators" begin
        q = RationalDomain()
        c1g = nc_generator("c1"; algebra_id="car2_t")
        c2g = nc_generator("c2"; algebra_id="car2_t")
        d1g = nc_generator("d1"; algebra_id="car2_t")
        d2g = nc_generator("d2"; algebra_id="car2_t")
        gens = [c1g, c2g, d1g, d2g]
        Ip = gnc_one(q)
        c1 = gnc_gen(q, c1g); c2 = gnc_gen(q, c2g)
        d1 = gnc_gen(q, d1g); d2 = gnc_gen(q, d2g)
        rels = [
            nc_relation_eq("c1c1", "c1^2=0", c1*c1, gnc_zero(q)),
            nc_relation_eq("c2c2", "c2^2=0", c2*c2, gnc_zero(q)),
            nc_relation_eq("d1d1", "d1^2=0", d1*d1, gnc_zero(q)),
            nc_relation_eq("d2d2", "d2^2=0", d2*d2, gnc_zero(q)),
            nc_relation_eq("c2c1", "c2c1=-c1c2", c2*c1, -c1*c2),
            nc_relation_eq("d2d1", "d2d1=-d1d2", d2*d1, -d1*d2),
            nc_relation_eq("d1c1", "d1c1=I-c1d1", d1*c1, Ip - c1*d1),
            nc_relation_eq("d1c2", "d1c2=-c2d1", d1*c2, -c2*d1),
            nc_relation_eq("d2c1", "d2c1=-c1d2", d2*c1, -c1*d2),
            nc_relation_eq("d2c2", "d2c2=I-c2d2", d2*c2, Ip - c2*d2),
        ]
        comp = complete_rewrite_system(build_rewrite_system(
            presented_nc_algebra("car2_t", "CAR(2)", q, gens, rels), DegLexOrder(gens)))
        @assert comp.status == :COMPLETE
        cert = comp.certificate

        ε1, ε2, t, s = Rational{BigInt}(2), Rational{BigInt}(3), Rational{BigInt}(5), Rational{BigInt}(7)
        H = gnc_smul(ε1, d1*c1) + gnc_smul(ε2, d2*c2) + gnc_smul(t, d1*c2) + gnc_smul(s, d2*c1)
        nambu = [c1, c2, d1, d2]

        rep = linear_operator_representation(x -> nc_commutator(x, H), nambu, comp.system; cert=cert)
        @test rep.status == :CLOSED && rep.verified
        @test rep.matrix == Rational{BigInt}[ε1 t 0 0; s ε2 0 0; 0 0 -ε1 -s; 0 0 -t -ε2]

        Δ, Γ = Rational{BigInt}(11), Rational{BigInt}(13)
        H_tot = H + gnc_smul(Δ, d1*d2) + gnc_smul(Γ, c2*c1)
        rep_p = linear_operator_representation(x -> nc_commutator(x, H_tot), nambu, comp.system; cert=cert)
        @test rep_p.status == :CLOSED && rep_p.verified
        @test rep_p.matrix == Rational{BigInt}[ε1 t 0 Δ; s ε2 -Δ 0; 0 -Γ -ε1 -s; Γ 0 -t -ε2]

        # Non-closed interaction H_int = 4 n1 n2
        H_int = gnc_smul(Rational{BigInt}(4), d1*c1*d2*c2)
        rep_i = linear_operator_representation(x -> nc_commutator(x, H + H_int), nambu, comp.system; cert=cert)
        @test rep_i.status == :NOT_CLOSED
        @test !isempty(rep_i.missing_directions)

        # Quadratic conserved operator search (dim 3: I, N, H_cons)
        H_cons = gnc_smul(Rational{BigInt}(2), d1*c1) + gnc_smul(Rational{BigInt}(3), d2*c2) + d1*c2 + d2*c1
        Xq = linear_ansatz(comp.system, [Ip, d1*c1, d1*c2, d2*c1, d2*c2], ["x0", "x1", "x2", "x3", "x4"];
            basis_status=:certified_subspace_basis)
        eq_q = nc_equation("q_comm", nc_commutator(Xq.expr, lift_nc_poly_to_scalar_poly(H_cons)),
            gnc_zero(ScalarPolyDomain()), comp.system; cert=cert)
        rq = solve_equation_task(SolveTask(EquationSystem([eq_q], Xq.unknowns, q); goal=:centralizer, ansatz=Xq))
        @test rq.status == :PARAMETRIZED_ALL_SOLUTIONS
        @test rq.solution_space.dimension == 3
        @test rq.verified
    end

end
