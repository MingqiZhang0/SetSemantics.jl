using Test
using Algebra
using SetSemantics

@testset "JMC-GEN1: Compositional Mathematical Reasoning" begin

    # =========================================================================
    # 1. GEN1-A1: Non-Associative Self-Distributive Algebra (FULL GOAL)
    #    x⋆x = x, (x⋆y)⋆z = (x⋆z)⋆(y⋆z)  ⊢  (a⋆b)⋆(c⋆c) = (a⋆c)⋆(b⋆c)
    # =========================================================================
    @testset "GEN1-A1: Full Non-Associative Self-Distributive Goal (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "Gen1A1.S", "Carrier S")
        t2, star = binary_operation(t1, S, "Gen1A1.star", "Op star")
        x = alg_var("x", S); y = alg_var("y", S); z = alg_var("z", S)
        a = alg_var("a", S); b = alg_var("b", S); c = alg_var("c", S)

        t3, law_idem = declare_equational_law(t2, "Gen1A1.idem", "idem",
            alg_app(star, x, x), x)
        t4, law_rdist = declare_equational_law(t3, "Gen1A1.rdist", "rdist",
            alg_app(star, alg_app(star, x, y), z),
            alg_app(star, alg_app(star, x, z), alg_app(star, y, z)))

        spec = generative_theory_spec(t4, [S], [star], [law_idem, law_rdist])
        goal_lhs = alg_app(star, alg_app(star, a, b), alg_app(star, c, c))
        goal_rhs = alg_app(star, alg_app(star, a, c), alg_app(star, b, c))

        res = prove_equational_goal(spec, goal_lhs, goal_rhs;
            compositional=true, max_depth=3, max_nodes=200,
            key="Gen1A1.full", name="A1 full: (a*b)*(c*c) = (a*c)*(b*c)")
        @test res.status === :kernel_checked
        @test res.theorem !== nothing
        @test verification_class(res.theorem) == KernelChecked
        @test canonicalize(statement(res.theorem)) == canonicalize(elaborate_term_equation(goal_lhs, goal_rhs))
    end

    # =========================================================================
    # 2. GEN1-A2: Multi-Sorted Compound Term Substitution (x -> u ⊕ w)
    #    α(μ(r,s), x) = α(r, α(s, x)), α(r, x⊕y) = α(r, x) ⊕ α(r, y)
    # =========================================================================
    @testset "GEN1-A2: Multi-Sorted Compound Term Substitution x -> u+w (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, R = algebraic_carrier(t0, "Gen1A2.R", "Scalar R")
        t2, M = algebraic_carrier(t1, "Gen1A2.M", "Module M")
        t3, mu = binary_operation(t2, R, "Gen1A2.mu", "Scalar mul")
        t4, oplus = binary_operation(t3, M, "Gen1A2.oplus", "Vector add")
        t5, alpha = heterogeneous_binary_operation(t4, R, M, M, "Gen1A2.alpha", "Action alpha")

        r = alg_var("r", R); s = alg_var("s", R)
        x = alg_var("x", M); y = alg_var("y", M)
        a = alg_var("a", R); b = alg_var("b", R)
        u = alg_var("u", M); w = alg_var("w", M)

        t6, law_act_assoc = declare_equational_law(t5, "Gen1A2.act_assoc", "act_assoc",
            alg_app(alpha, alg_app(mu, r, s), x),
            alg_app(alpha, r, alg_app(alpha, s, x)))
        t7, law_act_dist = declare_equational_law(t6, "Gen1A2.act_dist", "act_dist",
            alg_app(alpha, r, alg_app(oplus, x, y)),
            alg_app(oplus, alg_app(alpha, r, x), alg_app(alpha, r, y)))

        spec = generative_theory_spec(t7, [R, M], [mu, oplus, alpha], [law_act_assoc, law_act_dist])
        goal_lhs = alg_app(alpha, alg_app(mu, a, b), alg_app(oplus, u, w))
        mid1 = alg_app(alpha, a, alg_app(alpha, b, alg_app(oplus, u, w)))

        # Step 1: genuine compound substitution x -> u ⊕ w
        tr1 = guided_equational_proof(spec, goal_lhs, [("act_assoc", :ltr, Int[], nothing)])
        @test tr1.status === :proved
        @test alg_term_equal(tr1.rhs, mid1)
        t8, thm1 = compile_equational_proof(spec, tr1; key="Gen1A2.step1", name="A2 step1: x -> u+w")
        @test verification_class(thm1) == KernelChecked
    end

    # =========================================================================
    # 3. GEN1-A3: Nullary & Nested Term Full Goal
    #    0+0 = 0, a*(b+c) = a*b + a*c  ⊢  a*0 = (a*0) + (a*0)
    # =========================================================================
    @testset "GEN1-A3: Full Nullary & Nested Goal a*0 = (a*0)+(a*0) (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, R = algebraic_carrier(t0, "Gen1A3.R", "Ring R")
        t2, add = binary_operation(t1, R, "Gen1A3.add", "Ring add")
        t3, mul = binary_operation(t2, R, "Gen1A3.mul", "Ring mul")
        t4, T_sing = declare_singleton_carrier(t3, "Gen1A3.T", "Singleton")
        t5, zero_op = declare_nullary_operation(t4, T_sing, R, "Gen1A3.zero", "Zero")

        a = alg_var("a", R); b = alg_var("b", R); c = alg_var("c", R)
        z0 = alg_app(zero_op)

        t6, law_zero_add = declare_equational_law(t5, "Gen1A3.zadd", "zero_add",
            alg_app(add, z0, z0), z0)
        t7, law_ldist = declare_equational_law(t6, "Gen1A3.ldist", "ldist",
            alg_app(mul, a, alg_app(add, b, c)),
            alg_app(add, alg_app(mul, a, b), alg_app(mul, a, c)))

        spec = generative_theory_spec(t7, [R], [add, mul, zero_op], [law_zero_add, law_ldist])
        start = alg_app(mul, a, z0)
        goal_rhs = alg_app(add, alg_app(mul, a, z0), alg_app(mul, a, z0))

        trace = guided_equational_proof(spec, start, [
            ("zero_add", :rtl, [2], nothing),
            ("ldist", :ltr, Int[], nothing)
        ])
        @test trace.status === :proved
        @test alg_term_equal(trace.rhs, goal_rhs)
        t8, thm = compile_equational_proof_compositional(spec, trace;
            key="Gen1A3.full", name="A3 full: a*0 = (a*0)+(a*0)")
        @test verification_class(thm) == KernelChecked
        @test canonicalize(statement(thm)) == canonicalize(elaborate_term_equation(start, goal_rhs))
    end

    # =========================================================================
    # 4. GEN1-G: Improved Medial Algebra Target + Finite Countermodels
    #    (x⊗y)⊗(z⊗w) = (x⊗z)⊗(y⊗w), x⊗x = x  ⊢  (a⊗b)⊗c = (a⊗c)⊗(b⊗c)
    # =========================================================================
    @testset "GEN1-G: Medial Algebra Full Target & Countermodels (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, M = algebraic_carrier(t0, "Gen1Med.M", "Medial M")
        t2, op = binary_operation(t1, M, "Gen1Med.op", "Medial op")
        x = alg_var("x", M); y = alg_var("y", M); z = alg_var("z", M); w = alg_var("w", M)
        a = alg_var("a", M); b = alg_var("b", M); c = alg_var("c", M)

        t3, law_medial = declare_equational_law(t2, "Gen1Med.medial", "medial",
            alg_app(op, alg_app(op, x, y), alg_app(op, z, w)),
            alg_app(op, alg_app(op, x, z), alg_app(op, y, w)))
        t4, law_idem = declare_equational_law(t3, "Gen1Med.idem", "idem",
            alg_app(op, x, x), x)

        spec = generative_theory_spec(t4, [M], [op], [law_medial, law_idem])
        goal_lhs = alg_app(op, alg_app(op, a, b), c)
        goal_rhs = alg_app(op, alg_app(op, a, c), alg_app(op, b, c))

        trace = guided_equational_proof(spec, goal_lhs, [
            ("idem", :rtl, [2], nothing),
            ("medial", :ltr, Int[], nothing)
        ])
        @test trace.status === :proved
        @test alg_term_equal(trace.rhs, goal_rhs)
        t5, thm = compile_equational_proof_compositional(spec, trace;
            key="Gen1Med.full", name="Medial: (a*b)*c = (a*c)*(b*c)")
        @test verification_class(thm) == KernelChecked
        @test canonicalize(statement(thm)) == canonicalize(elaborate_term_equation(goal_lhs, goal_rhs))

        # Countermodel 1: remove idempotence -> Z3 with x ⊗ y = (x + y) mod 3
        spec_no_idem = generative_theory_spec(t4, [M], [op], [law_medial])
        @test search_equational_proof(spec_no_idem, goal_lhs, goal_rhs; max_depth=3, max_nodes=100).status !== :proved
        z3_op(u, v) = mod(u + v, 3)
        @test all(z3_op(z3_op(u, v), z3_op(p, q)) == z3_op(z3_op(u, p), z3_op(v, q))
            for u in 0:2, v in 0:2, p in 0:2, q in 0:2)
        @test z3_op(z3_op(0, 0), 1) != z3_op(z3_op(0, 1), z3_op(0, 1))  # 1 != 2

        # Countermodel 2: remove medial -> 3-element table [0 0 0; 0 1 0; 0 1 2]
        spec_no_med = generative_theory_spec(t4, [M], [op], [law_idem])
        @test search_equational_proof(spec_no_med, goal_lhs, goal_rhs; max_depth=3, max_nodes=100).status !== :proved
        tbl = [0 0 0; 0 1 0; 0 1 2]
        t_op(u, v) = tbl[u + 1, v + 1]
        @test all(t_op(u, u) == u for u in 0:2)
        @test t_op(t_op(1, 2), 1) != t_op(t_op(1, 1), t_op(2, 1))  # 0 != 1
    end

    # =========================================================================
    # 5. GEN1-F: Conditional Derivation & Discharging (Prove C, then C => P ⊢ P)
    # =========================================================================
    @testset "GEN1-F: Conditional Theorem Discharging (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "Gen1Cond.S", "Carrier S")
        t2, op = binary_operation(t1, S, "Gen1Cond.op", "Op")
        x = alg_var("x", S); y = alg_var("y", S)

        t3, law_idem = declare_equational_law(t2, "Gen1Cond.idem", "idem",
            alg_app(op, x, x), x)
        t4, law_cond = declare_equational_law(t3, "Gen1Cond.rule", "cond_rule",
            alg_app(op, x, alg_app(op, x, x)), x;
            conditions=[alg_app(op, x, x) => x],
            bidirectional=false)

        spec = generative_theory_spec(t4, [S], [op], [law_idem, law_cond])
        # Step 1: Prove condition C: x⋆x = x
        tr_c = guided_equational_proof(spec, alg_app(op, x, x), [("idem", :ltr, Int[], nothing)])
        t5, thm_c = compile_equational_proof(spec, tr_c; key="Gen1Cond.C", name="Condition x*x = x")
        @test verification_class(thm_c) == KernelChecked

        # Step 2: Prove conditional theorem C => P
        spec5 = generative_theory_spec(t5, [S], [op], [law_idem, law_cond])
        tr_r = guided_equational_proof(spec5, alg_app(op, x, alg_app(op, x, x)),
            [("cond_rule", :ltr, Int[], nothing)];
            conditions=Pair{AlgTerm, AlgTerm}[alg_app(op, x, x) => x])
        t6, thm_r = compile_equational_proof(spec5, tr_r; key="Gen1Cond.CimpP", name="C => x*(x*x) = x")
        @test verification_class(thm_r) == KernelChecked

        # Step 3: Discharge C to obtain unconditional KernelChecked theorem P: x*(x*x) = x
        t7, thm_p = discharge_conditional_theorem(t6,
            alg_app(op, x, x), x,
            alg_app(op, x, alg_app(op, x, x)), x,
            thm_c, thm_r;
            key="Gen1Cond.P", name="Unconditional x*(x*x) = x")
        @test verification_class(thm_p) == KernelChecked
        @test canonicalize(statement(thm_p)) == canonicalize(elaborate_term_equation(alg_app(op, x, alg_app(op, x, x)), x))
    end

    # =========================================================================
    # 6. GEN1-E: Rule Identity & Unauthorized Law Rejection
    # =========================================================================
    @testset "GEN1-E: Rule Identity & Status Separation" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "Gen1E.S", "Carrier S")
        t2, op = binary_operation(t1, S, "Gen1E.op", "Op")
        x = alg_var("x", S)
        t3, law_idem = declare_equational_law(t2, "Gen1E.idem", "idem", alg_app(op, x, x), x)

        spec_with = generative_theory_spec(t3, [S], [op], [law_idem])
        spec_without = generative_theory_spec(t3, [S], [op], EquationalLaw[])

        tr = guided_equational_proof(spec_with, alg_app(op, x, x), [("idem", :ltr, Int[], nothing)])
        @test tr.status === :proved
        # Compiling a trace that uses a law NOT in spec_without.laws MUST throw ArgumentError!
        @test_throws ArgumentError compile_equational_proof(spec_without, tr; key="Gen1E.unauth", name="Unauthorized")

        # prove_equational_goal returns :search_limit / :unknown when unprovable
        res_fail = prove_equational_goal(spec_without, alg_app(op, x, x), x; max_depth=2, max_nodes=20)
        @test res_fail.status !== :kernel_checked
        @test res_fail.theorem === nothing
    end

    # =========================================================================
    # 7. GEN1-I: Construction Obligations Mathematical Content
    # =========================================================================
    @testset "GEN1-I: Construction Obligations Content Verification" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "Gen1I.S", "Carrier S")
        t2, op = binary_operation(t1, S, "Gen1I.op", "Op")
        t3, U_car = algebraic_carrier(t2, "Gen1I.U", "Subset U")
        t4, incl_op = unary_operation(t3, U_car, S, "Gen1I.incl", "Inclusion U->S")
        spec_i = generative_theory_spec(t4, [S], [op], EquationalLaw[])

        obs = substructure_closure_obligations(spec_i, Dict(S.decl.semantic_key => (U_car, incl_op.op_sym)))
        @test length(obs) == 1
        @test obs[1].formula isa ForAllInFormula
        # Verify the formula actually quantifies over U_car
        @test obs[1].formula.domain == U_car.symbol
    end

    # =========================================================================
    # 8. GEN1 Fresh-Process TheoryBundle Replay of New Compositional Theorem
    # =========================================================================
    @testset "GEN1 Fresh-Process Replay of Compositional Theorem (Medial Full)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, M = algebraic_carrier(t0, "Gen1Rep.M", "Medial M")
        t2, op = binary_operation(t1, M, "Gen1Rep.op", "Medial op")
        x = alg_var("x", M); y = alg_var("y", M); z = alg_var("z", M); w = alg_var("w", M)
        a = alg_var("a", M); b = alg_var("b", M); c = alg_var("c", M)

        t3, law_medial = declare_equational_law(t2, "Gen1Rep.medial", "medial",
            alg_app(op, alg_app(op, x, y), alg_app(op, z, w)),
            alg_app(op, alg_app(op, x, z), alg_app(op, y, w)))
        t4, law_idem = declare_equational_law(t3, "Gen1Rep.idem", "idem",
            alg_app(op, x, x), x)
        spec = generative_theory_spec(t4, [M], [op], [law_medial, law_idem])
        goal_lhs = alg_app(op, alg_app(op, a, b), c)
        trace = guided_equational_proof(spec, goal_lhs, [
            ("idem", :rtl, [2], nothing),
            ("medial", :ltr, Int[], nothing)
        ])
        t5, thm = compile_equational_proof_compositional(spec, trace;
            key="Gen1Rep.medial_full", name="Medial full compositional")
        @test verification_class(thm) == KernelChecked

        bundle = TheoryBundle(t5)
        bytes = encode_bundle(bundle)
        expected_digest = string(theory_digest(t5))

        mktempdir() do tmpdir
            bundle_path = joinpath(tmpdir, "gen1_medial.bundle")
            write(bundle_path, bytes)
            k = semantic_key(thm)
            script = """
            using SetSemantics
            bytes = read($(repr(bundle_path)))
            res = replay_bundle(bytes)
            t = res.theory
            println("DIGEST=", theory_digest(t))
            d = only(filter(x -> semantic_key(x) == $(repr(k)), declarations(t)))
            println("THM=", verification_class(d))
            """
            proj = Base.active_project()
            cmd = `$(Base.julia_cmd()) --project=$proj --startup-file=no -e $script`
            out = read(cmd, String)
            @test occursin("DIGEST=$(expected_digest)", out)
            @test occursin("THM=KernelChecked", out)
        end
    end

end
