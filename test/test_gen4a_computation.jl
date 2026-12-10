# JMC-GEN4A: Comprehensive Test Suite for Definition-Driven Mathematical Computation.

@testset "JMC-GEN4A: Definition-Driven Mathematical Computation" begin

    # =========================================================================
    # 1. Effective Representations & Negative Tests
    # =========================================================================
    @testset "Effective Representations & Negative Tests" begin
        t = TheorySnapshot(SemanticSetCore())
        t, A = algebraic_carrier(t, "g4.rep.A", "A")
        t, B = algebraic_carrier(t, "g4.rep.B", "B")
        t, op = binary_operation(t, A, "g4.rep.op", "op")
        spec = generative_theory_spec(t, [A, B], [op], EquationalLaw[])

        ec_A = finite_carrier_representation(t, A, [0, 1])
        ec_B = finite_carrier_representation(t, B, [:x, :y])

        # 1a. Missing input in finite table -> rejected
        @test_throws ArgumentError finite_operation_table(t, op, [ec_A, ec_A], ec_A,
            Dict((0, 0) => 0, (0, 1) => 1))

        # 1b. Output outside target carrier -> rejected
        @test_throws ArgumentError finite_operation_table(t, op, [ec_A, ec_A], ec_A,
            Dict((0, 0) => 0, (0, 1) => 1, (1, 0) => 1, (1, 1) => 99))

        # 1c. Sort mismatch -> rejected
        @test_throws ArgumentError finite_operation_table(t, op, [ec_B, ec_A], ec_A,
            Dict((:x, 0) => 0, (:x, 1) => 0, (:y, 0) => 0, (:y, 1) => 0))

        # 1d. Non-trivial setoid equality (integers mod 2 represented as {0, 1, 2, 3})
        mod2_eq = (x, y) -> (mod(x, 2) == mod(y, 2) ? :EQUAL : :NOT_EQUAL)
        ec_setoid = finite_carrier_representation(t, A, [0, 1, 2, 3]; eq_decider=mod2_eq)
        @test decide_equality(ec_setoid, 0, 2) == :EQUAL
        @test decide_equality(ec_setoid, 0, 1) == :NOT_EQUAL

        # Operation violating setoid respectfulness -> rejected!
        bad_table = Dict((a, b) => (a == 2 ? 1 : 0) for a in 0:3, b in 0:3)
        @test_throws ArgumentError finite_operation_table(t, op, [ec_setoid, ec_setoid], ec_setoid, bad_table)

        # Respectful operation on non-trivial setoid -> accepted!
        good_table = Dict((a, b) => mod(a + b, 2) for a in 0:3, b in 0:3)
        eop_setoid = finite_operation_table(t, op, [ec_setoid, ec_setoid], ec_setoid, good_table)
        @test eop_setoid.verified_total && eop_setoid.verified_respectful

        # 1e. Unverified callback explicitly marked unverified
        cb_op = callback_operation_realization(t, op, [ec_A, ec_A], ec_A, (a, b) -> mod(a + b, 2))
        @test cb_op.provenance == :unverified_callback
        @test !cb_op.verified_total && !cb_op.verified_respectful

        # 1f. Incomplete enumeration rejected by finite_operation_table
        ec_partial = finite_carrier_representation(t, A, [0, 1]; is_complete=false)
        @test_throws ArgumentError finite_operation_table(t, op, [ec_partial, ec_partial], ec_partial,
            Dict((0, 0) => 0, (0, 1) => 1, (1, 0) => 1, (1, 1) => 0))

        # 1g. Undecidable equality returns :UNKNOWN, never :NOT_EQUAL
        ec_unk = general_carrier_representation(t, A, Int; eq_decider=nothing)
        @test decide_equality(ec_unk, 1, 2) == :UNKNOWN

        # 1h. Cross-theory mismatch rejected by select_and_execute
        t_other = TheorySnapshot(SemanticSetCore())
        t_other, A_other = algebraic_carrier(t_other, "g4.rep.A", "A")
        t_other, op_other = binary_operation(t_other, A_other, "g4.rep.op", "op")
        spec_other = generative_theory_spec(t_other, [A_other], [op_other], EquationalLaw[])
        eop_A = freeze_operation_callback(t, op, [ec_A, ec_A], ec_A, (a, b) -> mod(a + b, 2))
        rep_A = effective_representation(spec, [ec_A], [eop_A])
        task_other = ComputationTask(:evaluate_term, spec_other,
            Dict{Symbol, Any}(:term => alg_var("x", A_other), :env => Dict{String,Any}("x" => 0)))
        res_cross = select_and_execute(task_other, rep_A)
        @test res_cross.status == :INVALID_INPUT
    end

    # =========================================================================
    # 2. Property-Guided Strategy Selection & Negative Tests
    # =========================================================================
    @testset "Property-Guided Power & Strategy Applicability" begin
        t = TheorySnapshot(SemanticSetCore())
        t, M = algebraic_carrier(t, "g4.pow.M", "M")
        t, mul = binary_operation(t, M, "g4.pow.mul", "mul")
        t, T = declare_singleton_carrier(t, "g4.pow.T", "Unit")
        t, one = declare_nullary_operation(t, T, M, "g4.pow.1", "1")
        x = alg_var("x", M); y = alg_var("y", M); z = alg_var("z", M)

        # Spec WITHOUT associativity or identity
        spec_magma = generative_theory_spec(t, [M], [mul, one], EquationalLaw[])
        ec_M = finite_carrier_representation(t, M, [0, 1, 2, 3])
        e_mul = freeze_operation_callback(t, mul, [ec_M, ec_M], ec_M, (a, b) -> mod(a * b, 4))
        e_one = freeze_operation_callback(t, one, EffectiveCarrier[], ec_M, () -> 1)
        rep_magma = effective_representation(spec_magma, [ec_M], [e_mul, e_one])

        # Without associativity: AssociativeBinaryPower MUST be rejected, LinearRepeatedPower selected!
        r_lin = compute_power(spec_magma, rep_magma, mul, 3, 10)
        @test is_success(r_lin)
        @test r_lin.value == 1
        @test r_lin.strategy_name == "LinearRepeatedPower"
        @test r_lin.metrics[:op_count] == 9
        @test any(p -> p.first == "AssociativeBinaryPower", r_lin.rejected_strategies)

        # Without identity: n = 0 MUST fail with :MISSING_EVIDENCE
        r_zero_fail = compute_power(spec_magma, rep_magma, mul, 3, 0)
        @test r_zero_fail.status == :MISSING_EVIDENCE

        # Without inverse: n = -2 MUST fail with :MISSING_EVIDENCE
        r_neg_fail = compute_power(spec_magma, rep_magma, mul, 3, -2)
        @test r_neg_fail.status == :MISSING_EVIDENCE

        # Add associativity + identity -> AssociativeBinaryPower selected and uses far fewer ops!
        t, l_assoc = declare_equational_law(t, "g4.pow.assoc", "mul_assoc",
            alg_app(mul, alg_app(mul, x, y), z), alg_app(mul, x, alg_app(mul, y, z)))
        t, l_idl = declare_equational_law(t, "g4.pow.idl", "mul_id_l",
            alg_app(mul, alg_app(one), x), x)
        t, l_idr = declare_equational_law(t, "g4.pow.idr", "mul_id_r",
            alg_app(mul, x, alg_app(one)), x)
        spec_monoid = generative_theory_spec(t, [M], [mul, one], [l_assoc, l_idl, l_idr])
        rep_monoid = effective_representation(spec_monoid, [ec_M], [e_mul, e_one])

        r_fast = compute_power(spec_monoid, rep_monoid, mul, 3, 100)
        @test is_success(r_fast)
        @test r_fast.value == 1
        @test r_fast.strategy_name == "AssociativeBinaryPower"
        @test r_fast.metrics[:op_count] < 20

        r_zero_ok = compute_power(spec_monoid, rep_monoid, mul, 3, 0)
        @test is_success(r_zero_ok) && r_zero_ok.value == 1
    end

    # =========================================================================
    # 3. Finite Ring Z4, FormalFormula Model Verification & Quotient Z4/(2) ≅ Z2
    # =========================================================================
    @testset "Finite Ring Z4 & Quotient Z4/(2) ≅ Z2" begin
        t = TheorySnapshot(SemanticSetCore())
        t, R = algebraic_carrier(t, "g4.z4.R", "Z4")
        t, add = binary_operation(t, R, "g4.z4.add", "+")
        t, mul = binary_operation(t, R, "g4.z4.mul", "*")
        t, neg = unary_operation(t, R, R, "g4.z4.neg", "-")
        t, T = declare_singleton_carrier(t, "g4.z4.T", "Unit")
        t, zero = declare_nullary_operation(t, T, R, "g4.z4.0", "0")
        t, one = declare_nullary_operation(t, T, R, "g4.z4.1", "1")
        x = alg_var("x", R); y = alg_var("y", R); z = alg_var("z", R)

        t, l_aa = declare_equational_law(t, "g4.z4.aa", "add_assoc",
            alg_app(add, alg_app(add, x, y), z), alg_app(add, x, alg_app(add, y, z)))
        t, l_ac = declare_equational_law(t, "g4.z4.ac", "add_comm",
            alg_app(add, x, y), alg_app(add, y, x))
        t, l_ma = declare_equational_law(t, "g4.z4.ma", "mul_assoc",
            alg_app(mul, alg_app(mul, x, y), z), alg_app(mul, x, alg_app(mul, y, z)))
        t, l_ld = declare_equational_law(t, "g4.z4.ld", "ldist",
            alg_app(mul, x, alg_app(add, y, z)),
            alg_app(add, alg_app(mul, x, y), alg_app(mul, x, z)))

        spec = generative_theory_spec(t, [R], [add, mul, neg, zero, one], [l_aa, l_ac, l_ma, l_ld])
        ec = finite_carrier_representation(t, R, [0, 1, 2, 3])
        rep = effective_representation(spec, [ec], [
            freeze_operation_callback(t, add, [ec, ec], ec, (a, b) -> mod(a + b, 4)),
            freeze_operation_callback(t, mul, [ec, ec], ec, (a, b) -> mod(a * b, 4)),
            freeze_operation_callback(t, neg, [ec], ec, a -> mod(-a, 4)),
            freeze_operation_callback(t, zero, EffectiveCarrier[], ec, () -> 0),
            freeze_operation_callback(t, one, EffectiveCarrier[], ec, () -> 1),
        ])

        mv = verify_finite_model(rep)
        @test is_success(mv)
        @test mv.evidence.tier == :finite_model_verified
        @test !is_kernel_checked(mv)

        # Direct FormalFormula evaluation on real SetSemantics formula (add_comm)
        ff_res = evaluate_formula(rep, l_ac.formula)
        @test ff_res.truth == :TRUE

        # Negative test: broken model fails FormalFormula check with :COUNTEREXAMPLE_FOUND
        bad_rep = effective_representation(spec, [ec], [
            freeze_operation_callback(t, add, [ec, ec], ec, (a, b) -> mod(a - b, 4)), # not commutative!
            freeze_operation_callback(t, mul, [ec, ec], ec, (a, b) -> mod(a * b, 4)),
            freeze_operation_callback(t, neg, [ec], ec, a -> mod(-a, 4)),
            freeze_operation_callback(t, zero, EffectiveCarrier[], ec, () -> 0),
            freeze_operation_callback(t, one, EffectiveCarrier[], ec, () -> 1),
        ])
        mv_bad = verify_finite_model(bad_rep)
        @test mv_bad.status == :COUNTEREXAMPLE_FOUND

        # Quotient Z4/(2)
        q_res = construct_finite_quotient(spec, rep, Dict(R.decl.semantic_key => ((a, b) -> mod(a - b, 4) in (0, 2))))
        @test is_success(q_res)
        eqa = q_res.value
        classes = eqa.quotient_carriers[R.decl.semantic_key]
        @test length(classes) == 2

        # Non-congruence relation rejected!
        bad_rel = (a, b) -> (a == b) || (a in (0, 1) && b in (0, 1))
        q_bad = construct_finite_quotient(spec, rep, Dict(R.decl.semantic_key => bad_rel))
        @test q_bad.status == :COUNTEREXAMPLE_FOUND
    end

    # =========================================================================
    # 4. Multi-Sorted Heterogeneous Computation
    # =========================================================================
    @testset "Multi-Sorted Heterogeneous Computation" begin
        t = TheorySnapshot(SemanticSetCore())
        t, R = algebraic_carrier(t, "g4.ms.R", "Scalars")
        t, M = algebraic_carrier(t, "g4.ms.M", "Vectors")
        t, act = heterogeneous_binary_operation(t, R, M, M, "g4.ms.act", "α")
        spec = generative_theory_spec(t, [R, M], [act], EquationalLaw[])

        ec_R = finite_carrier_representation(t, R, [0, 1, 2])
        ec_M = finite_carrier_representation(t, M, [0, 1, 2])
        e_act = freeze_operation_callback(t, act, [ec_R, ec_M], ec_M, (r, m) -> mod(r * m, 3))
        rep = effective_representation(spec, [ec_R, ec_M], [e_act])

        r = alg_var("r", R); s = alg_var("s", R); m = alg_var("m", M)
        term = alg_app(act, r, alg_app(act, s, m))
        res = evaluate_term(spec, rep, term; env=Dict{String,Any}("r" => 2, "s" => 2, "m" => 2))
        @test is_success(res) && res.value == 2
    end

    # =========================================================================
    # 5. Non-Commutative Symbolic Computation & Hamiltonian H = αA + βB
    # =========================================================================
    @testset "Non-Commutative Symbolic Computation & Hamiltonian" begin
        t = TheorySnapshot(SemanticSetCore())
        t, K = algebraic_carrier(t, "g4.nc.K", "K")
        t, Alg = algebraic_carrier(t, "g4.nc.Alg", "Alg")
        t, add = binary_operation(t, Alg, "g4.nc.add", "+")
        t, mul = binary_operation(t, Alg, "g4.nc.mul", "*")
        t, neg = unary_operation(t, Alg, Alg, "g4.nc.neg", "-")
        t, smul = heterogeneous_binary_operation(t, K, Alg, Alg, "g4.nc.smul", "·")
        t, T = declare_singleton_carrier(t, "g4.nc.T", "Unit")
        t, zero = declare_nullary_operation(t, T, Alg, "g4.nc.0", "0")
        t, one = declare_nullary_operation(t, T, Alg, "g4.nc.I", "I")
        t, A_op = declare_nullary_operation(t, T, Alg, "g4.nc.A", "A")
        t, B_op = declare_nullary_operation(t, T, Alg, "g4.nc.B", "B")

        x = alg_var("x", Alg); y = alg_var("y", Alg); z = alg_var("z", Alg); s = alg_var("s", K)
        t, l_ma = declare_equational_law(t, "g4.nc.ma", "mul_assoc",
            alg_app(mul, alg_app(mul, x, y), z), alg_app(mul, x, alg_app(mul, y, z)))
        t, l_ld = declare_equational_law(t, "g4.nc.ld", "ldist",
            alg_app(mul, x, alg_app(add, y, z)), alg_app(add, alg_app(mul, x, y), alg_app(mul, x, z)))
        t, l_rd = declare_equational_law(t, "g4.nc.rd", "rdist",
            alg_app(mul, alg_app(add, x, y), z), alg_app(add, alg_app(mul, x, z), alg_app(mul, y, z)))
        t, l_sl = declare_equational_law(t, "g4.nc.sl", "sc_l",
            alg_app(mul, alg_app(smul, s, x), y), alg_app(smul, s, alg_app(mul, x, y)))
        t, l_sr = declare_equational_law(t, "g4.nc.sr", "sc_r",
            alg_app(mul, x, alg_app(smul, s, y)), alg_app(smul, s, alg_app(mul, x, y)))

        A_t = alg_app(A_op); B_t = alg_app(B_op); I_t = alg_app(one); Z_t = alg_app(zero)
        t, l_A2 = declare_equational_law(t, "g4.nc.A2", "A2_I", alg_app(mul, A_t, A_t), I_t)
        t, l_B2 = declare_equational_law(t, "g4.nc.B2", "B2_I", alg_app(mul, B_t, B_t), I_t)
        t, l_ac = declare_equational_law(t, "g4.nc.ac", "AB_BA_0",
            alg_app(add, alg_app(mul, A_t, B_t), alg_app(mul, B_t, A_t)), Z_t)

        roles = AlgebraicRoleBindings(add, mul, neg, zero, one, smul, nothing, nothing)
        α = alg_var("α", K); β = alg_var("β", K)
        H = alg_app(add, alg_app(smul, α, A_t), alg_app(smul, β, B_t))
        H2 = alg_app(mul, H, H)

        # Positive: H^2 = (α^2 + β^2) I
        spec_full = generative_theory_spec(t, [K, Alg], [add, mul, neg, smul, zero, one, A_op, B_op],
            [l_ma, l_ld, l_rd, l_sl, l_sr, l_A2, l_B2, l_ac])
        r_full = reduce_symbolic_expression(spec_full, H2, roles)
        @test is_success(r_full)
        @test r_full.value.status_tag == :reduced_expression
        @test r_full.value.polynomial == nc_term(scalar_var("α") * scalar_var("α") + scalar_var("β") * scalar_var("β"), ())
        @test !isempty(r_full.evidence.trace)
        @test !is_kernel_checked(r_full)

        # Negative A: Missing anticommutation -> AB and BA cross terms preserved!
        spec_no_ac = generative_theory_spec(t, [K, Alg], [add, mul, neg, smul, zero, one, A_op, B_op],
            [l_ma, l_ld, l_rd, l_sl, l_sr, l_A2, l_B2])
        r_no_ac = reduce_symbolic_expression(spec_no_ac, H2, roles)
        @test is_success(r_no_ac)
        @test haskey(r_no_ac.value.polynomial.terms, ("A", "B"))
        @test haskey(r_no_ac.value.polynomial.terms, ("B", "A"))

        # Negative B: Missing scalar centrality -> rejected with :MISSING_EVIDENCE!
        spec_no_sc = generative_theory_spec(t, [K, Alg], [add, mul, neg, smul, zero, one, A_op, B_op],
            [l_ma, l_ld, l_rd, l_A2, l_B2, l_ac])
        r_no_sc = reduce_symbolic_expression(spec_no_sc, H2, roles)
        @test r_no_sc.status == :MISSING_EVIDENCE

        # Negative C: Missing distributivity -> rejected with :MISSING_EVIDENCE!
        spec_no_dist = generative_theory_spec(t, [K, Alg], [add, mul, neg, smul, zero, one, A_op, B_op],
            [l_ma, l_sl, l_sr, l_A2, l_B2, l_ac])
        r_no_dist = reduce_symbolic_expression(spec_no_dist, H2, roles)
        @test r_no_dist.status == :MISSING_EVIDENCE
    end

    # =========================================================================
    # 6. Post-Freeze Custom Algebra Generativity Test (No Production Code Edits)
    # =========================================================================
    @testset "Post-Freeze Custom Algebra Reuse" begin
        # A 3-element left-zero semigroup with a constant e (NOT a Group or Ring)
        t = TheorySnapshot(SemanticSetCore())
        t, S = algebraic_carrier(t, "g4.pf.S", "LeftZeroBand")
        t, op = binary_operation(t, S, "g4.pf.op", "◁")
        x = alg_var("x", S); y = alg_var("y", S); z = alg_var("z", S)
        t, l_assoc = declare_equational_law(t, "g4.pf.assoc", "lz_assoc",
            alg_app(op, alg_app(op, x, y), z), alg_app(op, x, alg_app(op, y, z)))
        spec = generative_theory_spec(t, [S], [op], [l_assoc])

        ec = finite_carrier_representation(t, S, [:p, :q, :r])
        e_op = freeze_operation_callback(t, op, [ec, ec], ec, (u, v) -> u)
        rep = effective_representation(spec, [ec], [e_op])

        @test is_success(verify_finite_model(rep))
        r_ev = evaluate_term(spec, rep, alg_app(op, x, alg_app(op, y, z));
            env=Dict{String,Any}("x" => :q, "y" => :r, "z" => :p))
        @test is_success(r_ev) && r_ev.value == :q
        r_pw = compute_power(spec, rep, op, :r, 25)
        @test is_success(r_pw) && r_pw.value == :r && r_pw.strategy_name == "AssociativeBinaryPower"
    end
end
