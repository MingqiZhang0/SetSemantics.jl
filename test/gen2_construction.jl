using Test
using SetSemantics
using Algebra

@testset "JMC-GEN2: Definition-Driven Mathematical Construction & Relational Operations" begin

    # =========================================================================
    # 1. GEN1 Target Integrity Negative Tests
    # =========================================================================
    @testset "GEN1 Proof Compiler Target Integrity (Negative Tests)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "G2Int.S", "Carrier S")
        t2, op = binary_operation(t1, S, "G2Int.op", "Op")
        x = alg_var("x", S); y = alg_var("y", S)
        t3, law_idem = declare_equational_law(t2, "G2Int.idem", "idem", alg_app(op, x, x), x)
        spec = generative_theory_spec(t3, [S], [op], [law_idem])

        lhs = alg_app(op, alg_app(op, x, x), alg_app(op, x, x))
        tr = guided_equational_proof(spec, lhs, [
            ("idem", :ltr, [1], nothing),
            ("idem", :ltr, [2], nothing),
            ("idem", :ltr, Int[], nothing),
        ])
        @test tr.status === :proved

        # Negative 1: tampered final rhs
        bad_rhs = EquationalProofTrace(tr.theory_digest, tr.lhs, y, tr.conditions, tr.steps, :proved, tr.missing_conditions, tr.stats)
        @test_throws ArgumentError compile_equational_proof_compositional(spec, bad_rhs; key="G2Int.bad_rhs", name="Bad rhs")

        # Negative 2: deleted middle step (discontinuity)
        bad_disc = EquationalProofTrace(tr.theory_digest, tr.lhs, tr.rhs, tr.conditions, [tr.steps[1], tr.steps[3]], :proved, tr.missing_conditions, tr.stats)
        @test_throws ArgumentError compile_equational_proof_compositional(spec, bad_disc; key="G2Int.bad_disc", name="Discontinuous")

        # Negative 3: tampered first step start
        bad_start = EquationalProofTrace(tr.theory_digest, y, tr.rhs, tr.conditions, tr.steps, :proved, tr.missing_conditions, tr.stats)
        @test_throws ArgumentError compile_equational_proof_compositional(spec, bad_start; key="G2Int.bad_start", name="Bad start")
    end

    # =========================================================================
    # 2. GEN2-A & B: RelationalOperation, Val_t Semantics & Equational Derivation
    # =========================================================================
    @testset "GEN2-A/B: RelationalOperation Qualification & Unified Val_t Semantics" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "G2Rel.S", "Carrier S")
        t2, u_op = unary_operation(t1, S, S, "G2Rel.u", "Unary u")

        sig = OperationSignature((S,), S; totality=:total)
        schema = operation_graph_schema(u_op)
        cand = relational_operation_candidate("G2Rel.cand", "Candidate", sig, schema)
        @test cand.status === :candidate
        @test !isempty(cand.missing_obligations)

        # Declare totality, functionality, respectfulness for graph relation
        t3, tot_ax = declare_axiom(t2, "G2Rel.tot", "tot", relational_totality_formula(sig, schema))
        t4, fn_ax  = declare_axiom(t3, "G2Rel.fn", "fn", relational_functionality_formula(sig, schema))
        t5, rsp_ax = declare_axiom(t4, "G2Rel.rsp", "rsp", relational_respectfulness_formula(sig, schema))

        rel_op = qualify_relational_operation(t5, "G2Rel.rel", "Relational u", sig, schema, tot_ax, fn_ax, rsp_ax)
        @test arity(rel_op) == 1

        x = alg_var("x", S)
        term_rx = alg_app(rel_op, x)
        t6, ex_thm = prove_term_eval_existence(t5, term_rx; key="G2Rel.val_ex", name="Val existence for rel_op(x)")
        @test verification_class(ex_thm) == KernelChecked

        t7, un_thm = prove_term_eval_uniqueness(t6, term_rx; key="G2Rel.val_un", name="Val uniqueness for rel_op(x)")
        @test verification_class(un_thm) == KernelChecked

        # Real equational derivation over a RelationalOperation: rel(rel(x)) = x ⊢ rel(rel(x)) = x
        t8, law_inv = declare_equational_law(t7, "G2Rel.invol", "invol", alg_app(rel_op, alg_app(rel_op, x)), x)
        spec_r = generative_theory_spec(t8, [S], [rel_op], [law_inv])
        tr_r = guided_equational_proof(spec_r, alg_app(rel_op, alg_app(rel_op, x)), [("invol", :ltr, Int[], nothing)])
        t9, thm_r = compile_equational_proof(spec_r, tr_r; key="G2Rel.invol_thm", name="Relational involution theorem")
        @test verification_class(thm_r) == KernelChecked
    end

    # =========================================================================
    # 3. GEN2-G Case A: Custom Single-Sorted Binary Algebra Substructure + Inheritance
    # =========================================================================
    @testset "GEN2-C/D Case A: Single-Sorted Custom Binary Algebra Substructure & Inheritance" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "G2A.S", "Custom Carrier S")
        t2, star = binary_operation(t1, S, "G2A.star", "Custom op star")
        x = alg_var("x", S); y = alg_var("y", S)
        t3, law_idem = declare_equational_law(t2, "G2A.idem", "idem", alg_app(star, x, x), x)
        t4, law_comm = declare_equational_law(t3, "G2A.comm", "comm", alg_app(star, x, y), alg_app(star, y, x))
        parent_spec = generative_theory_spec(t4, [S], [star], [law_idem, law_comm])

        # Candidate subcarrier (H, ι) with verified injectivity and closure
        t5, H = algebraic_carrier(t4, "G2A.H", "Subcarrier H")
        t6, iota = unary_operation(t5, H, S, "G2A.iota", "Inclusion H -> S")
        t7, inj_ax = declare_axiom(t6, "G2A.inj", "Injectivity of iota",
            injective_map_formula(H.symbol, S.symbol, iota.op_sym))
        inc_S = subcarrier_inclusion(t7, S, H, iota, inj_ax)

        obs = substructure_closure_obligations(parent_spec, Dict(S.decl.semantic_key => (H, iota.op_sym)))
        t8, cl_ax = declare_axiom(t7, "G2A.closure", "Closure of H under star", obs[1].formula)

        # Generic substructure construction -> KernelChecked induced RelationalOperation!
        t9, subalg = construct_relational_subalgebra(t8, parent_spec,
            Dict(S.decl.semantic_key => inc_S),
            Dict(operation_key(star) => cl_ax);
            key_prefix="G2A.sub")
        @test subalg.status === :qualified_relational
        ind_star = subalg.op_map[operation_key(star)]
        @test ind_star isa RelationalOperation
        @test verification_class(ind_star.totality) == KernelChecked
        @test verification_class(ind_star.functionality) == KernelChecked
        @test verification_class(ind_star.respectfulness) == KernelChecked

        # Automatic equational identity inheritance (NO law-specific code!)
        t10, inh_idem = inherit_equational_identity(t9, subalg, law_idem;
            key="G2A.sub.idem", name="Inherited idempotence on H")
        @test verification_class(inh_idem) == KernelChecked

        t11, inh_comm = inherit_equational_identity(t10, subalg, law_comm;
            key="G2A.sub.comm", name="Inherited commutativity on H")
        @test verification_class(inh_comm) == KernelChecked
    end

    # =========================================================================
    # 4. GEN2-G Case B: Multi-Sorted Action Structure (R, M, μ, α)
    # =========================================================================
    @testset "GEN2-C/D Case B: Multi-Sorted Action Substructure & Inheritance" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, R = algebraic_carrier(t0, "G2B.R", "Scalar R")
        t2, M = algebraic_carrier(t1, "G2B.M", "Module M")
        t3, mu = binary_operation(t2, R, "G2B.mu", "Scalar mul")
        t4, alpha = heterogeneous_binary_operation(t3, R, M, M, "G2B.alpha", "Action alpha")
        a = alg_var("a", R); b = alg_var("b", R); x = alg_var("x", M)
        t5, law_act = declare_equational_law(t4, "G2B.act_assoc", "act_assoc",
            alg_app(alpha, alg_app(mu, a, b), x),
            alg_app(alpha, a, alg_app(alpha, b, x)))
        parent_spec = generative_theory_spec(t5, [R, M], [mu, alpha], [law_act])

        t6, HR = algebraic_carrier(t5, "G2B.HR", "Subcarrier HR")
        t7, HM = algebraic_carrier(t6, "G2B.HM", "Subcarrier HM")
        t8, iR = unary_operation(t7, HR, R, "G2B.iR", "Inclusion HR -> R")
        t9, iM = unary_operation(t8, HM, M, "G2B.iM", "Inclusion HM -> M")
        t10, injR = declare_axiom(t9, "G2B.injR", "injR", injective_map_formula(HR.symbol, R.symbol, iR.op_sym))
        t11, injM = declare_axiom(t10, "G2B.injM", "injM", injective_map_formula(HM.symbol, M.symbol, iM.op_sym))
        incR = subcarrier_inclusion(t11, R, HR, iR, injR)
        incM = subcarrier_inclusion(t11, M, HM, iM, injM)

        obs = substructure_closure_obligations(parent_spec,
            Dict(R.decl.semantic_key => (HR, iR.op_sym), M.decl.semantic_key => (HM, iM.op_sym)))
        t12, cl_mu = declare_axiom(t11, "G2B.cl_mu", "cl_mu", obs[1].formula)
        t13, cl_al = declare_axiom(t12, "G2B.cl_al", "cl_al", obs[2].formula)

        t14, subalg = construct_relational_subalgebra(t13, parent_spec,
            Dict(R.decl.semantic_key => incR, M.decl.semantic_key => incM),
            Dict(operation_key(mu) => cl_mu, operation_key(alpha) => cl_al);
            key_prefix="G2B.sub")
        @test verification_class(subalg.op_map[operation_key(alpha)].totality) == KernelChecked
        @test verification_class(subalg.op_map[operation_key(alpha)].respectfulness) == KernelChecked

        t15, inh_act = inherit_equational_identity(t14, subalg, law_act;
            key="G2B.sub.act_assoc", name="Inherited multi-sorted action associativity")
        @test verification_class(inh_act) == KernelChecked
    end

    # =========================================================================
    # 5. GEN2-E Case C: Fixed-Point Subalgebra End-to-End Chain + Replay
    # =========================================================================
    @testset "GEN2-E Case C: Fixed-Point Subalgebra (Closure -> Induced Ops -> Inheritance -> Replay)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "G2Fix.S", "Carrier S")
        t2, op = binary_operation(t1, S, "G2Fix.op", "Binary op")
        t3, T_sing = declare_singleton_carrier(t2, "G2Fix.T", "Singleton")
        t4, c0 = declare_nullary_operation(t3, T_sing, S, "G2Fix.c0", "Constant c0")
        x = alg_var("x", S)
        t5, law_unit = declare_equational_law(t4, "G2Fix.lunit", "lunit", alg_app(op, alg_app(c0), x), x)
        parent_spec = generative_theory_spec(t5, [S], [op, c0], [law_unit])

        # Endomorphism f : S -> S preserving op and c0
        t6, f_endo = unary_operation(t5, S, S, "G2Fix.f", "Endomorphism f")
        pres_obs = homomorphism_preservation_obligations(parent_spec, parent_spec,
            Dict(S.decl.semantic_key => f_endo.op_sym),
            Pair{UniversalOperation, UniversalOperation}[op => op, c0 => c0])
        t7, pres_op = declare_axiom(t6, "G2Fix.pres_op", "f preserves op", pres_obs[1].formula)
        t8, pres_c0 = declare_axiom(t7, "G2Fix.pres_c0", "f preserves c0", pres_obs[2].formula)

        # Pre-admitted fixed-point carrier H with exact-image contract (both directions)
        t9, H = algebraic_carrier(t8, "G2Fix.H", "Fixed-point carrier H")
        t10, iota = unary_operation(t9, H, S, "G2Fix.iota", "Inclusion H -> S")
        t11, inj_H = declare_axiom(t10, "G2Fix.inj", "Injectivity of iota",
            injective_map_formula(H.symbol, S.symbol, iota.op_sym))
        inc_S = subcarrier_inclusion(t11, S, H, iota, inj_H)
        t12, img_sound = declare_axiom(t11, "G2Fix.sound", "Image soundness",
            fixed_point_image_soundness_formula(inc_S, f_endo))
        t13, img_comp = declare_axiom(t12, "G2Fix.comp", "Image completeness",
            fixed_point_image_completeness_formula(inc_S, f_endo))

        # Step 1: Automatically prove fixed-point closure for BOTH op and c0!
        f_map = Dict(S.decl.semantic_key => f_endo)
        inc_map = Dict(S.decl.semantic_key => inc_S)
        s_map = Dict(S.decl.semantic_key => img_sound)
        c_map = Dict(S.decl.semantic_key => img_comp)

        t14, cl_op_thm = prove_fixed_point_closure(t13, op, f_map, pres_op, inc_map, s_map, c_map;
            key="G2Fix.cl_op", name="Fixed-point closure for op")
        @test verification_class(cl_op_thm) == KernelChecked

        t15, cl_c0_thm = prove_fixed_point_closure(t14, c0, f_map, pres_c0, inc_map, s_map, c_map;
            key="G2Fix.cl_c0", name="Fixed-point closure for c0")
        @test verification_class(cl_c0_thm) == KernelChecked

        # Step 2: Construct qualified relational subalgebra using the proved closure theorems!
        t16, fix_subalg = construct_relational_subalgebra(t15, parent_spec, inc_map,
            Dict(operation_key(op) => cl_op_thm, operation_key(c0) => cl_c0_thm);
            key_prefix="G2Fix.sub")
        @test verification_class(fix_subalg.op_map[operation_key(op)].totality) == KernelChecked
        @test verification_class(fix_subalg.op_map[operation_key(c0)].totality) == KernelChecked

        # Step 3: Automatically inherit left-unit identity on the fixed-point subalgebra!
        t17, inh_unit = inherit_equational_identity(t16, fix_subalg, law_unit;
            key="G2Fix.sub.lunit", name="Inherited left-unit on Fix(f)")
        @test verification_class(inh_unit) == KernelChecked

        # Step 4: Fresh-process TheoryBundle replay of the GEN2 inherited theorem!
        bundle = TheoryBundle(t17)
        bytes = encode_bundle(bundle)
        expected_digest = string(theory_digest(t17))
        mktempdir() do tmpdir
            bpath = joinpath(tmpdir, "gen2_fix.bundle")
            write(bpath, bytes)
            k = semantic_key(inh_unit)
            script = """
            using SetSemantics
            res = replay_bundle(read($(repr(bpath))))
            t = res.theory
            println("DIGEST=", theory_digest(t))
            d = only(filter(x -> semantic_key(x) == $(repr(k)), declarations(t)))
            println("THM=", verification_class(d))
            """
            proj = Base.active_project()
            out = read(`$(Base.julia_cmd()) --project=$proj --startup-file=no -e $script`, String)
            @test occursin("DIGEST=$(expected_digest)", out)
            @test occursin("THM=KernelChecked", out)
        end
    end

    # =========================================================================
    # 6. GEN2-G Case D: Finite Countermodels & Negative Verification
    # =========================================================================
    @testset "GEN2-G Case D: Finite Countermodels & Negative Tests" begin
        # Countermodel 1: Non-endomorphism f on (Z/3Z, +) whose fixed points are NOT closed
        # f(0)=1, f(1)=1, f(2)=2 -> Fix(f) = {1, 2}, but 1 + 2 = 0 ∉ Fix(f)!
        f_bad(x) = x == 0 ? 1 : x
        fix_bad = [x for x in 0:2 if f_bad(x) == x]
        @test fix_bad == [1, 2]
        @test !((1 + 2) % 3 in fix_bad)

        # Countermodel 2: Non-injective ι : {0, 1} -> {0} (constant map) -> induced relation not functional
        iota_noninj(h) = 0
        @test iota_noninj(0) == iota_noninj(1) && 0 != 1

        # Countermodel 3: Setoid equivalence-class uniqueness != representative uniqueness
        # On Z with x ~ y iff x ≡ y (mod 2): 1 ~ 3 (unique equivalence class) but 1 != 3 (distinct representatives)
        @test mod(1, 2) == mod(3, 2) && 1 != 3

        # Negative API test: missing closure evidence rejected
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "G2Neg.S", "S")
        t2, op = binary_operation(t1, S, "G2Neg.op", "op")
        t3, H = algebraic_carrier(t2, "G2Neg.H", "H")
        t4, iota = unary_operation(t3, H, S, "G2Neg.iota", "iota")
        t5, inj = declare_axiom(t4, "G2Neg.inj", "inj", injective_map_formula(H.symbol, S.symbol, iota.op_sym))
        inc = subcarrier_inclusion(t5, S, H, iota, inj)
        spec_n = generative_theory_spec(t5, [S], [op], EquationalLaw[])
        @test_throws ArgumentError construct_relational_subalgebra(t5, spec_n,
            Dict(S.decl.semantic_key => inc), Dict{String, AlgebraicEvidence}())
    end

end
