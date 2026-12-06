@testset "JMC-GEN0: Definition-Driven Mathematical Generativity" begin

    # =========================================================================
    # 0. Phase 2A Limited Qualification Fixes (Sibling TheorySnapshot Bypass)
    # =========================================================================
    @testset "Phase 2A Qualification Fixes: linear_map & unital_ring_homomorphism" begin
        function _make_ab_group(th, car, op, pfx)
            th, sg = declare_semigroup(th, magma(th, car, op), "$(pfx).sg", "$(pfx) sg")
            th, mn = declare_monoid(th, sg, "$(pfx).mn", "$(pfx) mn")
            th, gr = declare_group(th, mn, "$(pfx).gr", "$(pfx) gr")
            return declare_abelian_group(th, gr, "$(pfx).ab", "$(pfx) ab")
        end

        # 0a. unital_ring_homomorphism must reject RingHomomorphism from sibling theory
        t0 = TheorySnapshot(SemanticSetCore())
        t1, R_car = algebraic_carrier(t0, "P2AFix.R", "Ring R")
        t2, R_add = binary_operation(t1, R_car, "P2AFix.add", "add")
        t3, R_mul = binary_operation(t2, R_car, "P2AFix.mul", "mul")
        t3a, R_ab = _make_ab_group(t3, R_car, R_add, "P2AFix.Radd")
        t3b, R_msg = declare_semigroup(t3a, magma(t3a, R_car, R_mul), "P2AFix.Rmsg", "R mul sg")
        t4, R_ring = declare_ring(t3b, R_ab, R_msg, "P2AFix.Ring", "Ring R")
        t5, R_ur  = declare_unital_ring(t4, R_ring, "P2AFix.UR", "UnitalRing R")
        # Common base with additive group hom f : R -> R and preserves_one
        t6, add_hom = declare_group_homomorphism(t5, forget_to_group(R_ur.ring.additive),
            forget_to_group(R_ur.ring.additive), "P2AFix.f", "f")
        one_pres_f = unital_one_preservation_formula(R_ur, R_ur, add_hom.map_sym)
        t7, one_pres_ax = declare_axiom(t6, "P2AFix.f.one", "f(1)=1", one_pres_f)

        # Sibling A has preserves_mul, so RingHomomorphism is valid in Sibling A
        mp_f = multiplication_preservation_formula(multiplicative_operation(R_ur), multiplicative_operation(R_ur), add_hom.map_sym)
        tA, mp_ax = declare_axiom(t7, "P2AFix.f.mul", "f preserves mul", mp_f)
        rh_A = ring_homomorphism(tA, R_ur.ring, R_ur.ring, add_hom, mp_ax)
        @test unital_ring_homomorphism(tA, R_ur, R_ur, rh_A, one_pres_ax) isa UnitalRingHomomorphism

        # Sibling B (t7) does NOT have preserves_mul -> MUST be rejected!
        @test_throws Exception unital_ring_homomorphism(t7, R_ur, R_ur, rh_A, one_pres_ax)

        # 0b. linear_map must reject ModuleHomomorphism from sibling theory
        m0 = TheorySnapshot(SemanticSetCore())
        m1, F_car = algebraic_carrier(m0, "P2AFix.F", "Field F")
        m2, F_add = binary_operation(m1, F_car, "P2AFix.Fadd", "F add")
        m3, F_mul = binary_operation(m2, F_car, "P2AFix.Fmul", "F mul")
        m3a, F_ab = _make_ab_group(m3, F_car, F_add, "P2AFix.FaddG")
        m3b, F_msg = declare_semigroup(m3a, magma(m3a, F_car, F_mul), "P2AFix.Fmsg", "F mul sg")
        m4, F_ring = declare_ring(m3b, F_ab, F_msg, "P2AFix.Fring", "F ring")
        m5, F_ur  = declare_unital_ring(m4, F_ring, "P2AFix.Fur", "F ur")
        m6, F_dr  = declare_division_ring(m5, F_ur, "P2AFix.Fdr", "F dr")
        m7, F_fld = declare_field(m6, F_dr, "P2AFix.Fld", "Field F")
        m8, V_car = algebraic_carrier(m7, "P2AFix.V", "Vec V")
        m9, V_add = binary_operation(m8, V_car, "P2AFix.Vadd", "V add")
        m9a, V_ab = _make_ab_group(m9, V_car, V_add, "P2AFix.VaddG")
        m10, V_act = heterogeneous_binary_operation(m9a, F_car, V_car, V_car, "P2AFix.Vact", "V act")
        m11, V_mod = declare_left_module(m10, F_ur, V_ab, V_act, "P2AFix.Vmod", "V mod")
        V_vs = vector_space(m11, F_fld, V_mod)
        m12, v_add_hom = declare_group_homomorphism(m11, forget_to_group(V_mod.additive),
            forget_to_group(V_mod.additive), "P2AFix.T", "T")
        sp_f = scalar_preservation_formula(V_mod.action, V_mod.action, v_add_hom.map_sym)
        mA, sp_ax = declare_axiom(m12, "P2AFix.T.scal", "T preserves scalar", sp_f)
        mh_A = module_homomorphism(mA, V_mod, V_mod, v_add_hom, sp_ax)
        @test linear_map(mA, V_vs, V_vs, mh_A) isa LinearMap
        # Sibling m12 lacks scalar preservation -> MUST be rejected!
        @test_throws Exception linear_map(m12, V_vs, V_vs, mh_A)
    end

    # =========================================================================
    # 1. GEN0-A: Multi-Sorted Algebraic Term Semantics (Existence & Uniqueness)
    # =========================================================================
    @testset "GEN0-A: Term Evaluation Existence & Uniqueness (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "Gen0A.S", "Carrier S")
        t2, op = binary_operation(t1, S, "Gen0A.star", "Binary star")
        t3, u  = unary_operation(t2, S, S, "Gen0A.u", "Unary u")
        x = alg_var("x", S); y = alg_var("y", S)
        term = alg_app(op, alg_app(u, x), y)

        t4, thm_ex = prove_term_eval_existence(t3, term; key="Gen0A.ex", name="Val existence")
        @test verification_class(thm_ex) == KernelChecked

        t5, thm_un = prove_term_eval_uniqueness(t4, term; key="Gen0A.un", name="Val uniqueness")
        @test verification_class(thm_un) == KernelChecked
    end

    # =========================================================================
    # 2. GEN0-C Case A: Generic Idempotent Associative Operation
    #    (x⋆y)⋆z = x⋆(y⋆z), x⋆x = x  ⊢  x⋆(x⋆y) = x⋆y
    # =========================================================================
    @testset "GEN0-C Case A: Generic Idempotent Associative Operation (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "CaseA.S", "Carrier S")
        t2, star = binary_operation(t1, S, "CaseA.star", "Op star")
        x = alg_var("x", S); y = alg_var("y", S); z = alg_var("z", S)

        t3, law_assoc = declare_equational_law(t2, "CaseA.assoc", "assoc",
            alg_app(star, alg_app(star, x, y), z),
            alg_app(star, x, alg_app(star, y, z)))
        t4, law_idem = declare_equational_law(t3, "CaseA.idem", "idem",
            alg_app(star, x, x), x)

        spec = generative_theory_spec(t4, [S], [star], [law_assoc, law_idem])
        goal_lhs = alg_app(star, x, alg_app(star, x, y))
        goal_rhs = alg_app(star, x, y)

        trace = search_equational_proof(spec, goal_lhs, goal_rhs; max_depth=4, max_nodes=200)
        @test trace.status === :proved
        @test length(trace.steps) == 2

        t5, thm = compile_equational_proof(spec, trace; key="CaseA.thm", name="x*(x*y) = x*y")
        @test verification_class(thm) == KernelChecked

        # Negative test: remove idempotence axiom -> cannot prove!
        spec_no_idem = generative_theory_spec(t4, [S], [star], [law_assoc])
        trace_fail = search_equational_proof(spec_no_idem, goal_lhs, goal_rhs; max_depth=4, max_nodes=150)
        @test trace_fail.status !== :proved
    end

    # =========================================================================
    # 3. GEN0-C Case B: Non-Associative Self-Distributive Algebra
    #    x⋆x = x, (x⋆y)⋆z = (x⋆z)⋆(y⋆z)  ⊢  (a⋆b)⋆(c⋆c) = (a⋆c)⋆(b⋆c)
    # =========================================================================
    @testset "GEN0-C Case B: Non-Associative Self-Distributive Algebra (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "CaseB.S", "Carrier S")
        t2, star = binary_operation(t1, S, "CaseB.star", "Op star")
        x = alg_var("x", S); y = alg_var("y", S); z = alg_var("z", S)
        a = alg_var("a", S); b = alg_var("b", S); c = alg_var("c", S)

        t3, law_idem = declare_equational_law(t2, "CaseB.idem", "idem",
            alg_app(star, x, x), x)
        t4, law_rdist = declare_equational_law(t3, "CaseB.rdist", "rdist",
            alg_app(star, alg_app(star, x, y), z),
            alg_app(star, alg_app(star, x, z), alg_app(star, y, z)))

        spec = generative_theory_spec(t4, [S], [star], [law_idem, law_rdist])
        goal_lhs = alg_app(star, alg_app(star, a, b), alg_app(star, c, c))
        goal_rhs = alg_app(star, alg_app(star, a, c), alg_app(star, b, c))

        mid = alg_app(star, alg_app(star, a, b), c)
        trace1 = search_equational_proof(spec, goal_lhs, mid; max_depth=2, max_nodes=100)
        @test trace1.status === :proved
        t5, thm1 = compile_equational_proof(spec, trace1; key="CaseB.thm1", name="(a*b)*(c*c)=(a*b)*c")
        @test verification_class(thm1) == KernelChecked

        trace2 = search_equational_proof(spec, mid, goal_rhs; max_depth=2, max_nodes=100)
        @test trace2.status === :proved
        t6, thm2 = compile_equational_proof(spec, trace2; key="CaseB.thm2", name="(a*b)*c=(a*c)*(b*c)")
        @test verification_class(thm2) == KernelChecked
    end

    # =========================================================================
    # 4. GEN0-C Case C: Multi-Sorted Heterogeneous Action (R, M)
    #    α(μ(r,s), x) = α(r, α(s, x)),  α(r, x⊕y) = α(r, x) ⊕ α(r, y)
    #    ⊢ α(μ(a,b), u⊕w) = α(a, α(b, u)) ⊕ α(a, α(b, w))
    # =========================================================================
    @testset "GEN0-C Case C: Multi-Sorted Heterogeneous Action (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, R = algebraic_carrier(t0, "CaseC.R", "Scalar R")
        t2, M = algebraic_carrier(t1, "CaseC.M", "Module M")
        t3, mu = binary_operation(t2, R, "CaseC.mu", "Scalar mul")
        t4, oplus = binary_operation(t3, M, "CaseC.oplus", "Vector add")
        t5, alpha = heterogeneous_binary_operation(t4, R, M, M, "CaseC.alpha", "Action alpha")

        r = alg_var("r", R); s = alg_var("s", R)
        x = alg_var("x", M); y = alg_var("y", M)
        a = alg_var("a", R); b = alg_var("b", R)
        u = alg_var("u", M); w = alg_var("w", M)

        t6, law_act_assoc = declare_equational_law(t5, "CaseC.act_assoc", "act_assoc",
            alg_app(alpha, alg_app(mu, r, s), x),
            alg_app(alpha, r, alg_app(alpha, s, x)))
        t7, law_act_dist = declare_equational_law(t6, "CaseC.act_dist", "act_dist",
            alg_app(alpha, r, alg_app(oplus, x, y)),
            alg_app(oplus, alg_app(alpha, r, x), alg_app(alpha, r, y)))

        spec = generative_theory_spec(t7, [R, M], [mu, oplus, alpha], [law_act_assoc, law_act_dist])

        # Multi-sorted heterogeneous action derivations (distinct carriers R and M)
        trace_c1 = search_equational_proof(spec,
            alg_app(alpha, alg_app(mu, a, b), u),
            alg_app(alpha, a, alg_app(alpha, b, u)); max_depth=2, max_nodes=50)
        @test trace_c1.status === :proved
        t8, thm_c1 = compile_equational_proof(spec, trace_c1; key="CaseC.thm1", name="Heterogeneous action assoc")
        @test verification_class(thm_c1) == KernelChecked

        trace_c2 = search_equational_proof(spec,
            alg_app(alpha, a, alg_app(oplus, u, w)),
            alg_app(oplus, alg_app(alpha, a, u), alg_app(alpha, a, w)); max_depth=2, max_nodes=50)
        @test trace_c2.status === :proved
        t9, thm_c2 = compile_equational_proof(spec, trace_c2; key="CaseC.thm2", name="Heterogeneous action dist")
        @test verification_class(thm_c2) == KernelChecked

        # Sort safety: substituting M-term for R-variable MUST throw ArgumentError
        @test_throws ArgumentError alg_term_substitute(r, Dict{String, AlgTerm}("r" => u))
        # Sort mismatch in pattern matching MUST return nothing
        @test match_term(r, u) === nothing
    end

    # =========================================================================
    # 5. GEN0-C Case D: User-Guided Derivation for Ring Zero-Absorption Sub-Derivation
    #    a·0 = a·(0+0) = (a·0) + (a·0)
    # =========================================================================
    @testset "GEN0-C Case D: Guided Ring Derivation a*0 = a*0 + a*0 (KernelChecked)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, R = algebraic_carrier(t0, "CaseD.R", "Ring R")
        t2, add = binary_operation(t1, R, "CaseD.add", "Ring add")
        t3, mul = binary_operation(t2, R, "CaseD.mul", "Ring mul")
        t4, T_sing = declare_singleton_carrier(t3, "CaseD.T", "Singleton")
        t5, zero_op = declare_nullary_operation(t4, T_sing, R, "CaseD.zero", "Zero")

        a = alg_var("a", R); b = alg_var("b", R); c = alg_var("c", R)
        z0 = alg_app(zero_op)

        t6, law_zero_add = declare_equational_law(t5, "CaseD.zadd", "zero_add",
            alg_app(add, z0, z0), z0)
        t7, law_ldist = declare_equational_law(t6, "CaseD.ldist", "ldist",
            alg_app(mul, a, alg_app(add, b, c)),
            alg_app(add, alg_app(mul, a, b), alg_app(mul, a, c)))

        spec = generative_theory_spec(t7, [R], [add, mul, zero_op], [law_zero_add, law_ldist])

        # User-guided declarative derivation (zero ProofNode programming!)
        start = alg_app(mul, a, z0)
        trace_d1 = guided_equational_proof(spec, start, [("zero_add", :rtl, [2], nothing)])
        @test trace_d1.status === :proved
        t8, thm_d1 = compile_equational_proof(spec, trace_d1; key="CaseD.thm1", name="a*0 = a*(0+0)")
        @test verification_class(thm_d1) == KernelChecked

        trace_d2 = guided_equational_proof(spec, alg_app(mul, a, alg_app(add, b, c)), [("ldist", :ltr, Int[], nothing)])
        @test trace_d2.status === :proved
        @test alg_term_equal(trace_d2.rhs, alg_app(add, alg_app(mul, a, b), alg_app(mul, a, c)))
        t9, thm_d2 = compile_equational_proof(spec, trace_d2; key="CaseD.thm2", name="a*(b+c) = a*b + a*c")
        @test verification_class(thm_d2) == KernelChecked
    end

    # =========================================================================
    # 6. GEN0-C Case E: Conditional Equational Rule
    #    Condition: x⋆y = x  ⇒  y⋆x = x
    # =========================================================================
    @testset "GEN0-C Case E: Conditional Equational Rule (KernelChecked & Negative)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "CaseE.S", "Carrier S")
        t2, op = binary_operation(t1, S, "CaseE.op", "Op")
        x = alg_var("x", S); y = alg_var("y", S)
        a = alg_var("a", S); b = alg_var("b", S)

        t3, law_cond = declare_equational_law(t2, "CaseE.cond_rule", "cond_comm_absorb",
            alg_app(op, y, x), x;
            conditions=[alg_app(op, x, y) => x],
            bidirectional=false)

        spec = generative_theory_spec(t3, [S], [op], [law_cond])

        # With condition evidence: succeeds and is KernelChecked!
        trace_ok = search_equational_proof(spec, alg_app(op, b, a), a;
            conditions=[alg_app(op, a, b) => a], max_depth=2, max_nodes=50)
        @test trace_ok.status === :proved
        t4, thm_cond = compile_equational_proof(spec, trace_ok; key="CaseE.thm", name="Conditional proof")
        @test verification_class(thm_cond) == KernelChecked

        # Without condition evidence: MUST NOT apply!
        trace_no_cond = search_equational_proof(spec, alg_app(op, b, a), a;
            conditions=Pair{AlgTerm, AlgTerm}[], max_depth=2, max_nodes=50)
        @test trace_no_cond.status === :missing_condition
    end

    # =========================================================================
    # 7. GEN0-D: Theory Mapping & Theorem Transfer (Φ : T1 → T2)
    # =========================================================================
    @testset "GEN0-D: Theory Mapping & Theorem Transfer (KernelChecked)" begin
        # Source theory T1: (S1, star1) with assoc + idem
        s0 = TheorySnapshot(SemanticSetCore())
        s1, S1 = algebraic_carrier(s0, "MapSrc.S", "Src S")
        s2, op1 = binary_operation(s1, S1, "MapSrc.op", "Src op")
        x1 = alg_var("x", S1); y1 = alg_var("y", S1); z1 = alg_var("z", S1)
        s3, l_assoc1 = declare_equational_law(s2, "MapSrc.assoc", "assoc",
            alg_app(op1, alg_app(op1, x1, y1), z1), alg_app(op1, x1, alg_app(op1, y1, z1)))
        s4, l_idem1 = declare_equational_law(s3, "MapSrc.idem", "idem",
            alg_app(op1, x1, x1), x1)
        spec1 = generative_theory_spec(s4, [S1], [op1], [l_assoc1, l_idem1])
        trace1 = search_equational_proof(spec1, alg_app(op1, x1, alg_app(op1, x1, y1)), alg_app(op1, x1, y1))
        @test trace1.status === :proved

        # Target theory T2: (S2, op2) with its own independent axioms
        r0 = TheorySnapshot(SemanticSetCore())
        r1, S2 = algebraic_carrier(r0, "MapTgt.T", "Tgt T")
        r2, op2 = binary_operation(r1, S2, "MapTgt.diamond", "Tgt diamond")
        x2 = alg_var("x", S2); y2 = alg_var("y", S2); z2 = alg_var("z", S2)
        r3, l_assoc2 = declare_equational_law(r2, "MapTgt.assoc", "assoc_t",
            alg_app(op2, alg_app(op2, x2, y2), z2), alg_app(op2, x2, alg_app(op2, y2, z2)))
        r4, l_idem2 = declare_equational_law(r3, "MapTgt.idem", "idem_t",
            alg_app(op2, x2, x2), x2)
        spec2 = generative_theory_spec(r4, [S2], [op2], [l_assoc2, l_idem2])

        mapping = theory_mapping(spec1, spec2,
            Dict(S1.decl.semantic_key => S2),
            Dict(operation_key(op1) => op2),
            Dict("assoc" => l_assoc2, "idem" => l_idem2))

        r5, thm2 = transfer_theorem(mapping, trace1; key="MapTgt.transferred", name="Transferred x◇(x◇y)=x◇y")
        @test verification_class(thm2) == KernelChecked
    end

    # =========================================================================
    # 8. GEN0-E: Universal Construction Contracts (Substructure, Hom, Congruence, HSP)
    # =========================================================================
    @testset "GEN0-E: Universal Construction Contracts" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = algebraic_carrier(t0, "Gen0E.S", "S")
        t2, op = binary_operation(t1, S, "Gen0E.op", "op")
        t3, H = algebraic_carrier(t2, "Gen0E.H", "H")
        t4, iota_m, iota_sym, _ = Algebra._admit_total_map(t3, "Gen0E.iota", "iota", H.decl, S.decl)
        t5, f_m, f_sym, _ = Algebra._admit_total_map(t4, "Gen0E.f", "f", S.decl, S.decl)
        spec = generative_theory_spec(t5, [S], [op], EquationalLaw[])

        sub_obs = substructure_closure_obligations(spec, Dict(S.decl.semantic_key => (H, iota_sym)))
        @test length(sub_obs) == 1
        @test sub_obs[1].formula isa FormalFormula

        hom_obs = homomorphism_preservation_obligations(spec, spec,
            Dict(S.decl.semantic_key => f_sym), UniversalOperation[op] .=> UniversalOperation[op])
        @test length(hom_obs) == 1
        @test hom_obs[1].formula isa FormalFormula

        cong_obs = congruence_compatibility_obligations(spec,
            Dict(S.decl.semantic_key => ((a, b) -> element_equality_formula(S.symbol, a, b))))
        @test length(cong_obs) == 1
        @test cong_obs[1].formula isa FormalFormula

        hsp_eq = property_inheritance_classification(:equational_identity)
        @test hsp_eq.subalgebra && hsp_eq.direct_product && hsp_eq.quotient_homomorphic_image
        hsp_nzd = property_inheritance_classification(:no_zero_divisors)
        @test hsp_nzd.subalgebra && !hsp_nzd.direct_product && !hsp_nzd.quotient_homomorphic_image
    end

    # =========================================================================
    # 9. GEN0-F: Internal Held-Out Unknown Structure Challenge & Negative Evidence
    #    Structure: Idempotent Medial Groupoid (completely new axioms & op name)
    #    Axioms: (x⊗y)⊗(z⊗w) = (x⊗z)⊗(y⊗w),  x⊗x = x
    #    Goal:   (a⊗b)⊗(c⊗c) = (a⊗c)⊗(b⊗c)
    # =========================================================================
    @testset "GEN0-F: Internal Held-Out Unknown Structure & Tamper Rejection" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, G = algebraic_carrier(t0, "HeldOut.G", "Medial G")
        t2, otimes = binary_operation(t1, G, "HeldOut.otimes", "Medial otimes")
        x = alg_var("x", G); y = alg_var("y", G); z = alg_var("z", G); w = alg_var("w", G)
        a = alg_var("a", G); b = alg_var("b", G); c = alg_var("c", G)

        t3, l_medial = declare_equational_law(t2, "HeldOut.medial", "medial",
            alg_app(otimes, alg_app(otimes, x, y), alg_app(otimes, z, w)),
            alg_app(otimes, alg_app(otimes, x, z), alg_app(otimes, y, w)))
        t4, l_idem = declare_equational_law(t3, "HeldOut.idem", "idem",
            alg_app(otimes, x, x), x)

        spec = generative_theory_spec(t4, [G], [otimes], [l_medial, l_idem])
        lhs = alg_app(otimes, alg_app(otimes, a, b), alg_app(otimes, c, c))
        rhs = alg_app(otimes, alg_app(otimes, a, c), alg_app(otimes, b, c))

        trace = search_equational_proof(spec, lhs, rhs; max_depth=3, max_nodes=200)
        @test trace.status === :proved
        t5, thm = compile_equational_proof(spec, trace; key="HeldOut.thm", name="Medial idempotent theorem")
        @test verification_class(thm) == KernelChecked

        # Negative: tampered trace (wrong theory_digest) MUST be rejected!
        bad_trace = EquationalProofTrace("00000000", trace.lhs, trace.rhs, trace.conditions,
            trace.steps, :proved, Pair{AlgTerm, AlgTerm}[], trace.stats)
        @test_throws ArgumentError compile_equational_proof(spec, bad_trace)

        # Negative: registering an axiom whose formula does NOT match the declared equation MUST be rejected!
        @test_throws ArgumentError register_equational_law(t4, "fake", l_idem.evidence,
            alg_app(otimes, x, y), alg_app(otimes, y, x))
    end
end
