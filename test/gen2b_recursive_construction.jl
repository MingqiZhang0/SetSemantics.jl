using Test
using SetSemantics
using Algebra

# Helper to build a minimal carrier + inclusion in a TheorySnapshot
_mk_theory() = TheorySnapshot(SemanticSetCore())

function _mk_carrier(t, key, name)
    return algebraic_carrier(t, key, name)
end

function _mk_inclusion(t, parent_car, sub_car, key, name)
    t, op = unary_operation(t, sub_car, parent_car, key, name)
    t, inj_ax = declare_axiom(t, "$(key).inj", "$(name) injectivity",
        injective_map_formula(sub_car.symbol, parent_car.symbol, op.op_sym))
    inc = subcarrier_inclusion(t, parent_car, sub_car, op, inj_ax)
    return t, inc
end

@testset "JMC-GEN2B: Recursive Mathematical Construction & SetTheory Bridge" begin

    # -----------------------------------------------------------------------
    # 1. Fail-Closed Relation Schema Substitution (GEN2B-B Section 5.3)
    # -----------------------------------------------------------------------
    @testset "1. Fail-Closed Relation Schema Substitution" begin
        t = _mk_theory()
        t, A = _mk_carrier(t, "s.A", "A")
        t, B = _mk_carrier(t, "s.B", "B")
        t, f_op = unary_operation(t, A, B, "s.f", "f")
        f_sym = f_op.op_sym

        sig = OperationSignature((A, A), B; totality=:total)
        # Nested quantifiers + repeated vars + composite map term
        schema = build_relation_schema(sig, (x1, x2, y) ->
            exists_in(A.symbol, z ->
                and_formula(
                    element_equality_formula(A.symbol, z, x1),
                    and_formula(
                        element_equality_formula(B.symbol, apply_term(f_sym, z), y),
                        element_equality_formula(A.symbol, x1, x2)
                    )
                )
            )
        )
        p1 = ParameterTerm("p1", ObjectKind)
        p2 = ParameterTerm("p2", ObjectKind)
        py = ParameterTerm("py", ObjectKind)
        ctx = FormationContext(membership_formula(p1, A.symbol), membership_formula(p2, A.symbol), membership_formula(py, B.symbol))
        inst = instantiate_relation_schema(schema, FormalTerm[p1, p2], py; context=ctx)
        @test inst isa ExistsInFormula

        # Fail-closed test: unsupported FormalTerm (e.g., EmptySetTerm via empty_set) must throw ArgumentError
        bad_schema = build_relation_schema(OperationSignature((A,), A; totality=:total), (x, y) ->
            membership_formula(x, empty_set(A.symbol; element_kind=ObjectKind))
        )
        @test_throws ArgumentError instantiate_relation_schema(bad_schema, FormalTerm[p1], p2; context=ctx)
    end

    # -----------------------------------------------------------------------
    # 2. Case C: Non-Saturated Countermodel & Output Saturation Theorems (GEN2B-B)
    # -----------------------------------------------------------------------
    @testset "2. Case C: Non-Saturated Countermodel & Saturation Theorems" begin
        # Finite semantic model verification (Section 5.1):
        # S = {0, 1}, 0 ≈ 1. M(x, y) iff y === 0 (strict representative). H = {h}, ι(h) = 1.
        S = (0, 1)
        eq_S(a, b) = true # 0 ≈ 1
        M_raw(x, y) = (y == 0)
        M_sat(x, y) = any(v -> M_raw(x, v) && eq_S(v, y), S)
        H = (:h,)
        iota(h) = 1
        @test all(x -> any(y -> M_raw(x, y), S), S) # raw total
        @test all(x -> all(y1 -> all(y2 -> !(M_raw(x, y1) && M_raw(x, y2)) || eq_S(y1, y2), S), S), S) # raw functional
        @test all(h -> any(v -> M_raw(iota(h), v) && any(k -> eq_S(v, iota(k)), H), S), H) # H closed mod ≈
        # Direct restriction M(ι(h), ι(k)) fails totality:
        @test !all(h -> any(k -> M_raw(iota(h), iota(k)), H), H)
        # Saturated induced relation ∃v∈S, M(ι(h), v) ∧ v ≈ ι(k) succeeds totality:
        @test all(h -> any(k -> any(v -> M_raw(iota(h), v) && eq_S(v, iota(k)), S), H), H)

        # KernelChecked proof of all 6 saturation theorems on a formal RelationalOperation
        t = _mk_theory()
        t, S_car = _mk_carrier(t, "sat.S", "S")
        t, f_op = unary_operation(t, S_car, S_car, "sat.f", "f")
        sig = operation_signature(f_op)
        M_schema = operation_graph_schema(f_op)
        t, tot_ax = declare_axiom(t, "sat.tot", "tot", relational_totality_formula(sig, M_schema))
        t, func_ax = declare_axiom(t, "sat.func", "func", relational_functionality_formula(sig, M_schema))
        t, resp_ax = declare_axiom(t, "sat.resp", "resp", relational_respectfulness_formula(sig, M_schema))
        rel_f = qualify_relational_operation(t, "sat.rel_f", "rel_f", sig, M_schema, tot_ax, func_ax, resp_ax)

        res = prove_saturated_relation_properties(t, rel_f; key_prefix="gen2b.sat_f")
        @test res.sat_op isa RelationalOperation
        @test res.totality isa Theorem
        @test res.functionality isa Theorem
        @test res.respectfulness isa Theorem
        @test res.output_saturation isa Theorem
        @test res.graph_inclusion isa Theorem
        @test res.same_value isa Theorem
    end

    # -----------------------------------------------------------------------
    # 3. Case A & Case D: Two-Level Substructure A -> B -> C + Full Theory Re-Consumption
    # -----------------------------------------------------------------------
    @testset "3. Case A & D: Two-Level Substructure A -> B -> C & Re-Consumption" begin
        t = _mk_theory()
        t, A = _mk_carrier(t, "ad.A", "A")
        t, B = _mk_carrier(t, "ad.B", "B")
        t, C = _mk_carrier(t, "ad.C", "C")
        t, inc_BA = _mk_inclusion(t, A, B, "ad.iota_BA", "ι_BA")
        t, inc_CB = _mk_inclusion(t, B, C, "ad.j_CB", "j_CB")

        # Verify composed injection injectivity (Section 6.2)
        t, comp_inj = prove_composed_injection_injectivity(t, inc_CB, inc_BA; key="ad.comp_inj")
        @test comp_inj isa Theorem

        # Parent algebra A: unary involutive/idempotent operation f with law f(f(x)) = x
        t, f_op = unary_operation(t, A, A, "ad.f", "f")
        xA = alg_var("x", A)
        t, law_inv = declare_equational_law(t, "ad.law.inv", "involution",
            alg_app(f_op, alg_app(f_op, xA)), xA)
        spec_A = generative_theory_spec(t, [A], UniversalOperation[f_op], [law_inv])

        # Level 1: A -> B (with full theory inheritance!)
        inc_map_1 = Dict(A.decl.semantic_key => inc_BA)
        cl_ob_1 = substructure_closure_obligations(spec_A, Dict(A.decl.semantic_key => (B, inc_BA.inclusion_op.op_sym)))
        t, cl_ev_1 = declare_axiom(t, "ad.cl1", "closure B", cl_ob_1[1].formula)
        t, sub_B = construct_relational_subalgebra(t, spec_A, inc_map_1,
            Dict(operation_key(f_op) => cl_ev_1); key_prefix="ad.subB", inherit_laws=true)
        @test sub_B.status === :full_equational_theory_inherited
        @test length(sub_B.sub_spec.laws) == 1
        f_B = sub_B.op_map[operation_key(f_op)]
        @test f_B isa RelationalOperation

        # Level 2: B -> C using the EXACT SAME generic mechanism on RelationalOperation f_B!
        inc_map_2 = Dict(B.decl.semantic_key => inc_CB)
        cl_ob_2 = substructure_closure_obligations(sub_B.sub_spec, Dict(B.decl.semantic_key => (C, inc_CB.inclusion_op.op_sym)))
        t, cl_ev_2 = declare_axiom(t, "ad.cl2", "closure C", cl_ob_2[1].formula)
        t, sub_C = construct_relational_subalgebra(t, sub_B.sub_spec, inc_map_2,
            Dict(operation_key(f_B) => cl_ev_2); key_prefix="ad.subC", inherit_laws=true)
        @test sub_C.status === :full_equational_theory_inherited
        @test length(sub_C.sub_spec.laws) == 1
        f_C = sub_C.op_map[operation_key(f_B)]
        @test f_C isa RelationalOperation
        @test sub_C.sub_spec.laws[1].evidence isa Theorem

        # Case D: Re-consume sub_C.sub_spec to prove a NEW non-trivial goal f_C(f_C(f_C(x))) = f_C(x)!
        xC = alg_var("x", C)
        f3_x = alg_app(f_C, alg_app(f_C, alg_app(f_C, xC)))
        f1_x = alg_app(f_C, xC)
        drv = prove_equational_goal(sub_C.sub_spec, f3_x, f1_x;
            compositional=true,
            key="ad.thm.f3_eq_f", name="f_C^3(x) = f_C(x) in C")
        if drv.theorem === nothing
            @info "prove_equational_goal failed" status=drv.status err=drv.error_message
        end
        @test drv.status === :kernel_checked
        @test drv.theorem isa Theorem
        t = drv.theory !== nothing ? drv.theory : t

        # Conditional equational identity inheritance (Section 7.3): f(x) = f(y) => x = y
        yA = alg_var("y", A)
        t, law_cond = declare_equational_law(t, "ad.law.cancel", "f_injective", xA, yA;
            conditions=[alg_app(f_op, xA) => alg_app(f_op, yA)])
        t, cond_B_thm = inherit_equational_identity(t, sub_B, law_cond; key="ad.cond_B")
        @test cond_B_thm isa Theorem

        # Independent Julia process TheoryBundle replay of the 2-level theorem (Section 12)
        bundle = TheoryBundle(t)
        bytes = encode_bundle(bundle)
        expected_digest = string(theory_digest(t))
        mktempdir() do tmpdir
            bpath = joinpath(tmpdir, "gen2b_case_ad.bundle")
            write(bpath, bytes)
            k = semantic_key(sub_C.sub_spec.laws[1].evidence)
            script = """
            using SetSemantics
            res = replay_bundle(read($(repr(bpath))))
            t2 = res.theory
            println("DIGEST=", theory_digest(t2))
            d = only(filter(x -> semantic_key(x) == $(repr(k)), declarations(t2)))
            println("THM=", verification_class(d))
            """
            proj = Base.active_project()
            out = read(`$(Base.julia_cmd()) --project=$proj --startup-file=no -e $script`, String)
            @test occursin("DIGEST=$(expected_digest)", out)
            @test occursin("THM=KernelChecked", out)
        end
    end

    # -----------------------------------------------------------------------
    # 4. Case B: Multi-Sorted Relational Algebra (R, M with action α : R × M → M)
    # -----------------------------------------------------------------------
    @testset "4. Case B: Multi-Sorted Relational Action α : R × M → M" begin
        t = _mk_theory()
        t, R = _mk_carrier(t, "b.R", "R")
        t, M = _mk_carrier(t, "b.M", "M")
        t, R1 = _mk_carrier(t, "b.R1", "R1")
        t, M1 = _mk_carrier(t, "b.M1", "M1")
        t, inc_R = _mk_inclusion(t, R, R1, "b.iR", "iR")
        t, inc_M = _mk_inclusion(t, M, M1, "b.iM", "iM")

        # Declare a RelationalOperation α : R × M → M (using a product presentation's graph)
        t, act_het = heterogeneous_binary_operation(t, R, M, M, "b.act", "act")
        sig_act = operation_signature(act_het)
        M_act = operation_graph_schema(act_het)
        t, tot_a = declare_axiom(t, "b.act.tot", "tot", relational_totality_formula(sig_act, M_act))
        t, func_a = declare_axiom(t, "b.act.func", "func", relational_functionality_formula(sig_act, M_act))
        t, resp_a = declare_axiom(t, "b.act.resp", "resp", relational_respectfulness_formula(sig_act, M_act))
        rel_act = qualify_relational_operation(t, "b.rel_act", "α", sig_act, M_act, tot_a, func_a, resp_a)

        r = alg_var("r", R); m = alg_var("m", M)
        t, law_idem = declare_equational_law(t, "b.law.idem", "action_idem",
            alg_app(rel_act, r, alg_app(rel_act, r, m)), alg_app(rel_act, r, m))
        spec_RM = generative_theory_spec(t, [R, M], UniversalOperation[rel_act], [law_idem])

        incls = Dict(R.decl.semantic_key => inc_R, M.decl.semantic_key => inc_M)
        cl_obs = substructure_closure_obligations(spec_RM, Dict(
            R.decl.semantic_key => (R1, inc_R.inclusion_op.op_sym),
            M.decl.semantic_key => (M1, inc_M.inclusion_op.op_sym)
        ))
        t, cl_ev = declare_axiom(t, "b.cl", "closure", cl_obs[1].formula)
        t, sub_RM = construct_relational_subalgebra(t, spec_RM, incls,
            Dict(operation_key(rel_act) => cl_ev); key_prefix="b.sub", inherit_laws=true)
        @test sub_RM.status === :full_equational_theory_inherited
        @test length(sub_RM.sub_spec.laws) == 1
        @test sub_RM.sub_spec.laws[1].evidence isa Theorem
    end

    # -----------------------------------------------------------------------
    # 5. Case E: Equalizer Unified Construction (f, g : A → B, non-identity)
    # -----------------------------------------------------------------------
    @testset "5. Case E: Equalizer Closure Proof (f, g : A → B)" begin
        t = _mk_theory()
        t, A = _mk_carrier(t, "e.A", "A")
        t, B = _mk_carrier(t, "e.B", "B")
        t, H = _mk_carrier(t, "e.H", "H")
        t, inc_HA = _mk_inclusion(t, A, H, "e.iota", "ι")

        t, uA = unary_operation(t, A, A, "e.uA", "uA")
        t, uB = unary_operation(t, B, B, "e.uB", "uB")

        t, f_op = unary_operation(t, A, B, "e.f", "f")
        t, g_op = unary_operation(t, A, B, "e.g", "g")

        specA = generative_theory_spec(t, [A], UniversalOperation[uA], EquationalLaw[])
        specB = generative_theory_spec(t, [B], UniversalOperation[uB], EquationalLaw[])
        f_pres_ob = homomorphism_preservation_obligations(specA, specB, Dict(A.decl.semantic_key => f_op.op_sym), [uA => uB])[1].formula
        g_pres_ob = homomorphism_preservation_obligations(specA, specB, Dict(A.decl.semantic_key => g_op.op_sym), [uA => uB])[1].formula
        t, f_pres = declare_axiom(t, "e.f_pres", "f pres", f_pres_ob)
        t, g_pres = declare_axiom(t, "e.g_pres", "g pres", g_pres_ob)
        t, sound_ev = declare_axiom(t, "e.sound", "eq sound", equalizer_image_soundness_formula(inc_HA, f_op, g_op))
        t, comp_ev = declare_axiom(t, "e.comp", "eq comp", equalizer_image_completeness_formula(inc_HA, f_op, g_op))

        t, cl_thm = prove_equalizer_closure(t, uA, uB,
            Dict(A.decl.semantic_key => f_op), Dict(A.decl.semantic_key => g_op),
            f_pres, g_pres,
            Dict(A.decl.semantic_key => inc_HA),
            Dict(A.decl.semantic_key => sound_ev),
            Dict(A.decl.semantic_key => comp_ev);
            key="e.eq_cl")
        @test cl_thm isa Theorem
    end

    # -----------------------------------------------------------------------
    # 6. Case F: Generic Quotient Operation Prototype (GEN2B-G)
    # -----------------------------------------------------------------------
    @testset "6. Case F: Generic Quotient Relational Operation" begin
        t = _mk_theory()
        t, A = _mk_carrier(t, "f.A", "A")
        t, Q = _mk_carrier(t, "f.Q", "Q")
        t, pi_op = unary_operation(t, A, Q, "f.pi", "π")

        # Congruence relation R(x, y) := π(x) =_Q π(y)
        rel_sig = OperationSignature((A,), A; totality=:total)
        R_schema = build_relation_schema(rel_sig, (x, y) ->
            element_equality_formula(Q.symbol, apply_term(pi_op.op_sym, x), apply_term(pi_op.op_sym, y)))

        t, surj_ev = declare_axiom(t, "f.surj", "surj", quotient_surjectivity_formula(A, Q, pi_op.op_sym))
        t, kfwd_ev = declare_axiom(t, "f.kfwd", "kfwd", quotient_kernel_fwd_formula(A, Q, pi_op.op_sym, R_schema))
        t, kbwd_ev = declare_axiom(t, "f.kbwd", "kbwd", quotient_kernel_bwd_formula(A, Q, pi_op.op_sym, R_schema))
        qproj = quotient_projection(t, A, Q, pi_op, R_schema, surj_ev, kfwd_ev, kbwd_ev)

        # RelationalOperation on A
        t, u_op = unary_operation(t, A, A, "f.u", "u")
        u_sig = operation_signature(u_op)
        M_u = operation_graph_schema(u_op)
        t, tot_u = declare_axiom(t, "f.u.tot", "tot", relational_totality_formula(u_sig, M_u))
        t, func_u = declare_axiom(t, "f.u.func", "func", relational_functionality_formula(u_sig, M_u))
        t, resp_u = declare_axiom(t, "f.u.resp", "resp", relational_respectfulness_formula(u_sig, M_u))
        rel_u = qualify_relational_operation(t, "f.rel_u", "u_rel", u_sig, M_u, tot_u, func_u, resp_u)

        specA = generative_theory_spec(t, [A], UniversalOperation[rel_u], EquationalLaw[])
        cong_ob = congruence_compatibility_obligations(specA, Dict(
            A.decl.semantic_key => (x, y) -> instantiate_relation_schema(R_schema, FormalTerm[x], y)
        ))[1].formula
        t, cong_ev = declare_axiom(t, "f.cong", "cong", cong_ob)

        t, q_u = construct_quotient_relational_operation(t, rel_u,
            Dict(A.decl.semantic_key => qproj), cong_ev; key_prefix="f.quot_u")
        @test q_u isa RelationalOperation
        @test q_u.totality isa Theorem
        @test q_u.functionality isa Theorem
        @test q_u.respectfulness isa Theorem
    end
end
