using Test
using SetSemantics

@testset "JMC-ST2: Functional-Relation Map Formation & Tag 11 Persistence" begin
    provider = SetSemantics._st2_set_theory_provider()
    caps = provider.capabilities
    issuers = provider.issuers

    function _admit_set(t, k, n)
        c = set_candidate(t, k, n, ObjectKind)
        obls = Tuple(assume_obligation(t, c, lbl) for (lbl, _) in required_obligations(t, c))
        return admit_mathematical(t, c, obls)
    end
    function _admit_map(t, k, n, s, d, tg)
        c = map_candidate(t, k, n, s, d, tg)
        obls = Tuple(assume_obligation(t, c, lbl) for (lbl, _) in required_obligations(t, c))
        return admit_mathematical(t, c, obls)
    end

    # Base theory with primitive set A_raw, and ST0-constructed strict carrier B_strict
    t0 = TheorySnapshot(SemanticSetCore())
    t1, A_decl = _admit_set(t0, "st2.A", "SetA")
    t2, B_raw = _admit_set(t1, "st2.B_raw", "SetB_Raw")

    # Construct B_strict = {b ∈ B_raw : b =_{B_raw} b} via ST0 (gets eq.foundation.extensional.v1)
    B_raw_sym = formal_symbol(B_raw)
    triv_pred_fn = (x, ctx) -> element_equality_formula(B_raw_sym, x, x; formation_context=ctx)
    triv_pred = forall_in(B_raw_sym; name=:x, kind=ObjectKind) do x, ctx
        triv_pred_fn(x, ctx)
    end.body
    compat_f = SetSemantics._bounded_separation_compatibility_formula(B_raw_sym, ObjectKind, triv_pred)
    t3, compat_ax = declare_axiom(t2, "st2.B_compat", "B Compat", compat_f)
    sep_spec = SetSemantics._build_bounded_separation_spec(t3, B_raw, triv_pred_fn, compat_ax)
    sep_res = SetSemantics._admit_bounded_separation(
        t3, sep_spec, caps, issuers, "settheory.bounded_separation.v1", "st2.B_strict";
        display_name="B_Strict", inclusion_key="st2.B_incl", inclusion_name="B_Incl")
    t4 = sep_res.theory
    B_strict = sep_res.carrier

    @test carrier_equality_interpretation(B_raw) == "eq.setoid.declared.v1"
    @test carrier_equality_interpretation(B_strict) == "eq.foundation.extensional.v1"

    # Declare a witness map g0 : A → B_strict to define a relation R(x, y) := y =_{B_strict} g0(x)
    # Note: we do NOT pre-declare the target map f!
    t5, g0 = _admit_map(t4, "st2.g0", "SeedMap", A_decl, A_decl, B_strict)
    A_sym = formal_symbol(A_decl)
    B_sym = formal_symbol(B_strict)
    g0_sym = formal_symbol(g0)

    R_schema = forall_in(A_sym; name=:x, kind=ObjectKind) do x, ctx_x
        forall_in(B_sym; name=:y, kind=ObjectKind, context=ctx_x) do y, ctx_xy
            element_equality_formula(B_sym, y, apply_term(g0_sym, x; context=ctx_xy); formation_context=ctx_xy)
        end
    end

    tot_f = SetSemantics._func_rel_totality_formula(A_sym, ObjectKind, B_sym, ObjectKind, R_schema)
    fn_f  = SetSemantics._func_rel_functionality_formula(A_sym, ObjectKind, B_sym, ObjectKind, R_schema)
    rsp_f = SetSemantics._func_rel_respectfulness_formula(A_sym, ObjectKind, B_sym, ObjectKind, R_schema)

    t6, tot_ax = declare_axiom(t5, "st2.R_tot", "R Totality", tot_f)
    t7, fn_ax  = declare_axiom(t6, "st2.R_fn", "R Functionality", fn_f)
    t8, rsp_ax = declare_axiom(t7, "st2.R_rsp", "R Respectfulness", rsp_f)

    @testset "Case A: Strict Unique Existence -> Graph + MapDeclaration + Map Interface" begin
        spec = SetSemantics._build_functional_relation_map_spec(
            t8, A_decl, B_strict, R_schema,
            declaration_ref(tot_ax), declaration_ref(fn_ax), declaration_ref(rsp_ax))
        res = SetSemantics._admit_functional_relation_map(
            t8, spec, caps, issuers, "settheory.functional_relation_map.v1", "st2.f_auto";
            display_name="AutoMapF")

        t9 = res.theory
        f_decl = res.map_decl
        @test is_map_declaration(f_decl)
        @test verify_map_in_theory(t9, f_decl) == f_decl
        @test map_domain_carrier(t9, f_decl) == A_decl
        @test map_codomain_carrier(t9, f_decl) == B_strict
        @test map_is_total(t9, f_decl)
        @test map_is_respectful(t9, f_decl)
        @test map_provenance_kind(t9, f_decl) == :foundation_constructed
        basis = map_existence_basis(t9, f_decl)
        @test basis.kind == :foundation_derived
        @test basis.capability_id == "settheory.functional_relation_map.v1"
        @test :UniqueChoice in basis.axiom_rules
        @test !(:Choice in basis.axiom_rules)
        @test basis.graph_carrier_ref == declaration_ref(res.graph_result.carrier)
        @test map_has_representative_realization(t9, f_decl)
        @test !map_has_computable_realization(f_decl)

        # KernelChecked theorem depending on the newly formed map f_decl:
        # ∀x∈A, f_auto(x) =_{B_strict} g0(x) (directly from realization_axiom)
        f_sym = formal_symbol(f_decl)
        thm_formula = forall_in(A_sym; name=:x, kind=ObjectKind) do x, ctx
            element_equality_formula(B_sym,
                apply_term(f_sym, x; context=ctx),
                apply_term(g0_sym, x; context=ctx); formation_context=ctx)
        end
        cert = ProofCertificate((HypothesisNode(1),), 1)
        t10, thm = declare_theorem(t9, "st2.f_eq_g0", "AutoMap Equals Seed",
            thm_formula, checked_proof(t9, thm_formula,
                (TopLevelAxiomPremise(declaration_ref(res.realization_axiom)),), cert))
        @test verification_class(thm) == KernelChecked
    end

    @testset "Case B (Negative): Non-trivial Setoid Codomain Rejected" begin
        # B_raw has equality interpretation "eq.setoid.declared.v1" (non-trivial setoid)
        t_b1, g_setoid = _admit_map(t4, "st2.g_setoid", "SeedSetoid", A_decl, A_decl, B_raw)
        R_setoid = forall_in(A_sym; name=:x, kind=ObjectKind) do x, ctx_x
            forall_in(B_raw_sym; name=:y, kind=ObjectKind, context=ctx_x) do y, ctx_xy
                element_equality_formula(B_raw_sym, y, apply_term(formal_symbol(g_setoid), x; context=ctx_xy); formation_context=ctx_xy)
            end
        end
        t_b2, tot_b = declare_axiom(t_b1, "st2.Rb_tot", "Rb Tot",
            SetSemantics._func_rel_totality_formula(A_sym, ObjectKind, B_raw_sym, ObjectKind, R_setoid))
        t_b3, fn_b = declare_axiom(t_b2, "st2.Rb_fn", "Rb Fn",
            SetSemantics._func_rel_functionality_formula(A_sym, ObjectKind, B_raw_sym, ObjectKind, R_setoid))
        t_b4, rsp_b = declare_axiom(t_b3, "st2.Rb_rsp", "Rb Rsp",
            SetSemantics._func_rel_respectfulness_formula(A_sym, ObjectKind, B_raw_sym, ObjectKind, R_setoid))

        @test_throws ArgumentError SetSemantics._build_functional_relation_map_spec(
            t_b4, A_decl, B_raw, R_setoid,
            declaration_ref(tot_b), declaration_ref(fn_b), declaration_ref(rsp_b))
    end

    @testset "Negative Validation: Wrong Evidence / Missing Capability / Tampered Tag 11" begin
        # Wrong evidence (swapping totality and functionality)
        @test_throws ArgumentError SetSemantics._build_functional_relation_map_spec(
            t8, A_decl, B_strict, R_schema,
            declaration_ref(fn_ax), declaration_ref(tot_ax), declaration_ref(rsp_ax))

        # Missing capability (ST1 registry lacks settheory.functional_relation_map.v1)
        spec = SetSemantics._build_functional_relation_map_spec(
            t8, A_decl, B_strict, R_schema,
            declaration_ref(tot_ax), declaration_ref(fn_ax), declaration_ref(rsp_ax))
        st1_caps = SetSemantics._st1_set_theory_provider().capabilities
        @test_throws ArgumentError SetSemantics._admit_functional_relation_map(
            t8, spec, st1_caps, issuers, "settheory.functional_relation_map.v1", "st2.f_fail")

        # Tag 11 encode / replay roundtrip & tamper rejection
        res = SetSemantics._admit_functional_relation_map(
            t8, spec, caps, issuers, "settheory.functional_relation_map.v1", "st2.f_tag11")
        encoded = SetSemantics._encode_tag11_constructed_map_entry(res)
        replayed = SetSemantics._replay_tag11_constructed_map_entry(t8, encoded, caps, issuers)
        @test replayed.map_decl.semantic_id == res.map_decl.semantic_id
        @test replayed.map_decl.digest == res.map_decl.digest
        @test replayed.graph_result.carrier.semantic_id == res.graph_result.carrier.semantic_id

        # Legacy TheoryBundle replay_bundle MUST fail closed on Tag 11 bytes
        @test_throws Exception replay_bundle(encoded)

        # Tampered digest byte MUST fail replay verification
        tampered = copy(encoded)
        tampered[end - 2] = tampered[end - 2] == UInt8('a') ? UInt8('b') : UInt8('a')
        @test_throws Exception SetSemantics._replay_tag11_constructed_map_entry(t8, tampered, caps, issuers)
    end
end
