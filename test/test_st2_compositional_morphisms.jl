using Test
using SetSemantics
using Algebra

@testset "JMC-ST2: Compositional Morphisms & Functional-Relation Map Formation" begin
    provider = SetSemantics._st2_set_theory_provider()

    # Helper to construct a strict carrier via ST0 over a primitive carrier
    function make_strict_carrier(theory, base_carrier, key, name)
        sym = base_carrier.symbol
        triv_pred_fn = (x, ctx) -> element_equality_formula(sym, x, x; formation_context=ctx)
        triv_pred = forall_in(sym; name=:x, kind=ObjectKind) do x, ctx
            triv_pred_fn(x, ctx)
        end.body
        compat_f = SetSemantics._bounded_separation_compatibility_formula(sym, ObjectKind, triv_pred)
        t1, compat_ax = declare_axiom(theory, "$(key)_compat", "$(name) Compat", compat_f)
        sep_spec = SetSemantics._build_bounded_separation_spec(t1, base_carrier.decl, triv_pred_fn, compat_ax)
        sep_res = SetSemantics._admit_bounded_separation(
            t1, sep_spec, provider.capabilities, provider.issuers,
            "settheory.bounded_separation.v1", key;
            display_name=name, inclusion_key="$(key)_incl", inclusion_name="$(name)_Incl")
        t2 = sep_res.theory
        return (t2, qualified_carrier_from_declaration(t2, sep_res.carrier), sep_res)
    end

    t0 = TheorySnapshot(SemanticSetCore())
    t1, A = algebraic_carrier(t0, "st2.A", "CarrierA")
    t2, B_raw = algebraic_carrier(t1, "st2.B_raw", "CarrierB_Raw")
    t3, C_raw = algebraic_carrier(t2, "st2.C_raw", "CarrierC_Raw")
    t4, B_strict, _ = make_strict_carrier(t3, B_raw, "st2.B_strict", "B_Strict")
    t5, C_strict, _ = make_strict_carrier(t4, C_raw, "st2.C_strict", "C_Strict")

    function _admit_map(t, k, n, s, d, tg)
        c = map_candidate(t, k, n, s, d, tg)
        obls = Tuple(assume_obligation(t, c, lbl) for (lbl, _) in required_obligations(t, c))
        return admit_mathematical(t, c, obls)
    end

    # Seed maps f : A → B_strict, g : B_strict → C_strict
    t6, f_map = _admit_map(t5, "st2.f", "MapF", A.decl, A.decl, B_strict.decl)
    f_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t6, f_map)))
    t7, g_map = _admit_map(t6, "st2.g", "MapG", B_strict.decl, B_strict.decl, C_strict.decl)
    g_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t7, g_map)))

    @testset "Case C: Relational Map Composition (S ∘ R) & Wrong-Order Rejection" begin
        # Build R_f : A ↝ B_strict and R_g : B_strict ↝ C_strict via construct_composite_map / relational ops
        res_comp = construct_composite_map(t7, g_map, g_resp, f_map, f_resp, A, B_strict, C_strict,
            "st2.h_comp", "CompositeGF"; provider=provider)
        @test res_comp.mode == :strict_map
        @test is_map_declaration(res_comp.map_result.map_decl)
        @test map_provenance_kind(res_comp.theory, res_comp.map_result.map_decl) == :foundation_constructed

        # Build two relational operations and compose them directly via ST2-D
        t_c1, id_A = _admit_map(t7, "st2.idA", "IdA", A.decl, A.decl, A.decl)
        idA_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_c1, id_A)))
        r_f_res = construct_composite_map(t_c1, f_map, f_resp, id_A, idA_resp, A, A, B_strict,
            "st2.f_via_id", "F_via_Id"; provider=provider)
        t_c2 = r_f_res.theory
        R_f = r_f_res.relational_op

        t_c3, id_B = _admit_map(t_c2, "st2.idB", "IdB", B_strict.decl, B_strict.decl, B_strict.decl)
        idB_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_c3, id_B)))
        r_g_res = construct_composite_map(t_c3, g_map, g_resp, id_B, idB_resp, B_strict, B_strict, C_strict,
            "st2.g_via_id", "G_via_Id"; provider=provider)
        t_c4 = r_g_res.theory
        R_g = r_g_res.relational_op

        t_c5, S_comp_R = compose_relational_operations(t_c4, R_g, R_f, "st2.Rg_o_Rf", "Rg o Rf")
        @test verification_class(S_comp_R.totality) == KernelChecked
        @test verification_class(S_comp_R.functionality) == KernelChecked
        @test verification_class(S_comp_R.respectfulness) == KernelChecked
        @test S_comp_R.signature.input_sorts[1].symbol == A.symbol
        @test S_comp_R.signature.output_sort.symbol == C_strict.symbol

        # Wrong order (R_f ∘ R_g) MUST be rejected because C_strict != A
        @test_throws ArgumentError compose_relational_operations(t_c4, R_f, R_g, "st2.bad_order", "BadOrder")
    end

    @testset "Case D: Cartesian Product Pairing Map ⟨f, g⟩ : X → A × B" begin
        prod_res = construct_cartesian_product_carrier(t7, B_strict, C_strict, "st2.prod_BC", "ProdBC";
            provider=provider)
        t_p1 = prod_res.theory
        t_p2, f2_map = _admit_map(t_p1, "st2.f2", "MapF2", A.decl, A.decl, C_strict.decl)
        f2_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_p2, f2_map)))

        pair_res = construct_product_pairing_map(t_p2, f_map, f_resp, f2_map, f2_resp,
            A, prod_res, "st2.pair_fg", "PairingFG"; provider=provider)
        @test is_map_declaration(pair_res.map_result.map_decl)
        @test map_codomain_carrier(pair_res.theory, pair_res.map_result.map_decl) == prod_res.product_carrier.decl
        @test verification_class(pair_res.relational_op.totality) == KernelChecked
        @test verification_class(pair_res.relational_op.functionality) == KernelChecked
        @test verification_class(pair_res.relational_op.respectfulness) == KernelChecked
    end

    @testset "Case E: Recursive Re-Consumption (Constructed Map -> Restriction Map)" begin
        # First construct h = g ∘ f : A → C_strict
        res_h = construct_composite_map(t7, g_map, g_resp, f_map, f_resp, A, B_strict, C_strict,
            "st2.h_rec", "RecH"; provider=provider)
        t_r1 = res_h.theory
        h_map = res_h.map_result.map_decl
        h_resp = res_h.map_result.map_resp_ref

        # Now construct a subcarrier H ⊆ A via ST0 and form domain restriction h|_H : H → C_strict!
        t_r2, H_sub, sep_H = make_strict_carrier(t_r1, A, "st2.H_sub", "SubH")
        incl_unary = qualify_unary_operation(t_r2, H_sub, A, sep_H.inclusion_map,
            only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_r2, sep_H.inclusion_map))))
        incl_H = subcarrier_inclusion(t_r2, A, H_sub, incl_unary, sep_H.equality_reflection_axiom)

        res_restr = construct_domain_restriction_map(t_r2, h_map, h_resp, incl_H, C_strict,
            "st2.h_restr", "H_Restricted"; provider=provider)
        @test res_restr.mode == :strict_map
        @test is_map_declaration(res_restr.map_result.map_decl)
        @test map_domain_carrier(res_restr.theory, res_restr.map_result.map_decl) == H_sub.decl
        @test map_codomain_carrier(res_restr.theory, res_restr.map_result.map_decl) == C_strict.decl
    end

    @testset "Case E.4 & Case B: Relational Inverse (Strict vs Non-Trivial Setoid)" begin
        # Non-trivial setoid A -> stays RelationalOperation (refuses MapDeclaration)
        A_sym = A.symbol
        B_sym = B_strict.symbol
        f_sym = formal_symbol(f_map)
        inj_f = forall_in(A_sym, a1 -> forall_in(A_sym, a2 ->
            implies_formula(element_equality_formula(B_sym, apply_term(f_sym, a1), apply_term(f_sym, a2)),
                            element_equality_formula(A_sym, a1, a2))))
        surj_f = forall_in(B_sym, b -> exists_in(A_sym, a ->
            element_equality_formula(B_sym, apply_term(f_sym, a), b)))
        t_i1, inj_ax = declare_axiom(t7, "st2.f_inj", "F Inj", inj_f)
        t_i2, surj_ax = declare_axiom(t_i1, "st2.f_surj", "F Surj", surj_f)

        inv_res = construct_relational_inverse(t_i2, f_map, A, B_strict,
            inj_ax, surj_ax,
            "st2.f_inv", "F_Inv"; provider=provider)
        @test inv_res.mode == :relational_operation
        @test inv_res.map_result === nothing
        @test verification_class(inv_res.relational_op.totality) == KernelChecked
        @test verification_class(inv_res.relational_op.functionality) == KernelChecked
    end

    @testset "Case F: Quotient-Valued Map (Setoid R : A ↝ B_raw -> Strict f_Q : A → Q)" begin
        # R : A ↝ B_raw (non-trivial setoid codomain!)
        t_q1, f_raw = _admit_map(t7, "st2.f_raw", "MapRaw", A.decl, A.decl, B_raw.decl)
        f_raw_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_q1, f_raw)))
        t_q2, id_A = _admit_map(t_q1, "st2.idA_q", "IdA_Q", A.decl, A.decl, A.decl)
        idA_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_q2, id_A)))

        r_raw_res = construct_composite_map(t_q2, f_raw, f_raw_resp, id_A, idA_resp, A, A, B_raw,
            "st2.R_setoid", "R_Setoid"; provider=provider)
        @test r_raw_res.mode == :relational_operation
        t_q3 = r_raw_res.theory
        R_setoid = r_raw_res.relational_op

        # Qualified quotient projection q : B_raw → Q (where Q = C_strict has strict equality)
        t_q4, q_map = _admit_map(t_q3, "st2.q_proj", "QuotProj", B_raw.decl, B_raw.decl, C_strict.decl)
        q_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t_q4, q_map)))
        cong_schema = forall_in(B_raw.symbol, x -> forall_in(B_raw.symbol, y ->
            element_equality_formula(B_raw.symbol, x, y)))
        t_q5, q_surj = declare_axiom(t_q4, "st2.q_surj", "Q Surj",
            quotient_surjectivity_formula(B_raw, C_strict, formal_symbol(q_map)))
        t_q6, q_kfwd = declare_axiom(t_q5, "st2.q_kfwd", "Q Kernel Fwd",
            quotient_kernel_fwd_formula(B_raw, C_strict, formal_symbol(q_map), cong_schema))
        t_q7, q_kbwd = declare_axiom(t_q6, "st2.q_kbwd", "Q Kernel Bwd",
            quotient_kernel_bwd_formula(B_raw, C_strict, formal_symbol(q_map), cong_schema))
        q_unary = qualify_unary_operation(t_q7, B_raw, C_strict, q_map, q_resp)
        q_proj = quotient_projection(t_q7, B_raw, C_strict, q_unary, cong_schema,
            q_surj, q_kfwd, q_kbwd)

        qv_res = construct_quotient_valued_map(t_q7, R_setoid, q_proj, "st2.f_Q", "QuotientMapFQ";
            provider=provider)
        @test qv_res.mode == :strict_quotient_map
        @test is_map_declaration(qv_res.map_result.map_decl)
        @test map_domain_carrier(qv_res.theory, qv_res.map_result.map_decl) == A.decl
        @test map_codomain_carrier(qv_res.theory, qv_res.map_result.map_decl) == C_strict.decl
        @test map_provenance_kind(qv_res.theory, qv_res.map_result.map_decl) == :foundation_constructed
    end
end
