using Test
using SetSemantics

struct _IllegalST0Formula <: SetSemantics.FormalFormula end
SetSemantics.is_portable(::_IllegalST0Formula) = true
SetSemantics._check_bound_kinds(::_IllegalST0Formula, ::Tuple) = nothing
SetSemantics._check_only_bvs_free(::_IllegalST0Formula, ::Int, ::String) = nothing

@testset "JMC-ST0: Standalone Bounded Separation (Research Candidate)" begin
    prov = SetSemantics._st0_set_theory_provider()
    base_prov = SetSemantics._default_set_theory_provider()

    # Setup parent theory T0 with carrier A and unary endomorphism f : A -> A
    t0 = TheorySnapshot()
    cA = set_candidate(t0, "st0.A", "A", ObjectKind)
    t1, declA = admit_mathematical(t0, cA, Tuple(assume_obligation(t0, cA, first(o)) for o in required_obligations(cA)))
    cf = map_candidate(t1, "st0.f", "f", declA, declA, declA)
    t2, declf = admit_mathematical(t1, cf, Tuple(assume_obligation(t1, cf, first(o)) for o in required_obligations(t1, cf)))
    A_sym = formal_symbol(declA)
    f_sym = formal_symbol(declf)

    # Declare compatibility axiom for P(x) := f(x) =_A x
    compat_f = forall_in(A_sym, x ->
        forall_in(A_sym, y ->
            implies_formula(
                and_formula(
                    element_equality_formula(A_sym, apply_term(f_sym, x), x),
                    element_equality_formula(A_sym, x, y)
                ),
                element_equality_formula(A_sym, apply_term(f_sym, y), y)
            )
        )
    )
    t3, compat_ax = declare_axiom(t2, "st0.compat", "P compatibility", compat_f)

    # 1. Positive: build spec and admit B = {x in A : f(x) =_A x}
    spec = SetSemantics._build_bounded_separation_spec(
        t3, declA,
        (x, ctx) -> element_equality_formula(A_sym, apply_term(f_sym, x; context=ctx), x; formation_context=ctx),
        compat_ax)
    res = SetSemantics._admit_bounded_separation(
        t3, spec, prov.capabilities, prov.issuers,
        "settheory.bounded_separation.v1", "st0.B";
        display_name="Fix(f)")

    @test res.carrier isa SetSemantics._ConstructedCarrierDeclaration
    @test res.inclusion_map isa MapDeclaration
    @test res.inclusion_map.source_ref == declaration_ref(res.carrier)
    @test res.inclusion_map.target_ref == declaration_ref(declA)
    @test res.defining_extension_provenance.authority_class === :FOUNDATION_CERTIFIED_DEFINING_EXTENSION
    @test res.defining_extension_provenance.contract_mode === :EXACT_SEPARATION

    origin_prov = SetSemantics._carrier_origin_provenance(res.theory, res.carrier)
    @test origin_prov.provenance === SetSemantics._FOUNDATION_CONSTRUCTED_CARRIER
    @test origin_prov.existence_basis_class === :FOUNDATION_DERIVED_EXISTENCE
    @test origin_prov.capability_id == "settheory.bounded_separation.v1"

    # 2. Positive: Recursive bounded separation C = {b in B : Q(b)} over constructed carrier B
    tB = res.theory
    B_sym = formal_symbol(res.carrier)
    cg = map_candidate(tB, "st0.g", "g", res.carrier, res.carrier, res.carrier)
    tB2, declg = admit_mathematical(tB, cg, Tuple(assume_obligation(tB, cg, first(o)) for o in required_obligations(tB, cg)))
    g_sym = formal_symbol(declg)
    compat_Q_f = forall_in(B_sym, x ->
        forall_in(B_sym, y ->
            implies_formula(
                and_formula(
                    element_equality_formula(B_sym, apply_term(g_sym, x), x),
                    element_equality_formula(B_sym, x, y)
                ),
                element_equality_formula(B_sym, apply_term(g_sym, y), y)
            )
        )
    )
    tB3, compat_Q_ax = declare_axiom(tB2, "st0.compat_Q", "Q compatibility", compat_Q_f)
    spec_C = SetSemantics._build_bounded_separation_spec(
        tB3, res.carrier,
        (b, ctx) -> element_equality_formula(B_sym, apply_term(g_sym, b; context=ctx), b; formation_context=ctx),
        compat_Q_ax)
    res_C = SetSemantics._admit_bounded_separation(
        tB3, spec_C, prov.capabilities, prov.issuers,
        "settheory.bounded_separation.v1", "st0.C";
        display_name="Fix(g)")
    @test res_C.carrier isa SetSemantics._ConstructedCarrierDeclaration
    @test res_C.inclusion_map.source_ref == declaration_ref(res_C.carrier)
    @test res_C.inclusion_map.target_ref == declaration_ref(res.carrier)

    # 3. Isolated replay succeeds and matches carrier identity
    encoded = SetSemantics._encode_bounded_separation_replay_artifact(res)
    replayed = SetSemantics._replay_bounded_separation(t3, encoded, prov.capabilities, prov.issuers)
    @test replayed.carrier.semantic_id == res.carrier.semantic_id
    @test replayed.carrier.digest == res.carrier.digest
    @test replayed.inclusion_map.digest == res.inclusion_map.digest

    # 4. Formal TheoryBundle export MUST reject constructed carrier (no provenance loss)
    @test_throws Exception encode_artifact(theory_bundle(res.theory))

    # 5. Negative tests (Section 13)
    # 5a. Missing foundation capability
    @test_throws ArgumentError SetSemantics._admit_bounded_separation(
        t3, spec, base_prov.capabilities, base_prov.issuers,
        "settheory.bounded_separation.v1", "st0.B_nocap")

    # 5b. Unbound free variable (ParameterTerm) in predicate
    free_p = ParameterTerm("unbound_p", ObjectKind)
    @test_throws ArgumentError SetSemantics._build_bounded_separation_spec(
        t3, declA,
        (x, ctx) -> element_equality_formula(A_sym, x, free_p; formation_context=ctx),
        compat_ax)

    # 5c. Wrong compatibility evidence (formula mismatch)
    wrong_compat_f = forall_in(A_sym, x -> element_equality_formula(A_sym, x, x))
    t3_wrong, wrong_ax = declare_axiom(t3, "st0.wrong_compat", "Wrong", wrong_compat_f)
    @test_throws ArgumentError SetSemantics._build_bounded_separation_spec(
        t3_wrong, declA,
        (x, ctx) -> element_equality_formula(A_sym, apply_term(f_sym, x; context=ctx), x; formation_context=ctx),
        wrong_ax)

    # 5d. Foreign TheorySnapshot compatibility evidence
    t_other = TheorySnapshot()
    cA2 = set_candidate(t_other, "st0.A2", "A2", ObjectKind)
    t_other1, declA2 = admit_mathematical(t_other, cA2, Tuple(assume_obligation(t_other, cA2, first(o)) for o in required_obligations(cA2)))
    t_other2, foreign_ax = declare_axiom(t_other1, "st0.foreign", "Foreign",
        forall_in(formal_symbol(declA2), x -> element_equality_formula(formal_symbol(declA2), x, x)))
    @test_throws Exception SetSemantics._build_bounded_separation_spec(
        t3, declA,
        (x, ctx) -> element_equality_formula(A_sym, apply_term(f_sym, x; context=ctx), x; formation_context=ctx),
        foreign_ax)

    # 5e. Replay into parent theory missing dependencies fails
    @test_throws Exception SetSemantics._replay_bounded_separation(t1, encoded, prov.capabilities, prov.issuers)

    # 5f. Tampered replay bytes fail
    tampered = copy(encoded)
    tampered[end] = xor(tampered[end], 0xFF)
    @test_throws Exception SetSemantics._replay_bounded_separation(t3, tampered, prov.capabilities, prov.issuers)

    # 6. ImpliesFormula regression tests (bounded separation Δ₀ predicate check)
    @testset "ImpliesFormula bounded separation regression" begin
        # 6.1 Legal bounded implication: (f(x) =_A x) ⇒ (f(f(x)) =_A x)
        imp_pred_fn = (x, ctx) -> implies_formula(
            element_equality_formula(A_sym, apply_term(f_sym, x; context=ctx), x; formation_context=ctx),
            element_equality_formula(A_sym, apply_term(f_sym, apply_term(f_sym, x; context=ctx); context=ctx), x; formation_context=ctx))
        imp_compat_f = forall_in(A_sym) do x, ctx_x
            forall_in(A_sym; context=ctx_x) do y, ctx_xy
                implies_formula(
                    and_formula(imp_pred_fn(x, ctx_xy), element_equality_formula(A_sym, x, y; formation_context=ctx_xy)),
                    imp_pred_fn(y, ctx_xy))
            end
        end
        t_imp, imp_compat_ax = declare_axiom(t2, "st0.imp_compat", "Implication P compatibility", imp_compat_f)
        spec_imp = SetSemantics._build_bounded_separation_spec(t_imp, declA, imp_pred_fn, imp_compat_ax)
        res_imp = SetSemantics._admit_bounded_separation(
            t_imp, spec_imp, prov.capabilities, prov.issuers,
            "settheory.bounded_separation.v1", "st0.B_imp";
            display_name="ImpSub")
        @test res_imp.carrier isa SetSemantics._ConstructedCarrierDeclaration
        @test res_imp.inclusion_map isa MapDeclaration
        enc_imp = SetSemantics._encode_bounded_separation_replay_artifact(res_imp)
        rep_imp = SetSemantics._replay_bounded_separation(t_imp, enc_imp, prov.capabilities, prov.issuers)
        @test rep_imp.carrier.digest == res_imp.carrier.digest

        # 6.2 Nested implication: ((f(x) = x) ⇒ (x = x)) ⇒ (f(x) = x)
        nested_pred_fn = (x, ctx) -> implies_formula(
            implies_formula(
                element_equality_formula(A_sym, apply_term(f_sym, x; context=ctx), x; formation_context=ctx),
                element_equality_formula(A_sym, x, x; formation_context=ctx)),
            element_equality_formula(A_sym, apply_term(f_sym, x; context=ctx), x; formation_context=ctx))
        nested_compat_f = forall_in(A_sym) do x, ctx_x
            forall_in(A_sym; context=ctx_x) do y, ctx_xy
                implies_formula(
                    and_formula(nested_pred_fn(x, ctx_xy), element_equality_formula(A_sym, x, y; formation_context=ctx_xy)),
                    nested_pred_fn(y, ctx_xy))
            end
        end
        t_nest, nest_compat_ax = declare_axiom(t2, "st0.nest_compat", "Nested imp compatibility", nested_compat_f)
        spec_nest = SetSemantics._build_bounded_separation_spec(t_nest, declA, nested_pred_fn, nest_compat_ax)
        res_nest = SetSemantics._admit_bounded_separation(
            t_nest, spec_nest, prov.capabilities, prov.issuers,
            "settheory.bounded_separation.v1", "st0.B_nest";
            display_name="NestImpSub")
        @test res_nest.carrier isa SetSemantics._ConstructedCarrierDeclaration

        # 6.3 Implication combined with bounded quantifiers (∀y∈A and ∃y∈A)
        quant_imp_fn = (x, ctx) -> forall_in(A_sym; context=ctx) do y, ctx_xy
            implies_formula(
                element_equality_formula(A_sym, apply_term(f_sym, y; context=ctx_xy), x; formation_context=ctx_xy),
                exists_in(A_sym; context=ctx_xy) do z, ctx_xyz
                    element_equality_formula(A_sym, apply_term(f_sym, z; context=ctx_xyz), y; formation_context=ctx_xyz)
                end)
        end
        qimp_compat_f = forall_in(A_sym) do x, ctx_x
            forall_in(A_sym; context=ctx_x) do y, ctx_xy
                implies_formula(
                    and_formula(quant_imp_fn(x, ctx_xy), element_equality_formula(A_sym, x, y; formation_context=ctx_xy)),
                    quant_imp_fn(y, ctx_xy))
            end
        end
        t_qimp, qimp_compat_ax = declare_axiom(t2, "st0.qimp_compat", "Quantified imp compatibility", qimp_compat_f)
        spec_qimp = SetSemantics._build_bounded_separation_spec(t_qimp, declA, quant_imp_fn, qimp_compat_ax)
        res_qimp = SetSemantics._admit_bounded_separation(
            t_qimp, spec_qimp, prov.capabilities, prov.issuers,
            "settheory.bounded_separation.v1", "st0.B_qimp";
            display_name="QuantImpSub")
        @test res_qimp.carrier isa SetSemantics._ConstructedCarrierDeclaration

        # 6.4 Both antecedent and consequent are genuinely checked (illegal formula in either is rejected)
        eq_bv0 = forall_in(A_sym, (x, ctx) -> element_equality_formula(A_sym, x, x; formation_context=ctx)).body
        @test_throws ArgumentError SetSemantics._verify_bounded_czf_predicate(
            ImpliesFormula(_IllegalST0Formula(), eq_bv0), ObjectKind)
        @test_throws ArgumentError SetSemantics._verify_bounded_czf_predicate(
            ImpliesFormula(eq_bv0, _IllegalST0Formula()), ObjectKind)

        # 6.5 Unbound free variable inside implication antecedent or consequent is still rejected
        @test_throws ArgumentError SetSemantics._build_bounded_separation_spec(
            t_imp, declA,
            (x, ctx) -> implies_formula(
                element_equality_formula(A_sym, x, free_p; formation_context=ctx),
                element_equality_formula(A_sym, x, x; formation_context=ctx)),
            imp_compat_ax)
        @test_throws ArgumentError SetSemantics._build_bounded_separation_spec(
            t_imp, declA,
            (x, ctx) -> implies_formula(
                element_equality_formula(A_sym, x, x; formation_context=ctx),
                element_equality_formula(A_sym, x, free_p; formation_context=ctx)),
            imp_compat_ax)

        # 6.6 Missing/mismatched compatibility evidence for implication predicate is still rejected
        @test_throws ArgumentError SetSemantics._build_bounded_separation_spec(
            t3_wrong, declA, imp_pred_fn, wrong_ax)

        # 6.7 Mathematical sort/kind mismatch on implication predicate is still rejected
        @test_throws ArgumentError SetSemantics._verify_bounded_czf_predicate(
            ImpliesFormula(eq_bv0, eq_bv0), SetKind)
    end
end
