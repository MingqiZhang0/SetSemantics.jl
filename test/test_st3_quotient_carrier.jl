using Test
using SetSemantics

const SS = SetSemantics

function _make_set_theory_with_relation(set_key::String, rel_key::String)
    t0 = TheorySnapshot(SemanticSetCore())
    sc = set_candidate(t0, set_key, set_key, ObjectKind)
    s_obls = Tuple(assume_obligation(t0, sc, lbl) for (lbl, _) in required_obligations(t0, sc))
    t1, A_decl = admit_mathematical(t0, sc, s_obls)
    A_sym = formal_symbol(A_decl)
    # Declare a formal relation E on A x A
    r_cand = relation_candidate(t1, rel_key, rel_key, A_decl, A_decl)
    r_obls = Tuple(assume_obligation(t1, r_cand, lbl) for (lbl, _) in required_obligations(t1, r_cand))
    t2, E_decl = admit_mathematical(t1, r_cand, r_obls)
    E_sym = formal_symbol(E_decl)
    rel_schema = forall_in(A_sym; name=:x, kind=ObjectKind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=ObjectKind, context=ctx_x) do y, ctx_xy
            relation_formula(E_sym, x, y; formation_context=ctx_xy)
        end
    end
    return t2, A_decl, E_decl, rel_schema
end

function _admit_equiv_axioms(t::TheorySnapshot, A_decl, rel_schema::FormalFormula, pfx::String)
    A_sym = formal_symbol(A_decl)
    A_kind = element_kind(A_decl)
    t1, refl_ax = declare_axiom(t, "$(pfx)_refl", "$(pfx) Refl",
        SS._quotient_reflexivity_formula(A_sym, A_kind, rel_schema))
    t2, sym_ax = declare_axiom(t1, "$(pfx)_sym", "$(pfx) Sym",
        SS._quotient_symmetry_formula(A_sym, A_kind, rel_schema))
    t3, trans_ax = declare_axiom(t2, "$(pfx)_trans", "$(pfx) Trans",
        SS._quotient_transitivity_formula(A_sym, A_kind, rel_schema))
    t4, compat_ax = declare_axiom(t3, "$(pfx)_compat", "$(pfx) EqCompat",
        SS._quotient_eq_compat_formula(A_sym, A_kind, rel_schema))
    return t4, refl_ax, sym_ax, trans_ax, compat_ax
end

@testset "JMC-ST3: Constructed Quotient Carriers & Canonical Projections" begin
    prov = SS._st3_set_theory_provider()

    @testset "Case A: General Constructed Quotient Carrier Q = A / E" begin
        t, A_decl, E_decl, rel_schema = _make_set_theory_with_relation("A_gen", "E_gen")
        t, refl_ax, sym_ax, trans_ax, compat_ax = _admit_equiv_axioms(t, A_decl, rel_schema, "eqA")

        spec = SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(sym_ax),
            declaration_ref(trans_ax), declaration_ref(compat_ax))
        res = SS._admit_quotient_carrier(
            t, spec, prov.capabilities, prov.issuers,
            "settheory.quotient_carrier.v1", "Q_gen";
            display_name="A/E", proj_key="q_gen", proj_name="q")

        Q = res.carrier
        @test is_carrier_declaration(Q)
        @test carrier_provenance_kind(Q) === :foundation_constructed
        @test carrier_equality_interpretation(Q) == "eq.foundation.extensional.v1"
        @test SS._is_strict_equality_interpretation(carrier_equality_interpretation(Q))

        basis = carrier_existence_basis(res.theory, Q)
        @test basis.kind === :foundation_derived
        @test basis.capability_id == "settheory.quotient_carrier.v1"
        @test basis.construction_kind === :QuotientCarrier
        @test basis.contract_mode === :STRICT_UNIQUE_EXISTENCE
        @test :ParameterizedSeparation in basis.axiom_rules
        @test :FunctionalReplacement in basis.axiom_rules
        @test :Extensionality in basis.axiom_rules
        @test !(:Powerset in basis.axiom_rules)

        # Canonical projection & defining extension axioms
        @test res.proj_map isa MapDeclaration
        @test res.surjectivity_axiom isa Axiom
        @test res.kernel_fwd_axiom isa Axiom
        @test res.kernel_bwd_axiom isa Axiom
        @test res.class_family isa SS._ParameterizedSeparationFamily
    end

    @testset "Case C: Empty Carrier Quotient (No Non-emptiness Assumption)" begin
        t, A_decl, E_decl, rel_schema = _make_set_theory_with_relation("A_empty", "E_empty")
        A_sym = formal_symbol(A_decl)
        # Assert A is empty: ∀x∈A, ⊥
        t, empty_ax = declare_axiom(t, "A_is_empty", "A is empty",
            forall_in(A_sym; name=:x, kind=ObjectKind) do _x, _ctx
                BottomFormula()
            end)
        t, refl_ax, sym_ax, trans_ax, compat_ax = _admit_equiv_axioms(t, A_decl, rel_schema, "eqEmpty")

        spec = SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(sym_ax),
            declaration_ref(trans_ax), declaration_ref(compat_ax))
        res = SS._admit_quotient_carrier(
            t, spec, prov.capabilities, prov.issuers,
            "settheory.quotient_carrier.v1", "Q_empty";
            display_name="Empty/E", proj_key="q_empty", proj_name="q_empty")
        @test is_carrier_declaration(res.carrier)
        @test carrier_provenance_kind(res.carrier) === :foundation_constructed
    end

    @testset "ST3-K: Tag 10 Persistence & Deterministic Replay" begin
        t, A_decl, E_decl, rel_schema = _make_set_theory_with_relation("A_pers", "E_pers")
        t, refl_ax, sym_ax, trans_ax, compat_ax = _admit_equiv_axioms(t, A_decl, rel_schema, "eqPers")

        spec = SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(sym_ax),
            declaration_ref(trans_ax), declaration_ref(compat_ax))
        res = SS._admit_quotient_carrier(
            t, spec, prov.capabilities, prov.issuers,
            "settheory.quotient_carrier.v1", "Q_pers";
            display_name="Q_pers", proj_key="q_pers", proj_name="q_pers")

        encoded = SS._encode_tag10_constructed_carrier_entry(res)
        replayed = SS._replay_tag10_constructed_carrier_entry(
            t, encoded, prov.capabilities, prov.issuers)

        @test replayed.carrier.semantic_id == res.carrier.semantic_id
        @test replayed.carrier.digest == res.carrier.digest
        @test replayed.proj_map.semantic_id == res.proj_map.semantic_id
        @test replayed.proj_map.digest == res.proj_map.digest
        @test carrier_provenance_kind(replayed.carrier) === :foundation_constructed

        # Tampered bytes must fail closed
        tampered = copy(encoded)
        tampered[end] = xor(tampered[end], 0xFF)
        @test_throws Exception SS._replay_tag10_constructed_carrier_entry(
            t, tampered, prov.capabilities, prov.issuers)
    end

    @testset "Negative Verification: Missing/Wrong Equivalence & Compatibility Evidence" begin
        t, A_decl, E_decl, rel_schema = _make_set_theory_with_relation("A_neg", "E_neg")
        t, refl_ax, sym_ax, trans_ax, compat_ax = _admit_equiv_axioms(t, A_decl, rel_schema, "eqNeg")

        # Swapped/wrong reflexivity
        @test_throws ArgumentError SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(sym_ax), declaration_ref(sym_ax),
            declaration_ref(trans_ax), declaration_ref(compat_ax))
        # Swapped/wrong symmetry
        @test_throws ArgumentError SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(refl_ax),
            declaration_ref(trans_ax), declaration_ref(compat_ax))
        # Swapped/wrong transitivity
        @test_throws ArgumentError SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(sym_ax),
            declaration_ref(refl_ax), declaration_ref(compat_ax))
        # Swapped/wrong eq_compat
        @test_throws ArgumentError SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(sym_ax),
            declaration_ref(trans_ax), declaration_ref(refl_ax))

        # Unrelated TheorySnapshot
        t_other = TheorySnapshot(SemanticSetCore())
        spec = SS._build_quotient_carrier_spec(
            t, A_decl, rel_schema,
            declaration_ref(refl_ax), declaration_ref(sym_ax),
            declaration_ref(trans_ax), declaration_ref(compat_ax))
        @test_throws ArgumentError SS._admit_quotient_carrier(
            t_other, spec, prov.capabilities, prov.issuers,
            "settheory.quotient_carrier.v1", "Q_bad")
    end
end
