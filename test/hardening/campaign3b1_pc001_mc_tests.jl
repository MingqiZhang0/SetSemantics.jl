using Test
using SetSemantics

const SS = SetSemantics

function _mc_admit_set(th::TheorySnapshot, k::AbstractString, n::AbstractString;
        kind::FormalKind=ObjectKind)
    c = set_candidate(th, k, n, kind)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

function _mc_admit_relation(th::TheorySnapshot, k::AbstractString, n::AbstractString,
        left::AbstractDeclaration, right::AbstractDeclaration)
    c = relation_candidate(th, k, n, left, right)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

"""Build a PC-001 base theory WITHOUT any pre-declared `Sets` carrier."""
function _build_pc001_no_sets_base(prefix::AbstractString="mc_pc001")
    t0 = TheorySnapshot()
    t0, decl_L = _mc_admit_set(t0, "$(prefix)_L", "L")
    t0, decl_I = _mc_admit_set(t0, "$(prefix)_I", "I")
    t0, decl_RJ = _mc_admit_relation(t0, "$(prefix)_RJ", "R_J", decl_L, decl_I)
    L_sym, I_sym = formal_symbol(decl_L), formal_symbol(decl_I)
    RJ_sym = formal_symbol(t0, decl_RJ)
    idx_bwd = forall_in(I_sym; name=:i, kind=ObjectKind) do i, ctx_i
        exists_in(L_sym; name=:l, kind=ObjectKind, context=ctx_i) do l, ctx_il
            relation_formula(RJ_sym, l, i; formation_context=ctx_il)
        end
    end
    t0, ax_idx_bwd = declare_axiom(t0, "$(prefix)_idx_bwd", "IndexUnionCovering", idx_bwd)
    source_X = SS._SourceSetFamilySpec(
        t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind, "$(prefix)_X";
        display_name="X")
    return (theory=t0, L=decl_L, I=decl_I, RJ=decl_RJ, source_X=source_X, idx_bwd=ax_idx_bwd)
end

@testset "Campaign 3B1-PC001 Mathematical Completion" begin
    prov = SS._mc_set_theory_provider()

    # -----------------------------------------------------------------------
    # MC1: Binder Permutation (_swap_bv0_bv1) & Parameterized Qualification
    # -----------------------------------------------------------------------
    @testset "MC1: _swap_bv0_bv1 on SubsetFormula, ElementEqualityFormula, PairTerm & nested binders" begin
        t0 = TheorySnapshot()
        t0, decl_L = _mc_admit_set(t0, "mc1_L", "L")
        t0, decl_A = _mc_admit_set(t0, "mc1_A", "A")
        t0, decl_S = _mc_admit_set(t0, "mc1_S", "S"; kind=SetKind)
        L_sym, A_sym, S_sym = formal_symbol(decl_L), formal_symbol(decl_A), formal_symbol(decl_S)

        # 1. SubsetFormula with SetKind BV0 and ObjectKind BV1
        bv0_s = BoundVariableTerm(0, SetKind)
        sub_f = SubsetFormula(bv0_s, A_sym)
        swapped_sub = SS._swap_bv0_bv1(sub_f, SetKind, ObjectKind)
        @test swapped_sub isa SubsetFormula
        @test swapped_sub.subset == BoundVariableTerm(1, SetKind)
        @test swapped_sub.ambient == A_sym

        # 2. ElementEqualityFormula preserving full context + qualifications
        bv0_o = BoundVariableTerm(0, ObjectKind)
        bv1_o = BoundVariableTerm(1, ObjectKind)
        eq_f = SS._make_element_equality(A_sym, bv0_o, bv1_o,
            MembershipFormula(bv0_o, A_sym), MembershipFormula(bv1_o, A_sym))
        swapped_eq = SS._swap_bv0_bv1(eq_f, ObjectKind, ObjectKind)
        @test swapped_eq isa ElementEqualityFormula
        @test swapped_eq.left == bv1_o
        @test swapped_eq.right == bv0_o
        @test swapped_eq.left_qualification == MembershipFormula(bv1_o, A_sym)
        @test swapped_eq.right_qualification == MembershipFormula(bv0_o, A_sym)
        # Double swap is identity
        @test SS._ir_equal(SS._swap_bv0_bv1(swapped_eq, ObjectKind, ObjectKind), eq_f)

        # 3. PairTerm preserving product + both qualifications
        prod_LA = ProductSetTerm(L_sym, A_sym)
        pair_t = SS._make_pair(prod_LA, bv1_o, bv0_o,
            MembershipFormula(bv1_o, L_sym), MembershipFormula(bv0_o, A_sym))
        swapped_pair = SS._swap_bv0_bv1(pair_t, ObjectKind, ObjectKind)
        @test swapped_pair isa PairTerm
        @test swapped_pair.first == bv0_o
        @test swapped_pair.second == bv1_o
        @test swapped_pair.first_qualification == MembershipFormula(bv0_o, L_sym)
        @test swapped_pair.second_qualification == MembershipFormula(bv1_o, A_sym)

        # 4. Nested binder + capture avoidance
        nested = SS._make_exists_in(L_sym, ObjectKind,
            AndFormula(
                MembershipFormula(BoundVariableTerm(0, ObjectKind), L_sym),
                SS._make_element_equality(A_sym, BoundVariableTerm(1, ObjectKind), BoundVariableTerm(2, ObjectKind),
                    MembershipFormula(BoundVariableTerm(1, ObjectKind), A_sym),
                    MembershipFormula(BoundVariableTerm(2, ObjectKind), A_sym))))
        swapped_nested = SS._swap_bv0_bv1(nested, ObjectKind, ObjectKind)
        @test SS._ir_equal(SS._swap_bv0_bv1(swapped_nested, ObjectKind, ObjectKind), nested)
    end

    # -----------------------------------------------------------------------
    # MC2: Exact Range Elaboration (No Pre-Declared Sets)
    # -----------------------------------------------------------------------
    @testset "MC2: Exact Range Elaboration via Functional Replacement" begin
        base = _build_pc001_no_sets_base("mc2_range")
        res_rx = SS._admit_exact_range_elaboration(
            base.theory, base.source_X, prov.capabilities, prov.issuers,
            "settheory.functional_replacement.v1", "mc2_RX", "mc2_X_tilde")

        @test res_rx.range_carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER
        @test res_rx.certificate.existence_basis isa SS._FoundationDerivedExistenceBasis
        @test element_kind(res_rx.range_carrier) === SetKind
        @test !res_rx.elaboration_provenance.presupposes_target_carrier
        @test res_rx.elaboration_provenance.conservative_extension_basis === :REVIEWED_ROUTE_B_EXACT_RANGE_ELABORATION
        @test res_rx.elaborated_map isa MapDeclaration
        @test res_rx.surjectivity_axiom isa Axiom
        @test statement(res_rx.surjectivity_axiom) isa ForAllInFormula

        # Reject inactive functional_replacement capability from legacy provider
        legacy_prov = SS._pc001_set_theory_provider()
        @test_throws ArgumentError SS._admit_exact_range_elaboration(
            base.theory, base.source_X, legacy_prov.capabilities, legacy_prov.issuers,
            "settheory.functional_replacement.v1", "mc2_RX_fail", "mc2_X_fail")

        # Reject non-foundation-extensional equality interpretation
        @test_throws ArgumentError SS._SourceSetFamilySpec(
            base.theory.digest, base.theory.profile.digest,
            declaration_ref(base.I), ObjectKind, "bad_eq";
            equality_interpretation=SS._EQ_CONTEXTUAL_BRIDGED)

        # Replay artifact round-trip
        art = SS._export_exact_range_replay_artifact(res_rx)
        replayed = SS._replay_exact_range_elaboration(
            base.theory, art, prov.capabilities, prov.issuers)
        @test semantic_digest(replayed.range_carrier) == semantic_digest(res_rx.range_carrier)
        @test semantic_digest(replayed.elaborated_map) == semantic_digest(res_rx.elaborated_map)
        @test replayed.certificate.digest == res_rx.certificate.digest
        @test semantic_digest(replayed.surjectivity_axiom) == semantic_digest(res_rx.surjectivity_axiom)
    end

    # -----------------------------------------------------------------------
    # MC4 + MC6: End-to-End PC-001 Without Pre-Declared `Sets` + Foundation Equality
    # -----------------------------------------------------------------------
    @testset "MC4+MC6: PC-001 end-to-end without pre-declared Sets and with FoundationSetEqualityFormula" begin
        base = _build_pc001_no_sets_base("mc6_main")
        res = SS._prove_pc001_union_assoc_range_elaborated(
            base.theory, base.L, base.I, base.RJ, base.source_X, base.idx_bwd,
            prov.capabilities, prov.issuers; prefix="mc6_main")

        # Verify ZERO pre-declared Sets in base theory (only L, I, R_J, idx_bwd)
        @test length(theory_entries(base.theory)) == 4
        @test res.range_elaboration.range_carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER
        @test res.left_union.carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER
        @test res.right_union.carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER

        # Both inclusions are KernelChecked in the unmodified proof kernel
        @test verification_class(res.ab_theorem) === KernelChecked
        @test verification_class(res.ba_theorem) === KernelChecked

        # FoundationSetEqualityFormula target is formed, SessionLocal, and honestly certified
        feq = res.foundation_equality
        @test feq.target isa SS._FoundationSetEqualityFormula
        @test portability(feq.target) === SessionLocal
        @test !is_portable(feq.target)
        @test feq.authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY
        @test feq.membership_interpretation.basis === :SAME_FOUNDATION_GLOBAL_MEMBERSHIP_INTERPRETATION
        @test !(feq.certificate isa CheckedProofArtifact)

        # Formed != Proved: forming _FoundationSetEqualityFormula(A, L) succeeds,
        # but certifying A =_F L is rejected!
        A_sym = formal_symbol(res.left_union.carrier)
        L_sym = formal_symbol(base.L)
        unproved_eq = SS._FoundationSetEqualityFormula(
            A_sym, L_sym, res.theory.profile.digest, SS._EQ_FOUNDATION_EXTENSIONAL, ObjectKind)
        @test unproved_eq isa SS._FoundationSetEqualityFormula
        @test_throws ArgumentError SS._certify_foundation_set_equality(
            res.theory, res.left_union.carrier, base.L,
            res.ab_theorem, res.ba_theorem,
            prov.capabilities, "settheory.parameterized_separation_union.v1")
    end

    # -----------------------------------------------------------------------
    # MC7: Parametric Generality — Structurally Different Parameterized Separation
    # -----------------------------------------------------------------------
    @testset "MC7: Structurally distinct parameterized separation (contextual equality predicate)" begin
        t0 = TheorySnapshot()
        t0, decl_A = _mc_admit_set(t0, "mc7_A", "A")
        A_sym = formal_symbol(decl_A)
        # Diagonal / singleton-like family l in A |-> { x in A : x =_A l }
        fam_diag = SS._build_parameterized_separation_family(t0, decl_A, decl_A,
            (l, x, ctx) -> element_equality_formula(A_sym, x, l; formation_context=ctx);
            equality_interpretation=SS._EQ_FOUNDATION_EXTENSIONAL,
            respectfulness_basis=:structural_predicate_and_extensionality)
        res_diag = SS._admit_parameterized_separation_union(
            t0, fam_diag, prov.capabilities, prov.issuers,
            "settheory.parameterized_separation_union.v1", "mc7_diag_U")
        @test res_diag.carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER
        @test verification_class(res_diag.coverage_theorem) === KernelChecked
        @test res_diag.backward_axiom isa Axiom
    end
end
