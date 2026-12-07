using Test
using SetSemantics

const SS = SetSemantics

function _admit_set(t::TheorySnapshot, key::String, name::String, kind::FormalKind=ObjectKind)
    cand = set_candidate(t, key, name, kind)
    obs = Tuple(assume_obligation(t, cand, first(o)) for o in required_obligations(t, cand))
    return admit_mathematical(t, cand, obs)
end

function _admit_map(t::TheorySnapshot, key::String, name::String,
        src::AbstractCarrierDeclaration, dom::AbstractCarrierDeclaration, tgt::AbstractCarrierDeclaration)
    cand = map_candidate(t, key, name, src, dom, tgt)
    obs = Tuple(assume_obligation(t, cand, first(o)) for o in required_obligations(t, cand))
    return admit_mathematical(t, cand, obs)
end

function _admit_rel(t::TheorySnapshot, key::String, name::String,
        left::AbstractCarrierDeclaration, right::AbstractCarrierDeclaration)
    cand = relation_candidate(t, key, name, left, right)
    obs = Tuple(assume_obligation(t, cand, first(o)) for o in required_obligations(t, cand))
    return admit_mathematical(t, cand, obs)
end

@testset "JMC-ST1: Constructed Cartesian Products, Public Carrier Interface & Tag 10 Candidate" begin
    provider = SS._st1_set_theory_provider()
    t0 = TheorySnapshot()
    t0, A = _admit_set(t0, "st1.A", "A", ObjectKind)
    t0, B = _admit_set(t0, "st1.B", "B", ObjectKind)
    t0, C = _admit_set(t0, "st1.C", "C", ObjectKind)

    # -----------------------------------------------------------------------
    # Case A & Public Carrier Interface (ST0-Q3, ST1-A, ST1-B)
    # -----------------------------------------------------------------------
    @testset "Case A: Ordinary Product Carrier, Projections & Public Interface" begin
        @test is_carrier_declaration(A)
        @test A isa AbstractCarrierDeclaration
        @test carrier_provenance_kind(A) === :assumed_set
        @test carrier_existence_basis(t0, A).kind === :assumed_set
        @test verify_carrier_in_theory(t0, A) == A

        spec = SS._build_cartesian_product_spec(t0, A, B)
        res = SS._admit_cartesian_product(
            t0, spec, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.AxB";
            display_name="A × B")

        t1 = res.theory
        P = res.carrier
        @test is_carrier_declaration(P)
        @test P isa AbstractCarrierDeclaration
        @test carrier_provenance_kind(P) === :foundation_constructed
        @test carrier_element_kind(P) === ObjectKind
        @test carrier_equality_interpretation(P) == "eq.foundation.extensional.v1"
        @test verify_carrier_in_theory(t1, P) == P

        basis = carrier_existence_basis(t1, P)
        @test basis.kind === :foundation_derived
        @test basis.capability_id == "settheory.cartesian_product.v1"
        @test basis.construction_kind === :CartesianProduct
        @test basis.contract_mode === :EXACT_PRODUCT
        @test basis.axiom_rules == (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality)

        # Canonical projections are total respectful maps P -> A and P -> B
        @test res.proj1 isa MapDeclaration
        @test res.proj2 isa MapDeclaration
        @test res.proj1.source_ref == declaration_ref(P)
        @test res.proj1.domain_ref == declaration_ref(P)
        @test res.proj1.target_ref == declaration_ref(A)
        @test res.proj2.source_ref == declaration_ref(P)
        @test res.proj2.domain_ref == declaration_ref(P)
        @test res.proj2.target_ref == declaration_ref(B)

        # Defining extension provenance is explicitly NOT KernelChecked
        @test res.defining_extension_provenance.authority_class === :FOUNDATION_CERTIFIED_DEFINING_EXTENSION
        @test res.pair_exists_axiom isa Axiom
        @test res.pair_unique_axiom isa Axiom
    end

    # -----------------------------------------------------------------------
    # Case C: Empty Carrier Contract (KernelChecked)
    # -----------------------------------------------------------------------
    @testset "Case C: Empty Carrier Contract — Nonempty(A×B) ⇔ Nonempty(A) ∧ Nonempty(B)" begin
        spec = SS._build_cartesian_product_spec(t0, A, B)
        res = SS._admit_cartesian_product(
            t0, spec, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.AxB_empty";
            display_name="A × B")
        t2, ne_thm = SS._prove_product_nonempty_iff(res.theory, res;
            key="st1.ne_iff", name="Nonempty Iff")
        @test ne_thm isa Theorem
        @test verification_class(ne_thm) === KernelChecked
    end

    # -----------------------------------------------------------------------
    # Case E: Universal Property — Relational Pairing ⟨f, g⟩ (KernelChecked)
    # -----------------------------------------------------------------------
    @testset "Case E: Universal Property — Relational Pairing ⟨f, g⟩" begin
        t_u, X = _admit_set(t0, "st1.X", "X", ObjectKind)
        t_u, f = _admit_map(t_u, "st1.f", "f", X, X, A)
        t_u, g = _admit_map(t_u, "st1.g", "g", X, X, B)
        spec = SS._build_cartesian_product_spec(t_u, A, B)
        res = SS._admit_cartesian_product(
            t_u, spec, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.AxB_univ";
            display_name="A × B")
        pair_res = SS._prove_product_relational_pairing(
            res.theory, res, X, f, g; key_prefix="st1.univ_fg")
        @test pair_res.totality_theorem isa Theorem
        @test pair_res.functionality_theorem isa Theorem
        @test verification_class(pair_res.totality_theorem) === KernelChecked
        @test verification_class(pair_res.functionality_theorem) === KernelChecked
    end

    # -----------------------------------------------------------------------
    # Case D: Recursive Products & Composition with ST0 Bounded Separation
    # -----------------------------------------------------------------------
    @testset "Case D: Recursive Products (A×B)×C, A×(B×C) & Separation Composition" begin
        # 1. (A × B) × C and A × (B × C)
        spec_ab = SS._build_cartesian_product_spec(t0, A, B)
        res_ab = SS._admit_cartesian_product(
            t0, spec_ab, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.AxB_rec";
            display_name="A × B")
        spec_abc_l = SS._build_cartesian_product_spec(res_ab.theory, res_ab.carrier, C)
        res_abc_l = SS._admit_cartesian_product(
            res_ab.theory, spec_abc_l, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.AxB_x_C";
            display_name="(A × B) × C")

        spec_bc = SS._build_cartesian_product_spec(res_abc_l.theory, B, C)
        res_bc = SS._admit_cartesian_product(
            res_abc_l.theory, spec_bc, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.BxC_rec";
            display_name="B × C")
        spec_abc_r = SS._build_cartesian_product_spec(res_bc.theory, A, res_bc.carrier)
        res_abc_r = SS._admit_cartesian_product(
            res_bc.theory, spec_abc_r, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.A_x_BxC";
            display_name="A × (B × C)")

        @test res_abc_l.carrier isa AbstractCarrierDeclaration
        @test res_abc_r.carrier isa AbstractCarrierDeclaration
        # Distinct constructed carriers (not conflated as strictly equal sets)
        @test semantic_id(res_abc_l.carrier) != semantic_id(res_abc_r.carrier)

        # 2. ST0 Separation -> ST1 Product: D = {a ∈ A : a =_A a}, E = D × B
        A_sym = formal_symbol(A)
        compat_f = SS._bounded_separation_compatibility_formula(
            A_sym, ObjectKind,
            forall_in(A_sym; name=:x, kind=ObjectKind) do x, ctx
                element_equality_formula(A_sym, x, x; formation_context=ctx)
            end.body)
        t_comp, compat_ax = declare_axiom(t0, "st1.refl_compat", "ReflCompat", compat_f)
        sep_spec = SS._build_bounded_separation_spec(
            t_comp, A, (x, ctx) -> element_equality_formula(A_sym, x, x; formation_context=ctx),
            compat_ax)
        sep_res = SS._admit_bounded_separation(
            t_comp, sep_spec, provider.capabilities, provider.issuers,
            "settheory.bounded_separation.v1", "st1.D_sep";
            display_name="D")
        prod_db_spec = SS._build_cartesian_product_spec(sep_res.theory, sep_res.carrier, B)
        prod_db_res = SS._admit_cartesian_product(
            sep_res.theory, prod_db_spec, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.DxB";
            display_name="D × B")
        @test declaration_ref(sep_res.carrier) in carrier_dependencies(prod_db_res.carrier)

        # 3. ST1 Product -> ST0 Separation (Relation Graph Γ_R = {p ∈ A×B : R(π₁(p), π₂(p))})
        t_rel, R = _admit_rel(res_ab.theory, "st1.R", "R", A, B)
        R_sym = formal_symbol(R)
        P_sym = formal_symbol(res_ab.carrier)
        pi1_sym = formal_symbol(res_ab.proj1)
        pi2_sym = formal_symbol(res_ab.proj2)
        graph_pred = (p, ctx) -> relation_formula(R_sym,
            apply_term(pi1_sym, p; context=ctx),
            apply_term(pi2_sym, p; context=ctx); formation_context=ctx)
        graph_wrapped = forall_in(P_sym; name=:p, kind=ObjectKind) do p, ctx
            graph_pred(p, ctx)
        end
        graph_compat_f = SS._bounded_separation_compatibility_formula(
            P_sym, ObjectKind, graph_wrapped.body)
        t_rel, graph_compat_ax = declare_axiom(t_rel, "st1.graph_compat", "GraphCompat", graph_compat_f)
        graph_spec = SS._build_bounded_separation_spec(
            t_rel, res_ab.carrier, graph_pred, graph_compat_ax)
        graph_res = SS._admit_bounded_separation(
            t_rel, graph_spec, provider.capabilities, provider.issuers,
            "settheory.bounded_separation.v1", "st1.Gamma_R";
            display_name="Γ_R")
        @test graph_res.carrier isa AbstractCarrierDeclaration
        @test declaration_ref(res_ab.carrier) in carrier_dependencies(graph_res.carrier)
    end

    # -----------------------------------------------------------------------
    # Case G: Tag 10 ConstructedCarrierEntry Persistence & Replay Candidate
    # -----------------------------------------------------------------------
    @testset "Case G: Tag 10 ConstructedCarrierEntry Replay & Legacy Rejection" begin
        spec = SS._build_cartesian_product_spec(t0, A, B)
        res = SS._admit_cartesian_product(
            t0, spec, provider.capabilities, provider.issuers,
            "settheory.cartesian_product.v1", "st1.AxB_tag10";
            display_name="A × B")

        # Formal TheoryBundle v1 still rejects constructed carriers (fail-closed)
        @test_throws ArgumentError encode_bundle(TheoryBundle(res.theory))

        # Tag 10 candidate encodes & replays Cartesian Product from scratch
        tag10_bytes = SS._encode_tag10_constructed_carrier_entry(res)
        @test tag10_bytes[1] == 0x0A
        replayed = SS._replay_tag10_constructed_carrier_entry(
            t0, tag10_bytes, provider.capabilities, provider.issuers)
        @test replayed.carrier == res.carrier
        @test replayed.proj1 == res.proj1
        @test replayed.proj2 == res.proj2
        @test replayed.theory.digest == res.theory.digest

        # Legacy replay_bundle rejects Tag 10 bytes
        @test_throws PortableArtifactParseError replay_bundle(tag10_bytes)

        # Tampered Tag 10 digest is rejected
        bad_bytes = copy(tag10_bytes)
        bad_bytes[end] = bad_bytes[end] == UInt8('a') ? UInt8('b') : UInt8('a')
        @test_throws ReplayVerificationError SS._replay_tag10_constructed_carrier_entry(
            t0, bad_bytes, provider.capabilities, provider.issuers)

        # Missing capability (ST0 provider lacks cartesian_product.v1) is rejected
        st0_only = SS._st0_set_theory_provider()
        @test_throws ArgumentError SS._replay_tag10_constructed_carrier_entry(
            t0, tag10_bytes, st0_only.capabilities, st0_only.issuers)

        # Tag 10 also encodes & replays ST0 Bounded Separation
        A_sym = formal_symbol(A)
        compat_f = SS._bounded_separation_compatibility_formula(
            A_sym, ObjectKind,
            forall_in(A_sym; name=:x, kind=ObjectKind) do x, ctx
                element_equality_formula(A_sym, x, x; formation_context=ctx)
            end.body)
        t_sep, compat_ax = declare_axiom(t0, "st1.tag10_compat", "Compat", compat_f)
        sep_spec = SS._build_bounded_separation_spec(
            t_sep, A, (x, ctx) -> element_equality_formula(A_sym, x, x; formation_context=ctx),
            compat_ax)
        sep_res = SS._admit_bounded_separation(
            t_sep, sep_spec, provider.capabilities, provider.issuers,
            "settheory.bounded_separation.v1", "st1.D_tag10";
            display_name="D")
        sep_tag10 = SS._encode_tag10_constructed_carrier_entry(sep_res)
        sep_replayed = SS._replay_tag10_constructed_carrier_entry(
            t_sep, sep_tag10, provider.capabilities, provider.issuers)
        @test sep_replayed.carrier == sep_res.carrier
        @test sep_replayed.theory.digest == sep_res.theory.digest
    end

    # -----------------------------------------------------------------------
    # Negative Verification
    # -----------------------------------------------------------------------
    @testset "Negative Verification" begin
        t_other = TheorySnapshot()
        t_other, Z = _admit_set(t_other, "st1.Z", "Z", ObjectKind)
        @test_throws Exception SS._build_cartesian_product_spec(t0, A, Z)
        @test_throws Exception verify_carrier_in_theory(t0, Z)

        # ST0 provider without cartesian_product.v1 must reject admission
        st0_only = SS._st0_set_theory_provider()
        spec = SS._build_cartesian_product_spec(t0, A, B)
        @test_throws ArgumentError SS._admit_cartesian_product(
            t0, spec, st0_only.capabilities, st0_only.issuers,
            "settheory.cartesian_product.v1", "st1.fail_cap")
    end
end
