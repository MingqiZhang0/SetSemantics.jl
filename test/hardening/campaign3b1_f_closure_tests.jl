# Campaign 3B1-F Closure Tests (F-C01..05, Guarded Separation, Production IR Oracle)

using Test
using SetSemantics

const SS = SetSemantics

function _fc_admit_set(th::TheorySnapshot, k::AbstractString, n::AbstractString;
        kind::FormalKind=ObjectKind)
    c = set_candidate(th, k, n, kind)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

@testset "Campaign 3B1-F Closure (F-C01..05)" begin
    # -----------------------------------------------------------------------
    # F-C01: Construction guard identity & Replay guard binding
    # -----------------------------------------------------------------------
    @testset "F-C01: Guard identity & replay guard binding" begin
        t0 = TheorySnapshot()
        t0, decl_I = _fc_admit_set(t0, "fc01_I", "I")
        t0, decl_C = _fc_admit_set(t0, "fc01_C", "C")
        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        # Distinct guards with identical (empty) declaration dependencies
        Q1 = BottomFormula()
        Q2 = ImpliesFormula(BottomFormula(), BottomFormula())

        res1 = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.guarded.v1", "fc01_U"; guard=Q1)
        res2 = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.guarded.v1", "fc01_U"; guard=Q2)
        res_un = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "fc01_U")

        @test SS._structural_origin_id(res1.certificate.origin_descriptor) !=
            SS._structural_origin_id(res2.certificate.origin_descriptor)
        @test SS._carrier_identity(res1.certificate.origin_descriptor) !=
            SS._carrier_identity(res2.certificate.origin_descriptor)
        @test SS._parameter_payload(res1.certificate.origin_descriptor.parameter) !=
            SS._parameter_payload(res2.certificate.origin_descriptor.parameter)
        @test res1.certificate.digest != res2.certificate.digest
        @test res1.certificate.existence_basis.digest != res2.certificate.existence_basis.digest
        @test res1.forward_axiom.statement != res2.forward_axiom.statement
        @test res1.backward_axiom.statement != res2.backward_axiom.statement

        # Replay: Q1 -> Q1 succeeds (both omitted and explicit), Q1 -> Q2 rejected,
        # guarded -> unguarded rejected, unguarded -> guarded rejected
        art1 = SS._export_foundation_replay_artifact(res1, rif)
        rep1_auto = SS._replay_foundation_family_support(
            t0, art1, provider.capabilities, provider.issuers)
        @test semantic_digest(rep1_auto.carrier) == semantic_digest(res1.carrier)
        @test rep1_auto.forward_axiom.statement == res1.forward_axiom.statement

        rep1_explicit = SS._replay_foundation_family_support(
            t0, art1, provider.capabilities, provider.issuers; guard=Q1)
        @test semantic_digest(rep1_explicit.carrier) == semantic_digest(res1.carrier)

        @test_throws ArgumentError SS._replay_foundation_family_support(
            t0, art1, provider.capabilities, provider.issuers; guard=Q2)
        @test_throws ArgumentError SS._replay_foundation_family_support(
            t0, art1, provider.capabilities, provider.issuers; guard=nothing)

        art_un = SS._export_foundation_replay_artifact(res_un, rif)
        @test_throws ArgumentError SS._replay_foundation_family_support(
            t0, art_un, provider.capabilities, provider.issuers; guard=Q1)

        # Alpha-equivalent guard (canonical de Bruijn IR) succeeds
        Q_alpha1 = SS._make_forall_in(formal_symbol(decl_C), ObjectKind,
            MembershipFormula(BoundVariableTerm(0, ObjectKind), formal_symbol(decl_C)))
        Q_alpha2 = SS._make_forall_in(formal_symbol(decl_C), ObjectKind,
            MembershipFormula(BoundVariableTerm(0, ObjectKind), formal_symbol(decl_C)))
        res_a = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.guarded.v1", "fc01_Ua"; guard=Q_alpha1)
        art_a = SS._export_foundation_replay_artifact(res_a, rif)
        rep_a = SS._replay_foundation_family_support(
            t0, art_a, provider.capabilities, provider.issuers; guard=Q_alpha2)
        @test semantic_digest(rep_a.carrier) == semantic_digest(res_a.carrier)
    end

    # -----------------------------------------------------------------------
    # F-C02: Capability correspondence, trust binding & guarded Separation
    # -----------------------------------------------------------------------
    @testset "F-C02: Capability correspondence & guarded Separation" begin
        t0 = TheorySnapshot()
        t0, decl_I = _fc_admit_set(t0, "fc02_I", "I")
        t0, decl_C = _fc_admit_set(t0, "fc02_C", "C")
        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        # Standalone FunctionalReplacement and ExactUnion capabilities cannot be used in FFS
        @test_throws ArgumentError SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_replacement.v1", "fc02_U1")
        @test_throws ArgumentError SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.exact_union.v1", "fc02_U2")

        # Even if a custom registry activates a FunctionalReplacement capability, FFS rejects it
        trust_d = SS._hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
            t0.profile.digest.hex, "Custom")
        spec_r = SS._OriginIssuerSpec(t0.profile.digest, "custom.issuer", "repl", 1)
        cap_r = SS._FoundationCapabilitySpec(
            t0.profile.digest, "Custom", "custom.repl.v1", 1,
            :FunctionalReplacement, :EXACT_IMAGE, (:FunctionalReplacement, :Extensionality),
            SS._EQ_FOUNDATION_EXTENSIONAL, spec_r, trust_d; active=true)
        cap_reg_r = SS._FoundationCapabilityRegistry((cap_r,))
        iss_reg_r = SS._ClosedIssuerRegistry((
            SS._RegisteredIssuerEntry(spec_r, "custom.repl.v1", "2.0.0",
                trust_d, SS._foundation_construction_payload_verifier),))
        @test_throws ArgumentError SS._admit_foundation_family_support(
            t0, rif, cap_reg_r, iss_reg_r, "custom.repl.v1", "fc02_U3")

        # Invalid capability contract correspondence rejected at spec construction
        @test_throws ArgumentError SS._FoundationCapabilitySpec(
            t0.profile.digest, "Bad", "bad.corr.v1", 1,
            :FunctionalFamilySupport, :EXACT_IMAGE,
            (:FunctionalReplacement, :ExactUnion, :Extensionality),
            SS._EQ_FOUNDATION_EXTENSIONAL, spec_r, trust_d)

        # Guarded construction rejected without :BoundedSeparation
        @test_throws ArgumentError SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "fc02_Ug";
            guard=BottomFormula())

        # Guarded construction succeeds with guarded capability carrying :BoundedSeparation
        res_g = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.guarded.v1", "fc02_Ug";
            guard=BottomFormula())
        @test :BoundedSeparation in res_g.certificate.existence_basis.axiom_rules
    end

    # -----------------------------------------------------------------------
    # F-C03: Actual mathematical qualification
    # -----------------------------------------------------------------------
    @testset "F-C03: Actual mathematical qualification" begin
        t0 = TheorySnapshot()
        t0, dI = _fc_admit_set(t0, "fc03_I", "I")
        t0, dA = _fc_admit_set(t0, "fc03_A", "A")
        t0, dSets = _fc_admit_set(t0, "fc03_Sets", "Sets"; kind=SetKind)
        c_f = map_candidate(t0, "fc03_f", "f", dA, dA, dSets)
        obs_f = Tuple(assume_obligation(t0, c_f, l) for (l, _) in required_obligations(t0, c_f))
        t0, df = admit_mathematical(t0, c_f, obs_f)
        c_g = map_candidate(t0, "fc03_g", "g", dI, dI, dA)
        obs_g = Tuple(assume_obligation(t0, c_g, l) for (l, _) in required_obligations(t0, c_g))
        t0, dg = admit_mathematical(t0, c_g, obs_g)

        # Unrelated theorem cannot qualify a general family f(g(BV0))
        t0, ax_unrel = declare_axiom(t0, "fc03_unrel_ax", "Unrel",
            ImpliesFormula(BottomFormula(), BottomFormula()))
        t0, thm_unrel = prove_theorem(t0, "fc03_unrel_thm", "Unrel",
            ImpliesFormula(BottomFormula(), BottomFormula()),
            (TopLevelAxiomPremise(declaration_ref(ax_unrel)),),
            ProofCertificate((HypothesisNode(1),), 1))

        bv0 = BoundVariableTerm(0, ObjectKind)
        g_bv0 = SS._make_map_application(formal_symbol(t0, dg), bv0,
            membership_formula(bv0, formal_symbol(dI)))
        body_gen = SS._make_map_application(formal_symbol(t0, df), g_bv0,
            membership_formula(g_bv0, formal_symbol(dA)))
        rif_gen = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(dI), ObjectKind,
            body_gen, (), (), SS._EQ_FOUNDATION_EXTENSIONAL)
        @test_throws ArgumentError SS._qualify_rif_for_foundation(
            t0, rif_gen, SS._EQ_FOUNDATION_EXTENSIONAL; respectfulness_premise=thm_unrel)

        # Unverified membership requirement rejected
        rif_bad_req = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(dI), ObjectKind,
            formal_symbol(dA), (membership_formula(bv0, formal_symbol(dA)),),
            (), SS._EQ_FOUNDATION_EXTENSIONAL)
        @test_throws ArgumentError SS._qualify_rif_for_foundation(
            t0, rif_bad_req, SS._EQ_FOUNDATION_EXTENSIONAL)

        # Free ParameterTerm in guard rejected
        param_guard = membership_formula(ParameterTerm("p", ObjectKind), formal_symbol(dA))
        rif_const = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(dI), ObjectKind,
            formal_symbol(dA), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)
        @test_throws ArgumentError SS._qualify_rif_for_foundation(
            t0, rif_const, SS._EQ_FOUNDATION_EXTENSIONAL; guard=param_guard)
    end

    # -----------------------------------------------------------------------
    # F-C04: Foundation-derived authority revalidation
    # -----------------------------------------------------------------------
    @testset "F-C04: Foundation-derived authority revalidation" begin
        t0 = TheorySnapshot()
        t0, decl_I = _fc_admit_set(t0, "fc04_I", "I")
        t0, decl_C = _fc_admit_set(t0, "fc04_C", "C")
        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        res = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "fc04_U")
        enc_desc = SS._encode_carrier_origin_descriptor(res.certificate.origin_descriptor)
        cand = SS._constructed_carrier_candidate(t0, res.certificate.origin_descriptor, "fc04_U")
        obs = Tuple(assume_obligation(t0, cand, l) for (l, _) in required_obligations(t0, cand))

        # Generic _replay_constructed_carrier WITHOUT cap_registry MUST reject F-derived basis
        @test_throws ArgumentError SS._replay_constructed_carrier(
            t0, enc_desc, res.certificate.existence_basis, obs, provider.issuers;
            display_name="fc04_U")

        # With matching cap_registry, it succeeds
        _, decl_rep = SS._replay_constructed_carrier(
            t0, enc_desc, res.certificate.existence_basis, obs, provider.issuers;
            display_name="fc04_U", cap_registry=provider.capabilities)
        @test semantic_digest(decl_rep) == semantic_digest(res.carrier)

        # With revoked capability in cap_registry, it rejects
        revoked_cap = SS._FoundationCapabilitySpec(
            t0.profile.digest,
            res.certificate.capability.foundation_name,
            res.certificate.capability.capability_id,
            res.certificate.capability.schema_version,
            res.certificate.capability.construction_kind,
            res.certificate.capability.contract_mode,
            res.certificate.capability.axiom_rules,
            res.certificate.capability.equality_interpretation,
            res.certificate.capability.issuer_spec,
            res.certificate.capability.trust_profile_digest;
            active=false)
        revoked_reg = SS._FoundationCapabilityRegistry((revoked_cap,))
        @test_throws ArgumentError SS._replay_constructed_carrier(
            t0, enc_desc, res.certificate.existence_basis, obs, provider.issuers;
            display_name="fc04_U", cap_registry=revoked_reg)
    end

    # -----------------------------------------------------------------------
    # F-C05: Conservative defining extension provenance & Production IR Oracle
    # -----------------------------------------------------------------------
    @testset "F-C05 & Production IR Oracle" begin
        t0 = TheorySnapshot()
        t0, decl_I = _fc_admit_set(t0, "fc05_I", "I")
        t0, decl_C = _fc_admit_set(t0, "fc05_C", "C")
        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        res = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "fc05_U")
        prov = res.defining_extension_provenance
        @test prov.certificate_digest == res.certificate.digest
        @test prov.carrier_ref == declaration_ref(res.carrier)
        @test prov.forward_axiom_ref == declaration_ref(res.forward_axiom)
        @test prov.backward_axiom_ref == declaration_ref(res.backward_axiom)
        @test prov.contract_mode === :EXACT_UNION
        @test prov.conservative_extension_basis === :REVIEWED_ROUTE_B_DEFINITIONAL_EXTENSION

        # Independent production IR structure oracle for unguarded EXACT_UNION:
        # forward:  forall i in I, forall x in C, x in U
        # backward: forall x in U, exists i in I, x in C
        fwd = res.forward_axiom.statement
        bwd = res.backward_axiom.statement
        @test fwd isa ForAllInFormula
        @test fwd.domain == formal_symbol(decl_I)
        @test fwd.body isa ForAllInFormula
        @test fwd.body.domain == formal_symbol(decl_C)
        @test fwd.body.body == MembershipFormula(BoundVariableTerm(0, ObjectKind), formal_symbol(res.carrier))
        @test bwd isa ForAllInFormula
        @test bwd.domain == formal_symbol(res.carrier)
        @test bwd.body isa ExistsInFormula
        @test bwd.body.domain == formal_symbol(decl_I)
        @test bwd.body.body == MembershipFormula(BoundVariableTerm(1, ObjectKind), formal_symbol(decl_C))
    end
end
