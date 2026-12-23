using Test
using SetSemantics

const SS = SetSemantics

# Helper: admit a set with assumed setoid obligations
function _s_test_admit_set(theory::TheorySnapshot, key::String, name::String;
        element_kind::FormalKind=ObjectKind)
    cand = set_candidate(theory, key, name, element_kind)
    obs = Tuple(assume_obligation(theory, cand, label)
        for (label, _) in required_obligations(theory, cand))
    return admit_mathematical(theory, cand, obs)
end

# Helper: admit a total map with assumed obligations
function _s_test_admit_map(theory::TheorySnapshot, key::String, name::String,
        src::AbstractDeclaration, tgt::AbstractDeclaration)
    cand = map_candidate(theory, key, name, src, src, tgt)
    obs = Tuple(assume_obligation(theory, cand, label)
        for (label, _) in required_obligations(theory, cand))
    return admit_mathematical(theory, cand, obs)
end

# Helper: prove a formula directly from an admitted Axiom via HypothesisNode(1)
function _s_test_prove_from_axiom(theory::TheorySnapshot, key::String, name::String,
        ax::Axiom)
    cert = ProofCertificate((HypothesisNode(1),), 1)
    return prove_theorem(theory, key, name, statement(ax),
        (TopLevelAxiomPremise(declaration_ref(ax)),), cert)
end

@testset "Campaign 3B1-S: Certified Semantic Support & Verified Semantic Elaboration" begin
    # -----------------------------------------------------------------------
    # S1: Certified Single-Set Support & Authority Firewall
    # -----------------------------------------------------------------------
    @testset "S1: Single-set support, exact coverage, and firewall" begin
        t0 = TheorySnapshot()
        t1, decl_S = _s_test_admit_set(t0, "s_set", "S")
        t2, decl_U = _s_test_admit_set(t1, "u_carrier", "U")
        t3, decl_W = _s_test_admit_set(t2, "w_target", "W")
        t4, decl_SetSet = _s_test_admit_set(t3, "set_carrier", "SetU"; element_kind=SetKind)

        S = formal_symbol(decl_S)
        U = formal_symbol(decl_U)
        W = formal_symbol(decl_W)
        SetU = formal_symbol(decl_SetSet)

        # Exact coverage target: forall x in S, x in U
        cov_target = SS._exact_coverage_target(S, U, ObjectKind)
        expected_manual = SS._make_forall_in(S, ObjectKind,
            MembershipFormula(BoundVariableTerm(0, ObjectKind), U))
        @test SS._ir_equal(cov_target, expected_manual)

        # Admit coverage axiom + theorem
        t5, ax_cov = declare_axiom(t4, "ax_cov_s_u", "Cov(S,U)", cov_target)
        t6, thm_cov = _s_test_prove_from_axiom(t5, "thm_cov_s_u", "ThmCov(S,U)", ax_cov)

        # Positive: certify with admitted Theorem
        sup = SS._certify_semantic_support(t6, S, U, ObjectKind, thm_cov)
        @test !(sup isa FormalTerm)
        @test !(sup isa AbstractDeclaration)
        @test sup.provenance.evidence_kind === :theorem
        @test declaration_ref(ax_cov) in sup.provenance.axiom_dependencies
        @test !sup.provenance.carrier_has_assumed_existence

        # Positive: certify with CheckedProofArtifact directly
        proof_art = checked_proof(t6, cov_target,
            (TopLevelAxiomPremise(declaration_ref(ax_cov)),),
            ProofCertificate((HypothesisNode(1),), 1))
        sup_proof = SS._certify_semantic_support(t6, S, U, ObjectKind, proof_art)
        @test sup_proof.provenance.evidence_kind === :checked_proof

        # Positive: guarded forall and exists reuse _SemanticDomain / _semantic_domain_quantifier
        # Independent Oracle A (manual canonical IR):
        # B(P) = forall x in U, (x in S => x in W)
        # F(P) = exists x in U, (x in S && x in W)
        guarded_all = SS._supported_forall(t6, sup) do x
            membership_formula(x, W)
        end
        expected_all = SS._make_forall_in(U, ObjectKind,
            ImpliesFormula(
                MembershipFormula(BoundVariableTerm(0, ObjectKind), S),
                MembershipFormula(BoundVariableTerm(0, ObjectKind), W)))
        @test SS._ir_equal(guarded_all, expected_all)

        guarded_ex = SS._supported_exists(t6, sup) do x
            membership_formula(x, W)
        end
        expected_ex = SS._make_exists_in(U, ObjectKind,
            AndFormula(
                MembershipFormula(BoundVariableTerm(0, ObjectKind), S),
                MembershipFormula(BoundVariableTerm(0, ObjectKind), W)))
        @test SS._ir_equal(guarded_ex, expected_ex)

        # Negative: Axiom alone is NOT accepted as coverage evidence
        @test_throws ArgumentError SS._certify_semantic_support(t6, S, U, ObjectKind, ax_cov)
        # Negative: Bool / runtime Judgment rejected
        @test_throws ArgumentError SS._certify_semantic_support(t6, S, U, ObjectKind, true)
        @test_throws ArgumentError SS._certify_semantic_support(t6, S, U, ObjectKind, Judgment(Affirmed))

        # Negative: Reversed coverage (forall x in U, x in S) rejected
        rev_target = SS._exact_coverage_target(U, S, ObjectKind)
        t6r, ax_rev = declare_axiom(t6, "ax_rev", "Rev", rev_target)
        t6r2, thm_rev = _s_test_prove_from_axiom(t6r, "thm_rev", "ThmRev", ax_rev)
        @test_throws ArgumentError SS._certify_semantic_support(t6r2, S, U, ObjectKind, thm_rev)

        # Negative: U-relative inclusion (forall x in U, x in S => x in U) rejected!
        rel_incl = forall_in(U; kind=ObjectKind) do x
            ImpliesFormula(membership_formula(x, S), membership_formula(x, U))
        end
        t6u, ax_rel = declare_axiom(t6, "ax_rel", "RelIncl", rel_incl)
        t6u2, thm_rel = _s_test_prove_from_axiom(t6u, "thm_rel", "ThmRel", ax_rel)
        @test_throws ArgumentError SS._certify_semantic_support(t6u2, S, U, ObjectKind, thm_rel)

        # Negative: Atomic SubsetFormula(S, U) rejected!
        sub_atom = subset_formula(S, U)
        t6s, ax_sub = declare_axiom(t6, "ax_sub", "SubAtom", sub_atom)
        t6s2, thm_sub = _s_test_prove_from_axiom(t6s, "thm_sub", "ThmSub", ax_sub)
        @test_throws ArgumentError SS._certify_semantic_support(t6s2, S, U, ObjectKind, thm_sub)

        # Negative: Wrong element kind rejected
        @test_throws ArgumentError SS._certify_semantic_support(t6, S, SetU, SetKind, thm_cov)

        # Negative: Foreign theory / stale snapshot rejected
        t_foreign = TheorySnapshot()
        t_foreign, _ = _s_test_admit_set(t_foreign, "s_set", "S")
        t_foreign, _ = _s_test_admit_set(t_foreign, "u_carrier", "U")
        @test_throws Exception SS._consume_semantic_support(t_foreign, sup)

        # Stale view rejected on direct consumption in descendant theory; explicit rebind succeeds
        t7, _ = _s_test_admit_set(t6, "extra_set", "Extra")
        @test_throws ArgumentError SS._consume_semantic_support(t7, sup)
        sup_rebound = SS._rebind_semantic_support(t7, sup)
        @test sup_rebound.checking_theory_digest == t7.digest
        @test_throws ArgumentError SS._rebind_semantic_support(t_foreign, sup)

        # Negative: non-core Phase-F set cannot be used as support carrier
        comp_S = comprehension_set(U, x -> membership_formula(x, S))
        @test !SS._is_core_formation_domain(comp_S)
        @test_throws ArgumentError SS._validate_support_carrier(t6, comp_S, ObjectKind)
    end

    # -----------------------------------------------------------------------
    # S2: Verified Semantic Elaboration (S-LOGIC-01 .. S-LOGIC-04 & Case A/B)
    # -----------------------------------------------------------------------
    @testset "S2: S-LOGIC-01..04 kernel-checked proofs & Case A vs Case B" begin
        t0 = TheorySnapshot()
        t1, decl_S = _s_test_admit_set(t0, "s_set", "S")
        t2, decl_U = _s_test_admit_set(t1, "u_carrier", "U")
        t3, decl_V = _s_test_admit_set(t2, "v_target", "V")
        t4, decl_f = _s_test_admit_map(t3, "f_map", "f", decl_U, decl_V)

        S = formal_symbol(decl_S)
        U = formal_symbol(decl_U)
        V = formal_symbol(decl_V)
        f = formal_symbol(decl_f)

        cov_target = SS._exact_coverage_target(S, U, ObjectKind)
        t5, ax_cov = declare_axiom(t4, "ax_cov", "Cov(S,U)", cov_target)
        t6, thm_cov = _s_test_prove_from_axiom(t5, "thm_cov", "ThmCov(S,U)", ax_cov)
        sup = SS._certify_semantic_support(t6, S, U, ObjectKind, thm_cov)

        # Case A: both A(P) and B(P) are formable -> :EquivalenceChecked
        res_all = SS._elaborate_supported_quantifier(t6, sup, true) do x
            membership_formula(x, V)
        end
        @test res_all.certification_level === :EquivalenceChecked
        @test res_all.original_formable
        @test res_all.forward_certificate !== nothing
        @test res_all.backward_certificate !== nothing
        @test proof_accepted(check_certificate(res_all.forward_certificate;
            goal=ImpliesFormula(res_all.original_formula, res_all.guarded_formula)))
        @test proof_accepted(check_certificate(res_all.backward_certificate;
            goal=ImpliesFormula(AndFormula(cov_target, res_all.guarded_formula),
                res_all.original_formula)))

        res_ex = SS._elaborate_supported_quantifier(t6, sup, false) do x
            membership_formula(x, V)
        end
        @test res_ex.certification_level === :EquivalenceChecked
        @test res_ex.original_formable
        @test proof_accepted(check_certificate(res_ex.forward_certificate;
            goal=ImpliesFormula(AndFormula(cov_target, res_ex.original_formula),
                res_ex.guarded_formula)))
        @test proof_accepted(check_certificate(res_ex.backward_certificate;
            goal=ImpliesFormula(res_ex.guarded_formula, res_ex.original_formula)))

        # Case B: f : U -> V, predicate f(x) in V.
        # Original `forall x in S, f(x) in V` cannot be formed because x in S does not
        # grant formation qualification x in U. Guarded `forall x in U, x in S => f(x) in V`
        # CAN be formed, and MUST be classified as :CoverageChecked (NOT :EquivalenceChecked).
        res_case_b = SS._elaborate_supported_quantifier(t6, sup, true) do x, ctx
            membership_formula(apply_term(f, x; context=ctx), V)
        end
        @test res_case_b.certification_level === :CoverageChecked
        @test !res_case_b.original_formable
        @test res_case_b.original_formula === nothing
        @test res_case_b.forward_certificate === nothing
        @test res_case_b.backward_certificate === nothing
        @test res_case_b.guarded_formula isa ForAllInFormula
        @test SS._ir_equal(res_case_b.guarded_formula.domain, U)
    end

    # -----------------------------------------------------------------------
    # S3 & S4: RIF Binder-Aware Integration, P Constructed Carrier, PC-001, Replay
    # -----------------------------------------------------------------------
    @testset "S3 & S4: T0->T1(P)->T2(Cov)->T3(RIF+Replay) & PC-001 Bounded Diagnostic" begin
        # T0: base theory with index carrier I, set-valued map A : I -> SetTarget
        t0 = TheorySnapshot()
        t0, decl_I = _s_test_admit_set(t0, "idx_I", "I")
        t0, decl_Y = _s_test_admit_set(t0, "set_codomain_Y", "Y"; element_kind=SetKind)
        t0, decl_A = _s_test_admit_map(t0, "fam_A", "A", decl_I, decl_Y)

        I_sym = formal_symbol(decl_I)
        Y_sym = formal_symbol(decl_Y)
        A_sym = formal_symbol(decl_A)

        # Build RIF descriptor in T0: body = A(BV0), membership requirement BV0 in I
        bv0 = BoundVariableTerm(0, ObjectKind)
        req0 = membership_formula(bv0, I_sym)
        body0 = apply_term(A_sym, bv0; context=FormationContext((req0,)))
        eq_id = SS._RIFEqualityInterpretationID("setsemantics.test.eq.v1")
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            body0, (req0,), (semantic_id(decl_A),), eq_id)
        rif_state = SS._RIFValidationState(
            t0.digest, t0.profile.digest, declaration_ref(decl_I),
            ("setsemantics.test.eq.v1",), (semantic_id(decl_A),))

        # Verify original _rif_family_value STILL rejects open bound variables
        @test_throws ArgumentError SS._rif_family_value(rif, bv0)
        # Verify _rif_binder_elaborate rejects missing membership requirement in empty context
        @test_throws ArgumentError SS._rif_binder_elaborate(rif, bv0, FormationContext())

        # T1: Admit common element support carrier U via P-axis (_ConstructedCarrierDeclaration)
        spec = SS._OriginIssuerSpec(t0.profile.digest, "test.issuer.union", "union_support", 1)
        registry = SS._ClosedIssuerRegistry((
            SS._RegisteredIssuerEntry(spec, "cap.union_support.v1", "1.0.0",
                t0.profile.digest, desc -> (ok=true, extracted_refs=desc.parameter.issuer_refs)),
        ))
        param = SS._OriginParameterArtifact("union_support", 1, UInt8[0x01, 0x02],
            (declaration_ref(decl_I), declaration_ref(decl_A)), ())
        orig_desc = SS._CarrierOriginDescriptor(
            t0.digest, t0.profile.digest, spec, ObjectKind, eq_id, param, "u_constructed")
        receipt = SS._verify_carrier_origin(registry, orig_desc)
        ex_basis = SS._assume_carrier_existence(orig_desc,
            "cap.union_support.v1", "assumed union support existence for S4 integration")
        cand_U = SS._constructed_carrier_candidate(t0, orig_desc, "U_constructed")
        obs_U = Tuple(assume_obligation(t0, cand_U, label)
            for (label, _) in required_obligations(t0, cand_U))
        t1, decl_U = SS._admit_constructed_carrier(t0, orig_desc, receipt, ex_basis,
            obs_U, registry; display_name="U_constructed")
        U_sym = formal_symbol(decl_U)

        # T2: Establish exact family coverage theorem: forall i in I, forall x in A(i), x in U
        fam_cov_target = SS._exact_family_coverage_target(rif, I_sym, U_sym, ObjectKind)
        t2a, ax_fam_cov = declare_axiom(t1, "ax_fam_cov", "FamCov(A,U)", fam_cov_target)
        t2, thm_fam_cov = _s_test_prove_from_axiom(t2a, "thm_fam_cov", "ThmFamCov(A,U)", ax_fam_cov)

        # T3: Certify family support across T0 -> T1 -> T2 (without mutating rif.parent_digest!)
        fam_sup = SS._certify_family_support(t0, t2, rif, rif_state, U_sym,
            ObjectKind, thm_fam_cov)
        @test rif.parent_digest == t0.digest
        @test fam_sup.provenance.carrier_has_assumed_existence == true
        @test declaration_ref(ax_fam_cov) in fam_sup.provenance.axiom_dependencies

        # Negative: Family codomain Y (SetKind) cannot masquerade as element support U (ObjectKind)
        @test_throws ArgumentError SS._certify_family_support(t0, t2, rif, rif_state,
            Y_sym, ObjectKind, thm_fam_cov)

        # Positive: Bounded indexed union membership formula over x in U
        union_mem_all = forall_in(U_sym; name=:x, kind=ObjectKind) do x, ctx_x
            SS._supported_indexed_union_membership(t2, fam_sup, x; context=ctx_x)
        end
        @test union_mem_all isa ForAllInFormula
        @test union_mem_all.body isa ExistsInFormula

        # Positive: Non-authoritative replay recipe for single-set support
        t3, decl_S = _s_test_admit_set(t2, "s_sub", "S_sub")
        S_sym = formal_symbol(decl_S)
        cov_s = SS._exact_coverage_target(S_sym, U_sym, ObjectKind)
        t3a, ax_s = declare_axiom(t3, "ax_s_u", "Cov(S,U)", cov_s)
        t3b, thm_s = _s_test_prove_from_axiom(t3a, "thm_s_u", "ThmCov(S,U)", ax_s)
        sup_s = SS._certify_semantic_support(t3b, S_sym, U_sym, ObjectKind, thm_s)
        @test sup_s.provenance.carrier_has_assumed_existence == true
        guarded_s = SS._supported_forall(t3b, sup_s) do x
            membership_formula(x, U_sym)
        end
        recipe = SS._make_support_replay_recipe(sup_s, guarded_s, true)
        replayed = SS._replay_support_recipe(t3b, recipe, x -> membership_formula(x, U_sym))
        @test SS._ir_equal(replayed.guarded_formula, guarded_s)

        # Negative: Tampered replay recipe rejected
        bad_recipe = SS._SupportReplayRecipe(
            recipe.schema, UInt8(0x99), recipe.semantic_set, recipe.support_carrier,
            recipe.element_kind, recipe.guard_kind, recipe.universal,
            recipe.checking_theory_digest, recipe.foundation_digest,
            recipe.coverage_ref, recipe.expected_guarded_digest)
        @test_throws PortableArtifactVersionError SS._replay_support_recipe(
            t3b, bad_recipe, x -> membership_formula(x, U_sym))
    end
end
