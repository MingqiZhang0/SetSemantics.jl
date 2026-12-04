using Test
using SetSemantics

const SS = SetSemantics

function _closure_admit_set(th::TheorySnapshot, k::AbstractString, n::AbstractString;
        kind::FormalKind=ObjectKind)
    c = set_candidate(th, k, n, kind)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

function _closure_admit_map(th::TheorySnapshot, k::AbstractString, n::AbstractString,
        src::AbstractDeclaration, tgt::AbstractDeclaration)
    c = map_candidate(th, k, n, src, src, tgt)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

@testset "Campaign 3B1-S Closure: S-C01..S-C05 Regressions & Bounded PC-001" begin
    # -----------------------------------------------------------------------
    # S-C01: Guard identity consistency (canonicalize once)
    # -----------------------------------------------------------------------
    @testset "S-C01: Guard identity consistency" begin
        t0 = TheorySnapshot()
        t1, decl_I = _closure_admit_set(t0, "c01_I", "I")
        t2, decl_U = _closure_admit_set(t1, "c01_U", "U")
        t3, decl_A = _closure_admit_set(t2, "c01_A", "A")
        t4, decl_W = _closure_admit_set(t3, "c01_W", "W")
        I, U, A, W = formal_symbol(decl_I), formal_symbol(decl_U),
            formal_symbol(decl_A), formal_symbol(decl_W)

        desc = SS._RangeIndependentFamilyDescriptor(
            t4.digest, t4.profile.digest, declaration_ref(decl_I), ObjectKind,
            A, (), (), SS._RIFEqualityInterpretationID("eq.c01"))
        rif_state = SS._RIFValidationState(t4.digest, t4.profile.digest,
            declaration_ref(decl_I), ("eq.c01",), ())

        # 1. Adversarial stateful callback: returns Bot on call 1, (Bot => Bot) on call 2
        vacuous_target = forall_in(I; name=:i, kind=ObjectKind) do i, ctx_i
            inner = forall_in(A; name=:x, kind=ObjectKind, context=ctx_i) do x, _
                membership_formula(x, U)
            end
            ImpliesFormula(BottomFormula(), inner)
        end
        t5, ax_vac = declare_axiom(t4, "c01_ax_vac", "VacCov", vacuous_target)
        t6, thm_vac = prove_theorem(t5, "c01_thm_vac", "ThmVacCov", vacuous_target,
            (TopLevelAxiomPremise(declaration_ref(ax_vac)),),
            ProofCertificate((HypothesisNode(1),), 1))

        calls = Ref(0)
        stateful_guard = (i, ctx) -> begin
            calls[] += 1
            return calls[] == 1 ? BottomFormula() :
                ImpliesFormula(BottomFormula(), BottomFormula())
        end
        sup_stateful = SS._certify_family_support(t4, t6, desc, rif_state, U, ObjectKind,
            thm_vac; index_guard=stateful_guard)
        # Callback MUST be invoked exactly once; coverage guard and stored guard MUST be identical
        @test calls[] == 1
        @test sup_stateful.index_guard_formula == BottomFormula()
        @test sup_stateful.coverage_target.body isa ImpliesFormula
        @test sup_stateful.coverage_target.body.antecedent == sup_stateful.index_guard_formula

        # 2. Pure callback + alpha-renaming invariance
        pure_guard_1 = i -> membership_formula(i, W)
        pure_guard_2 = j -> membership_formula(j, W)
        cov_pure = SS._exact_family_coverage_target(desc, I, U, ObjectKind;
            index_guard=pure_guard_1)
        t7, ax_pure = declare_axiom(t6, "c01_ax_pure", "PureCov", cov_pure)
        t8, thm_pure = prove_theorem(t7, "c01_thm_pure", "ThmPureCov", cov_pure,
            (TopLevelAxiomPremise(declaration_ref(ax_pure)),),
            ProofCertificate((HypothesisNode(1),), 1))
        sup1 = SS._certify_family_support(t4, t8, desc, rif_state, U, ObjectKind,
            thm_pure; index_guard=pure_guard_1)
        sup2 = SS._certify_family_support(t4, t8, desc, rif_state, U, ObjectKind,
            thm_pure; index_guard=pure_guard_2)
        @test sup1.index_guard_formula == sup2.index_guard_formula
        @test sup1.view_digest == sup2.view_digest

        # 3. Restriction preserves Q && R with single invocation
        extra_calls = Ref(0)
        extra_guard = i -> begin
            extra_calls[] += 1
            membership_formula(i, A)
        end
        cov_restr = SS._exact_family_coverage_target(desc, I, U, ObjectKind;
            index_guard=i -> AndFormula(membership_formula(i, W), membership_formula(i, A)))
        t9, ax_restr = declare_axiom(t8, "c01_ax_restr", "RestrCov", cov_restr)
        t10, thm_restr = prove_theorem(t9, "c01_thm_restr", "ThmRestrCov", cov_restr,
            (TopLevelAxiomPremise(declaration_ref(ax_restr)),),
            ProofCertificate((HypothesisNode(1),), 1))
        sup_restr = SS._restrict_family_support(t4, t10, sup1, rif_state, extra_guard, thm_restr)
        @test extra_calls[] == 1
        @test sup_restr.index_guard_formula isa AndFormula
        @test sup_restr.coverage_target.body.antecedent == sup_restr.index_guard_formula
    end

    # -----------------------------------------------------------------------
    # S-C02: RIF dependency closure across snapshots (origin T0 vs checking T2)
    # -----------------------------------------------------------------------
    @testset "S-C02: RIF origin-theory dependency closure" begin
        t0 = TheorySnapshot()
        t0, decl_I = _closure_admit_set(t0, "c02_I", "I")
        t0, decl_U = _closure_admit_set(t0, "c02_U", "U")
        t1, decl_A = _closure_admit_set(t0, "c02_A", "A") # A only in t1, NOT in t0!
        I, U, A = formal_symbol(decl_I), formal_symbol(decl_U), formal_symbol(decl_A)

        bad_desc = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            A, (), (), SS._RIFEqualityInterpretationID("eq.c02"))
        rif_state_t0 = SS._RIFValidationState(t0.digest, t0.profile.digest,
            declaration_ref(decl_I), ("eq.c02",), ())
        target = SS._exact_family_coverage_target(bad_desc, I, U, ObjectKind)
        t2, ax = declare_axiom(t1, "c02_ax", "Cov", target)
        t2, thm = prove_theorem(t2, "c02_thm", "ThmCov", target,
            (TopLevelAxiomPremise(declaration_ref(ax)),),
            ProofCertificate((HypothesisNode(1),), 1))

        # MUST REJECT: A is not admitted in origin_theory t0
        @test_throws Exception SS._certify_family_support(
            t0, t2, bad_desc, rif_state_t0, U, ObjectKind, thm)

        # Positive cross-snapshot: descriptor created in t1 (where I and A exist), certified in t2
        good_desc = SS._RangeIndependentFamilyDescriptor(
            t1.digest, t1.profile.digest, declaration_ref(decl_I), ObjectKind,
            A, (), (), SS._RIFEqualityInterpretationID("eq.c02"))
        rif_state_t1 = SS._RIFValidationState(t1.digest, t1.profile.digest,
            declaration_ref(decl_I), ("eq.c02",), ())
        sup_ok = SS._certify_family_support(t1, t2, good_desc, rif_state_t1, U, ObjectKind, thm)
        @test sup_ok.origin_theory.digest == t1.digest
        @test sup_ok.checking_theory.digest == t2.digest
    end

    # -----------------------------------------------------------------------
    # S-C03: Membership interpretation consistency & non-core MapApplicationTerm
    # -----------------------------------------------------------------------
    @testset "S-C03: Reject unbridged phase_f & positive non-core MapApplicationTerm" begin
        t0 = TheorySnapshot()
        t1, decl_D = _closure_admit_set(t0, "c03_D", "D")
        t2, decl_U = _closure_admit_set(t1, "c03_U", "U")
        t3, decl_W = _closure_admit_set(t2, "c03_W", "W")
        D, U, W = formal_symbol(decl_D), formal_symbol(decl_U), formal_symbol(decl_W)

        # 1. guard_kind=:phase_f MUST be rejected (deferred to F-axis)
        S_pf = comprehension_set(D, x -> membership_formula(x, D))
        cov_pf = SS._exact_coverage_target(S_pf, U, ObjectKind)
        t4, ax_pf = declare_axiom(t3, "c03_ax_pf", "CovPF", cov_pf)
        t5, thm_pf = prove_theorem(t4, "c03_thm_pf", "ThmCovPF", cov_pf,
            (TopLevelAxiomPremise(declaration_ref(ax_pf)),),
            ProofCertificate((HypothesisNode(1),), 1))
        @test_throws ArgumentError SS._certify_semantic_support(
            t5, S_pf, U, ObjectKind, thm_pf; guard_kind=:phase_f)

        # 2. Positive non-core MapApplicationTerm single-set support
        t6, decl_a = declare_object(t5, "c03_a", "a")
        a_sym = formal_symbol(decl_a)
        t6, decl_Sets = _closure_admit_set(t6, "c03_Sets", "Sets"; kind=SetKind)
        # Set-valued map F : D -> Sets (SetKind)
        t7, decl_F = _closure_admit_map(t6, "c03_F", "F", decl_D, decl_Sets)
        F_sym = formal_symbol(t7, decl_F)
        Fa = SS._make_map_application(F_sym, a_sym, membership_formula(a_sym, D))
        @test formal_kind(Fa) === SetKind
        # Core formation firewall MUST still reject Fa as a core quantifier domain
        @test !SS._is_core_formation_domain(Fa)
        @test_throws ArgumentError forall_in(Fa; name=:x, kind=ObjectKind) do x, _
            membership_formula(x, W)
        end
        # Certify atomic support for non-core MapApplicationTerm Fa with carrier U
        # Note: Fa carries qualification `a in D`; declare `a in D` as an axiom in theory
        t7b, ax_a_in_D = declare_axiom(t7, "c03_ax_aD", "aInD", membership_formula(a_sym, D))
        cov_Fa = SS._exact_coverage_target(Fa, U, ObjectKind)
        t8, ax_Fa = declare_axiom(t7b, "c03_ax_Fa", "CovFa", cov_Fa)
        t9, thm_Fa = prove_theorem(t8, "c03_thm_Fa", "ThmCovFa", cov_Fa,
            (TopLevelAxiomPremise(declaration_ref(ax_a_in_D)),
             TopLevelAxiomPremise(declaration_ref(ax_Fa))),
            ProofCertificate((HypothesisNode(2),), 1))
        sup_Fa = SS._certify_semantic_support(t9, Fa, U, ObjectKind, thm_Fa)
        ctx_a = FormationContext(membership_formula(a_sym, D))
        guarded_all = SS._supported_forall(t9, sup_Fa; context=ctx_a) do x
            membership_formula(x, W)
        end
        guarded_ex = SS._supported_exists(t9, sup_Fa; context=ctx_a) do x
            membership_formula(x, W)
        end
        @test guarded_all isa ForAllInFormula
        @test guarded_all.domain == U
        @test guarded_ex isa ExistsInFormula
        @test guarded_ex.domain == U
        # Without a in D as a kernel premise, elaboration stays :CoverageChecked
        elab_Fa = SS._elaborate_supported_quantifier(x -> membership_formula(x, W),
            t9, sup_Fa, true; context=ctx_a)
        @test elab_Fa.certification_level === :CoverageChecked
        @test elab_Fa.forward_certificate === nothing
    end

    # -----------------------------------------------------------------------
    # S-C04: Transitive assumption provenance & real downstream checked theorem
    # -----------------------------------------------------------------------
    @testset "S-C04: Transitive provenance parity & downstream assumption propagation" begin
        t0 = TheorySnapshot()
        t0, decl_S = _closure_admit_set(t0, "c04_S", "S")
        t0, decl_W = _closure_admit_set(t0, "c04_W", "W")
        S, W = formal_symbol(decl_S), formal_symbol(decl_W)

        # T1: Admit constructed carrier U via P-axis with explicit _AssumedExistenceBasis A
        eq_id = SS._RIFEqualityInterpretationID("eq.c04")
        spec = SS._OriginIssuerSpec(t0.profile.digest, "test.issuer.c04", "union_support", 1)
        registry = SS._ClosedIssuerRegistry((
            SS._RegisteredIssuerEntry(spec, "cap.c04.v1", "1.0.0",
                t0.profile.digest, desc -> (ok=true, extracted_refs=desc.parameter.issuer_refs)),
        ))
        param = SS._OriginParameterArtifact("union_support", 1, UInt8[0x01],
            (declaration_ref(decl_S),), ())
        orig_desc = SS._CarrierOriginDescriptor(
            t0.digest, t0.profile.digest, spec, ObjectKind, eq_id, param, "c04_u_constructed")
        receipt = SS._verify_carrier_origin(registry, orig_desc)
        ex_basis = SS._assume_carrier_existence(orig_desc,
            "cap.c04.v1", "assumed carrier U existence for S-C04")
        cand_U = SS._constructed_carrier_candidate(t0, orig_desc, "U_constructed")
        obs_U = Tuple(assume_obligation(t0, cand_U, l)
            for (l, _) in required_obligations(t0, cand_U))
        t1, decl_U = SS._admit_constructed_carrier(t0, orig_desc, receipt, ex_basis,
            obs_U, registry; display_name="U_constructed")
        U = formal_symbol(decl_U)

        # T2: Coverage axiom C and coverage theorem depending on C
        cov = SS._exact_coverage_target(S, U, ObjectKind)
        t2, ax_C = declare_axiom(t1, "c04_axC", "CovAxC", cov)
        t2, thm_C = prove_theorem(t2, "c04_thmC", "ThmCovC", cov,
            (TopLevelAxiomPremise(declaration_ref(ax_C)),),
            ProofCertificate((HypothesisNode(1),), 1))

        # Transitive provenance parity between Theorem and CheckedProofArtifact
        art_via_thm = checked_proof(t2, cov, (TheoremPremise(declaration_ref(thm_C)),),
            ProofCertificate((HypothesisNode(1),), 1))
        sup_thm = SS._certify_semantic_support(t2, S, U, ObjectKind, thm_C)
        sup_art = SS._certify_semantic_support(t2, S, U, ObjectKind, art_via_thm)
        @test declaration_ref(ax_C) in sup_thm.provenance.axiom_dependencies
        @test declaration_ref(ax_C) in sup_art.provenance.axiom_dependencies
        @test sup_art.provenance.carrier_has_assumed_existence == true
        @test !isempty(sup_art.provenance.assumption_dependencies)

        # T3: Downstream theorems
        # (a) Target-only theorem: guarded => guarded (does NOT use coverage axiom C)
        guarded = SS._supported_forall(t2, sup_thm) do x
            membership_formula(x, W)
        end
        target_only_stmt = ImpliesFormula(guarded, guarded)
        t3, thm_target_only = prove_theorem(t2, "c04_thm_target_only", "TargetOnly",
            target_only_stmt, (),
            ProofCertificate((HypothesisNode(1), ImplicationIntroNode(guarded, 1)), 2))
        rep_target = explain(t3, thm_target_only)
        # Target-only theorem MUST NOT carry coverage axiom C
        @test !(declaration_ref(ax_C) in rep_target.axioms)
        # But it DOES carry P-axis existence assumption A (via U in its statement)
        @test any(a -> a.label == "carrier_origin.existence", rep_target.admission_assumptions)

        # (b) Semantic-conclusion theorem: given guarded, deduce original `forall x in S, x in W`
        # using S-LOGIC-02 + coverage theorem thm_C
        orig = forall_in(S; name=:x, kind=ObjectKind) do x, _
            membership_formula(x, W)
        end
        s_logic_02_stmt = ImpliesFormula(AndFormula(cov, guarded), orig)
        t3, thm_s02 = prove_theorem(t3, "c04_thm_s02", "SLogic02", s_logic_02_stmt, (),
            SS._prove_s_logic_02(cov, orig, guarded))
        sem_concl_stmt = ImpliesFormula(guarded, orig)
        # Proof: hyp 1 = thm_C (cov), hyp 2 = thm_s02 ((cov && guarded) => orig), hyp 3 = guarded
        sem_cert = ProofCertificate((
            HypothesisNode(1),            # 1: cov
            HypothesisNode(2),            # 2: (cov && guarded) => orig
            HypothesisNode(3),            # 3: guarded
            AndIntroNode(1, 3),           # 4: cov && guarded
            ImplicationElimNode(2, 4),    # 5: orig
            ImplicationIntroNode(guarded, 5), # 6: guarded => orig
        ), 6)
        t3, thm_sem = prove_theorem(t3, "c04_thm_sem", "SemanticConclusion",
            sem_concl_stmt,
            (TheoremPremise(declaration_ref(thm_C)), TheoremPremise(declaration_ref(thm_s02))),
            sem_cert)
        rep_sem = explain(t3, thm_sem)
        # Semantic conclusion MUST retain coverage axiom C AND carrier existence assumption A
        @test declaration_ref(ax_C) in rep_sem.axioms
        @test any(a -> a.label == "carrier_origin.existence", rep_sem.admission_assumptions)
    end

    # -----------------------------------------------------------------------
    # S-C05: Bounded PC-001 (Grimm Sec 3.4 p.107-108 union_assoc) diagnostic
    # -----------------------------------------------------------------------
    @testset "S-C05: Bounded PC-001 union_assoc kernel-checked bidirectional theorem" begin
        t0 = TheorySnapshot()
        # Outer index carrier L (sg), element index carrier I (sf), common support U
        t1, decl_L = _closure_admit_set(t0, "pc001_L", "L")
        t2, decl_I = _closure_admit_set(t1, "pc001_I", "I")
        t3, decl_U = _closure_admit_set(t2, "pc001_U", "U")
        L, I, U = formal_symbol(decl_L), formal_symbol(decl_I), formal_symbol(decl_U)

        # Inner index family J : L -> Sets (f in Grimm) and element family X : I -> Sets (g in Grimm)
        t3, decl_Sets = _closure_admit_set(t3, "pc001_Sets", "Sets"; kind=SetKind)
        t4, decl_J = _closure_admit_map(t3, "pc001_J", "J", decl_L, decl_Sets)
        J_sym = formal_symbol(t4, decl_J)

        t5, decl_X = _closure_admit_map(t4, "pc001_X", "X", decl_I, decl_Sets)
        X_sym = formal_symbol(t5, decl_X)

        # RIF descriptor for X(i) over I
        bv0 = BoundVariableTerm(0, ObjectKind)
        desc_X = SS._RangeIndependentFamilyDescriptor(
            t5.digest, t5.profile.digest, declaration_ref(decl_I), ObjectKind,
            SS._make_map_application(X_sym, bv0, MembershipFormula(bv0, I)),
            (MembershipFormula(bv0, I),),
            (), SS._RIFEqualityInterpretationID("eq.pc001"))
        rif_state_X = SS._RIFValidationState(t5.digest, t5.profile.digest,
            declaration_ref(decl_I), ("eq.pc001",), ())

        # Coverage axiom for X(i) <= U
        cov_X = SS._exact_family_coverage_target(desc_X, I, U, ObjectKind)
        t6, ax_covX = declare_axiom(t5, "pc001_ax_covX", "CovX", cov_X)
        t6, thm_covX = prove_theorem(t6, "pc001_thm_covX", "ThmCovX", cov_X,
            (TopLevelAxiomPremise(declaration_ref(ax_covX)),),
            ProofCertificate((HypothesisNode(1),), 1))

        # Index reassociation axioms (sf = union_{l in sg} f(l)):
        # (R1) forall i in I, exists l in L, i in J(l)
        reassoc_fwd = forall_in(I; name=:i, kind=ObjectKind) do i, ctx_i
            exists_in(L; name=:l, kind=ObjectKind, context=ctx_i) do l, ctx_il
                membership_formula(i, SS._make_map_application(J_sym, l, membership_formula(l, L)))
            end
        end
        t7, ax_rfwd = declare_axiom(t6, "pc001_ax_rfwd", "ReassocFwd", reassoc_fwd)
        sup_X = SS._certify_family_support(t5, t7, desc_X, rif_state_X, U, ObjectKind, thm_covX)

        # Test require_carrier_membership=true contract
        free_x = ParameterTerm("__pc001_free_x", ObjectKind)
        @test_throws ArgumentError SS._supported_indexed_union_membership(
            t7, sup_X, free_x; require_carrier_membership=true)

        # Construct LHS(x) and RHS(x) under forall x in U
        # LHS(x) := exists i in I, x in X(i)
        # RHS(x) := exists l in L, exists i in I, (i in J(l)) && (x in X(i))
        bounded_fwd = forall_in(U; name=:x, kind=ObjectKind) do x, ctx_x
            lhs = SS._supported_indexed_union_membership(t7, sup_X, x;
                name=:i, context=ctx_x, require_carrier_membership=true)
            rhs = exists_in(L; name=:l, kind=ObjectKind, context=ctx_x) do l, ctx_xl
                exists_in(I; name=:i, kind=ObjectKind, context=ctx_xl) do i, ctx_xli
                    AndFormula(
                        membership_formula(i, SS._make_map_application(J_sym, l, membership_formula(l, L))),
                        membership_formula(x, SS._rif_binder_elaborate(desc_X, i, ctx_xli)))
                end
            end
            ImpliesFormula(lhs, rhs)
        end

        bounded_bwd = forall_in(U; name=:x, kind=ObjectKind) do x, ctx_x
            lhs = SS._supported_indexed_union_membership(t7, sup_X, x;
                name=:i, context=ctx_x, require_carrier_membership=true)
            rhs = exists_in(L; name=:l, kind=ObjectKind, context=ctx_x) do l, ctx_xl
                exists_in(I; name=:i, kind=ObjectKind, context=ctx_xl) do i, ctx_xli
                    AndFormula(
                        membership_formula(i, SS._make_map_application(J_sym, l, membership_formula(l, L))),
                        membership_formula(x, SS._rif_binder_elaborate(desc_X, i, ctx_xli)))
                end
            end
            ImpliesFormula(rhs, lhs)
        end

        # Kernel-checked proof of bounded_fwd:
        # Premise 1: reassoc_fwd = forall i in I, exists l in L, i in J(l)
        px = ParameterTerm("__pc001_x", ObjectKind)
        pi = ParameterTerm("__pc001_i", ObjectKind)
        pl = ParameterTerm("__pc001_l", ObjectKind)
        lhs_x = substitute_bound(bounded_fwd.body.antecedent, px; index=0)::ExistsInFormula
        rhs_x = substitute_bound(bounded_fwd.body.consequent, px; index=0)::ExistsInFormula
        rhs_xl = substitute_bound(rhs_x.body, pl; index=0)::ExistsInFormula
        # Inside ForAllIntro(bounded_fwd, px): hyps = [reassoc_fwd, x in U]
        # Inside ImplicationIntro(lhs_x): hyps = [reassoc_fwd, x in U, lhs_x]
        # Inside ExistsElim(lhs_x, pi): hyps = [reassoc_fwd, x in U, lhs_x, i in I, x in X(i)]
        # ForAllElim(reassoc_fwd, pi) => exists l in L, i in J(l)
        # Inside ExistsElim(ex_l, pl): hyps = [reassoc_fwd, x in U, lhs_x, i in I, x in X(i), l in L, i in J(l)]
        fwd_cert = ProofCertificate((
            HypothesisNode(1),            # 1: reassoc_fwd
            HypothesisNode(3),            # 2: lhs_x
            ForAllElimNode(1, pi),        # 3: exists l in L, i in J(l) (uses i in I at hyp 4)
            HypothesisNode(7),            # 4: i in J(l)
            HypothesisNode(5),            # 5: x in X(i)
            AndIntroNode(4, 5),           # 6: i in J(l) && x in X(i)
            ExistsIntroNode(rhs_xl, pi, 6), # 7: exists i in I, i in J(l) && x in X(i) (uses i in I at hyp 4)
            ExistsIntroNode(rhs_x, pl, 7),  # 8: rhs_x (uses l in L at hyp 6)
            ExistsElimNode(3, pl, 8),     # 9: rhs_x
            ExistsElimNode(2, pi, 9),     # 10: rhs_x
            ImplicationIntroNode(lhs_x, 10), # 11: lhs_x => rhs_x
            ForAllIntroNode(bounded_fwd, px, 11), # 12: bounded_fwd
        ), 12)
        t8, thm_pc001_fwd = prove_theorem(t7, "pc001_thm_fwd", "BoundedUnionAssocFwd",
            bounded_fwd, (TopLevelAxiomPremise(declaration_ref(ax_rfwd)),), fwd_cert)
        @test declaration_ref(ax_rfwd) in explain(t8, thm_pc001_fwd).axioms

        # Kernel-checked proof of bounded_bwd (no extra axiom needed since inner quantifier is over I):
        # Inside ForAllIntro(bounded_bwd, px): hyps = [x in U]
        # Inside ImplicationIntro(rhs_x): hyps = [x in U, rhs_x]
        # Inside ExistsElim(rhs_x, pl): hyps = [x in U, rhs_x, l in L, rhs_xl]
        # Inside ExistsElim(rhs_xl, pi): hyps = [x in U, rhs_x, l in L, rhs_xl, i in I, i in J(l) && x in X(i)]
        bwd_cert = ProofCertificate((
            HypothesisNode(2),            # 1: rhs_x
            HypothesisNode(4),            # 2: rhs_xl
            HypothesisNode(6),            # 3: i in J(l) && x in X(i)
            AndElimRightNode(3),          # 4: x in X(i)
            ExistsIntroNode(lhs_x, pi, 4), # 5: lhs_x (uses i in I at hyp 5)
            ExistsElimNode(2, pi, 5),     # 6: lhs_x
            ExistsElimNode(1, pl, 6),     # 7: lhs_x
            ImplicationIntroNode(rhs_x, 7), # 8: rhs_x => lhs_x
            ForAllIntroNode(bounded_bwd, px, 8), # 9: bounded_bwd
        ), 9)
        t9, thm_pc001_bwd = prove_theorem(t8, "pc001_thm_bwd", "BoundedUnionAssocBwd",
            bounded_bwd, (), bwd_cert)
        @test isempty(explain(t9, thm_pc001_bwd).axioms)
    end
end
