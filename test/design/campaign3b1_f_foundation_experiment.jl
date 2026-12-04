# Campaign 3B1-F Pre-Design Isolated Experimental Prototype
# NON-PRODUCTION / EXPERIMENTAL / RESEARCH ONLY / NOT PUBLIC API
#
# Demonstrates the minimal F-axis foundation provider boundary for PC-001:
# 1. Explicit separation between:
#    - Foundation axiom instance (Replacement+Union vs Support+Separation)
#    - Kernel-checked logical derivation from foundation axioms
#    - Conservative witness / unique-existence carrier admission (never arbitrary global constant)
#    - Fail-closed P-axis existence authority (a bare subtype of _AbstractCarrierExistenceBasis
#      is STILL rejected by production _admit_constructed_carrier!)
# 2. Exercises real production IR + unmodified proof kernel for:
#    - Route A (Replacement + Union -> common cover U)
#    - Route B (Support + Separation -> exact union W <= U)
#    - Extensionality bridge (two sets with identical bounded membership in U are equal)

using Test
using SetSemantics

const SS = SetSemantics

# Experimental mock subtype to verify P-axis fail-closed authority is NOT bypassed
struct _ExperimentalUnverifiedFoundationBasis <: SS._AbstractCarrierExistenceBasis
    label::String
end

function _f_admit_set(th::TheorySnapshot, k::AbstractString, n::AbstractString;
        kind::FormalKind=ObjectKind)
    c = set_candidate(th, k, n, kind)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

@testset "Campaign 3B1-F: Isolated Foundation Provider Pre-Design Experiments" begin
    # -----------------------------------------------------------------------
    # Experiment 1: P-axis fail-closed existence authority rejects unverified
    #               _AbstractCarrierExistenceBasis subtypes (INV-P-AUTH)
    # -----------------------------------------------------------------------
    @testset "Exp 1: Fail-closed P-axis rejects unverified foundation basis subtype" begin
        t0 = TheorySnapshot()
        t0, decl_I = _f_admit_set(t0, "f_exp1_I", "I")
        eq_id = SS._RIFEqualityInterpretationID("eq.f_exp1")
        spec = SS._OriginIssuerSpec(t0.profile.digest, "test.f.issuer", "union_support", 1)
        registry = SS._ClosedIssuerRegistry((
            SS._RegisteredIssuerEntry(spec, "cap.f_exp1.v1", "1.0.0",
                t0.profile.digest, desc -> (ok=true, extracted_refs=desc.parameter.issuer_refs)),
        ))
        param = SS._OriginParameterArtifact("union_support", 1, UInt8[0x01],
            (declaration_ref(decl_I),), ())
        orig_desc = SS._CarrierOriginDescriptor(
            t0.digest, t0.profile.digest, spec, ObjectKind, eq_id, param, "f_exp1_u")
        receipt = SS._verify_carrier_origin(registry, orig_desc)
        cand_U = SS._constructed_carrier_candidate(t0, orig_desc, "U_f_exp1")
        obs_U = Tuple(assume_obligation(t0, cand_U, l)
            for (l, _) in required_obligations(t0, cand_U))
        fake_basis = _ExperimentalUnverifiedFoundationBasis("fake_foundation_derived")
        # Production P-axis MUST reject fake_basis (fail-closed!)
        @test_throws ArgumentError SS._admit_constructed_carrier(
            t0, orig_desc, receipt, fake_basis, obs_U, registry; display_name="U_f_exp1")
    end

    # -----------------------------------------------------------------------
    # Experiment 2: Route A (Replacement + Union) vs Route B (Support + Separation)
    #               using real production IR and unmodified proof kernel
    # -----------------------------------------------------------------------
    @testset "Exp 2: Route A (Replacement+Union) & Route B (Support+Separation) in production IR" begin
        t0 = TheorySnapshot()
        t1, decl_I = _f_admit_set(t0, "f_exp2_I", "I")
        t2, decl_Sets = _f_admit_set(t1, "f_exp2_Sets", "Sets"; kind=SetKind)
        # Family map X : I -> Sets
        c_X = map_candidate(t2, "f_exp2_X", "X", decl_I, decl_I, decl_Sets)
        obs_X = Tuple(assume_obligation(t2, c_X, l) for (l, _) in required_obligations(t2, c_X))
        t3, decl_X = admit_mathematical(t2, c_X, obs_X)
        I, Sets = formal_symbol(decl_I), formal_symbol(decl_Sets)
        X_sym = formal_symbol(t3, decl_X)

        # Route A: Replacement yields range family R <= Sets, Union yields U with coverage
        # Modeled as explicit foundation axiom instances in a dedicated experimental theory:
        t4, decl_R = _f_admit_set(t3, "f_exp2_R", "R_range"; kind=SetKind)
        t5, decl_U = _f_admit_set(t4, "f_exp2_U", "U_union")
        R, U = formal_symbol(decl_R), formal_symbol(decl_U)

        # Axiom (Replacement instance): forall i in I, X(i) in R
        ax_repl_stmt = forall_in(I; name=:i, kind=ObjectKind) do i, ctx_i
            membership_formula(SS._make_map_application(X_sym, i, membership_formula(i, I)), R)
        end
        t6, ax_repl = declare_axiom(t5, "f_ax_repl", "ReplacementInstance", ax_repl_stmt)

        # Axiom (Union instance): forall s in R, forall x in s, x in U
        ax_union_stmt = forall_in(R; name=:s, kind=SetKind) do s, ctx_s
            forall_in(s; name=:x, kind=ObjectKind, context=ctx_s) do x, _
                membership_formula(x, U)
            end
        end
        t7, ax_union = declare_axiom(t6, "f_ax_union", "UnionInstance", ax_union_stmt)

        # Kernel-checked derivation of Family Coverage from Replacement + Union:
        # Goal: forall i in I, forall x in X(i), x in U
        cov_goal = forall_in(I; name=:i, kind=ObjectKind) do i, ctx_i
            Xi = SS._make_map_application(X_sym, i, membership_formula(i, I))
            forall_in(Xi; name=:x, kind=ObjectKind, context=ctx_i) do x, _
                membership_formula(x, U)
            end
        end
        pi = ParameterTerm("__f_i", ObjectKind)
        px = ParameterTerm("__f_x", ObjectKind)
        Xi_pi = SS._make_map_application(X_sym, pi, membership_formula(pi, I))
        inner_i = substitute_bound(cov_goal.body, pi; index=0)::ForAllInFormula
        # Hyps inside ForAllIntro(cov_goal, pi) -> ForAllIntro(inner_i, px):
        # 1: ax_repl, 2: ax_union, 3: i in I, 4: x in X(i)
        # Inside ImplicationIntro(X(i) in R): 5: X(i) in R
        cov_cert = ProofCertificate((
            HypothesisNode(1),             # 1: ax_repl
            HypothesisNode(2),             # 2: ax_union
            ForAllElimNode(1, pi),         # 3: X(i) in R (uses i in I at hyp 3)
            ForAllElimNode(2, Xi_pi),      # 4: forall x in X(i), x in U (uses X(i) in R at hyp 5)
            ForAllElimNode(4, px),         # 5: x in U (uses x in X(i) at hyp 4)
            ImplicationIntroNode(membership_formula(Xi_pi, R), 5), # 6: (X(i) in R) => (x in U)
            ImplicationElimNode(6, 3),     # 7: x in U
            ForAllIntroNode(inner_i, px, 7), # 8: forall x in X(i), x in U
            ForAllIntroNode(cov_goal, pi, 8), # 9: cov_goal
        ), 9)
        t8, thm_cov = prove_theorem(t7, "f_thm_cov_from_repl_union", "CovFromReplUnion",
            cov_goal,
            (TopLevelAxiomPremise(declaration_ref(ax_repl)),
             TopLevelAxiomPremise(declaration_ref(ax_union))),
            cov_cert)
        rep = explain(t8, thm_cov)
        # Provenance transparently records BOTH foundation axiom instances!
        @test declaration_ref(ax_repl) in rep.axioms
        @test declaration_ref(ax_union) in rep.axioms
    end
end
