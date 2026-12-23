# Campaign 3B1-F: Foundation-Authorized Set Construction & Minimal SetTheory Provider Tests
# Covers: F1 contracts, F2 provider, F3 P/S integration, Authority Firewall,
# Independent Finite-Set Mathematical Oracle, and Internal Replay.

using Test
using SetSemantics

const SS = SetSemantics

struct _FTestForgedBasis <: SS._AbstractCarrierExistenceBasis
    label::String
end

function _f_test_admit_set(th::TheorySnapshot, k::AbstractString, n::AbstractString;
        kind::FormalKind=ObjectKind)
    c = set_candidate(th, k, n, kind)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

# ---------------------------------------------------------------------------
# Independent Finite-Set Mathematical Oracle (verifies exact vs coverage-only)
# ---------------------------------------------------------------------------
function _oracle_exact_replacement(I::Set, rel::Function, R::Set{Set{Int}})
    # Check totality & functionality: for each i in I, exactly one A with rel(i, A)
    # Here rel(i) returns Vector{Set{Int}} of related values
    img = Set{Set{Int}}()
    for i in I
        vals = rel(i)
        length(vals) == 1 || return (ok=false, reason=:not_functional_or_not_total)
        push!(img, vals[1])
    end
    fwd = all(A -> A in R, img)
    bwd = all(A -> A in img, R)
    return (ok=(fwd && bwd), fwd=fwd, bwd=bwd, exact_image=img)
end

function _oracle_exact_union(R::Set{Set{Int}}, U::Set{Int})
    exact_u = Set{Int}()
    for s in R
        union!(exact_u, s)
    end
    fwd = all(x -> x in U, exact_u)
    bwd = all(x -> x in exact_u, U)
    return (ok=(fwd && bwd), fwd=fwd, bwd=bwd, exact_union=exact_u)
end

@testset "Campaign 3B1-F: Foundation-Authorized Set Construction" begin
    # -----------------------------------------------------------------------
    # 1. Independent Finite-Set Mathematical Oracle (Exact vs Oversized)
    # -----------------------------------------------------------------------
    @testset "F-Oracle: Exact Replacement & Exact Union vs Oversized Counterexamples" begin
        # Empty index set
        r_empty = _oracle_exact_replacement(Set{Int}(), _ -> Set{Int}[], Set{Set{Int}}())
        @test r_empty.ok
        u_empty = _oracle_exact_union(Set{Set{Int}}(), Set{Int}())
        @test u_empty.ok

        # Singleton index set & exact counterexample: I={0}, A(0)={1}, R={{1},{2}}, U={1,2,3}
        I_sing = Set([0])
        A_sing = i -> [Set([1])]
        R_exact = Set([Set([1])])
        R_oversized = Set([Set([1]), Set([2])])
        U_exact = Set([1])
        U_oversized = Set([1, 2, 3])

        @test _oracle_exact_replacement(I_sing, A_sing, R_exact).ok
        ov_r = _oracle_exact_replacement(I_sing, A_sing, R_oversized)
        @test ov_r.fwd && !ov_r.bwd && !ov_r.ok  # coverage holds, exact Replacement FAILS!

        @test _oracle_exact_union(R_exact, U_exact).ok
        ov_u = _oracle_exact_union(R_exact, U_oversized)
        @test ov_u.fwd && !ov_u.bwd && !ov_u.ok  # coverage holds, exact Union FAILS!

        # Non-functional relation (2 values for i=0) & missing totality (0 values)
        @test !_oracle_exact_replacement(I_sing, _ -> [Set([1]), Set([2])], R_oversized).ok
        @test !_oracle_exact_replacement(I_sing, _ -> Set{Int}[], Set{Set{Int}}()).ok

        # Repeated values & extensional equality from different origins
        I_pair = Set([0, 1])
        A_const = _ -> [Set([1, 2])]
        @test _oracle_exact_replacement(I_pair, A_const, Set([Set([1, 2])])).ok
        @test _oracle_exact_union(Set([Set([1, 2])]), Set([1, 2])).ok
    end

    # -----------------------------------------------------------------------
    # 2. Constant Set-Valued Family (No pre-declared target carrier `Sets`!)
    # -----------------------------------------------------------------------
    @testset "F2/F3: Constant set-valued family -> Foundation-derived carrier -> S support" begin
        t0 = TheorySnapshot()
        t0, decl_I = _f_test_admit_set(t0, "f_const_I", "I")
        t0, decl_C = _f_test_admit_set(t0, "f_const_C", "C")
        C_sym = formal_symbol(decl_C)

        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            C_sym, (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        res = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "f_const_union_U";
            display_name="U_const")

        @test res.certificate.qualification.family_class === :constant_set_family
        @test res.certificate.qualification.respectfulness_basis === :structural_constant
        @test !res.certificate.qualification.presupposes_target_carrier
        @test res.certificate.existence_basis isa SS._FoundationDerivedExistenceBasis
        @test res.certificate.existence_basis.contract_mode === :EXACT_UNION
        @test res.certificate.existence_basis.axiom_rules ==
            (:FunctionalReplacement, :ExactUnion, :Extensionality)

        # P-axis provenance reports FOUNDATION_DERIVED_EXISTENCE
        prov = SS._carrier_origin_provenance(res.carrier_theory, res.carrier)
        @test prov.existence_basis_class === :FOUNDATION_DERIVED_EXISTENCE
        @test prov.capability_id == "settheory.functional_family_support.v1"
        # Because setoid obligations were assumed, verification class stays Assumed (never mislabeled!)
        @test prov.verification === Assumed
        # S-axis sees carrier_existence_assumed == false
        @test !SS._carrier_existence_assumed(res.theory, formal_symbol(res.carrier))
        @test res.family_support isa SS._CertifiedFamilySupport
        @test !res.family_support.provenance.carrier_has_assumed_existence

        # Explain transparently records foundation axioms
        rep_U = explain(res.theory, res.carrier)
        @test any(a -> startswith(a.label, "foundation.axiom."), rep_U.admission_assumptions)
        # Formal TheoryBundle export STILL rejects constructed carrier (no tag 10 leak)
        @test_throws ArgumentError encode_bundle(TheoryBundle(res.theory))
    end

    # -----------------------------------------------------------------------
    # 3. Index-Dependent Map-Backed Family -> S support -> Downstream Kernel Theorem
    # -----------------------------------------------------------------------
    @testset "F2/F3: Index-dependent map family -> S support -> Downstream theorem" begin
        t0 = TheorySnapshot()
        t0, decl_I = _f_test_admit_set(t0, "f_map_I", "I")
        t0, decl_Sets = _f_test_admit_set(t0, "f_map_Sets", "Sets"; kind=SetKind)
        c_X = map_candidate(t0, "f_map_X", "X", decl_I, decl_I, decl_Sets)
        obs_X = Tuple(assume_obligation(t0, c_X, l) for (l, _) in required_obligations(t0, c_X))
        t0, decl_X = admit_mathematical(t0, c_X, obs_X)
        I_sym = formal_symbol(decl_I)
        X_sym = formal_symbol(t0, decl_X)

        bv0 = BoundVariableTerm(0, ObjectKind)
        body = SS._make_map_application(X_sym, bv0, membership_formula(bv0, I_sym))
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            body, (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        provider = SS._default_set_theory_provider(t0.profile.digest)
        res = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "f_map_union_U";
            display_name="U_map")

        @test res.certificate.qualification.family_class === :map_backed_family
        @test res.certificate.qualification.presupposes_target_carrier
        @test !isempty(res.certificate.existence_basis.premise_assumptions)
        @test res.family_support isa SS._CertifiedFamilySupport

        # Consume S-axis support in a downstream kernel-checked theorem
        t4 = res.theory
        U_sym = formal_symbol(res.carrier)
        # Prove: forall i in I, forall x in X(i), x in U (via S-axis coverage theorem)
        @test res.coverage_theorem isa Theorem
        rep_cov = explain(t4, res.coverage_theorem)
        @test declaration_ref(res.forward_axiom) in rep_cov.axioms
        @test any(a -> startswith(a.label, "foundation.axiom."), rep_cov.admission_assumptions)
    end

    # -----------------------------------------------------------------------
    # 4. Guarded Family & Nested Constructed Carrier Family
    # -----------------------------------------------------------------------
    @testset "F2/F3: Guarded family & Nested constructed carrier family" begin
        t0 = TheorySnapshot()
        t0, decl_I = _f_test_admit_set(t0, "f_grd_I", "I")
        t0, decl_G = _f_test_admit_set(t0, "f_grd_G", "G")
        t0, decl_C = _f_test_admit_set(t0, "f_grd_C", "C")
        G_sym = formal_symbol(decl_G)
        C_sym = formal_symbol(decl_C)
        guard_formula = membership_formula(BoundVariableTerm(0, ObjectKind), G_sym)

        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            C_sym, (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        res1 = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.guarded.v1", "f_guarded_U";
            guard=guard_formula)
        @test res1.certificate.qualification.guard == guard_formula
        @test res1.family_support === nothing # guarded family not silently coerced to unguarded S-view

        # Nested family referencing the foundation-constructed carrier res1.carrier
        t_nested = res1.theory
        rif_nested = SS._RangeIndependentFamilyDescriptor(
            t_nested.digest, t_nested.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(res1.carrier), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)
        res2 = SS._admit_foundation_family_support(
            t_nested, rif_nested, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "f_nested_U")
        @test res2.certificate.qualification.family_class === :nested_carrier_family
        @test res2.family_support isa SS._CertifiedFamilySupport
    end

    # -----------------------------------------------------------------------
    # 5. Authority Firewall (Fail-Closed Rejection Tests)
    # -----------------------------------------------------------------------
    @testset "F4: Authority Firewall & Fail-Closed Rejection" begin
        t0 = TheorySnapshot()
        t0, decl_I = _f_test_admit_set(t0, "f_fw_I", "I")
        t0, decl_C = _f_test_admit_set(t0, "f_fw_C", "C")
        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        # Unenabled capability rejected
        @test_throws ArgumentError SS._certify_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.nonexistent.v1", "fw_u1")

        # Mismatched equality interpretation rejected
        rif_bad_eq = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._RIFEqualityInterpretationID("eq.unreviewed"))
        @test_throws ArgumentError SS._certify_foundation_family_support(
            t0, rif_bad_eq, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "fw_u2")

        # Bare _AbstractCarrierExistenceBasis subtype STILL rejected by P-axis
        cert = SS._certify_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "fw_u3")
        cand = SS._constructed_carrier_candidate(t0, cert.origin_descriptor, "fw_u3")
        obs = Tuple(assume_obligation(t0, cand, l) for (l, _) in required_obligations(t0, cand))
        @test_throws ArgumentError SS._admit_constructed_carrier(
            t0, cert.origin_descriptor, cert.origin_receipt,
            _FTestForgedBasis("forged"), obs, provider.issuers)

        # Disallowed axiom rule (:Choice) rejected in capability spec
        @test_throws ArgumentError SS._FoundationCapabilitySpec(
            t0.profile.digest, "BadFoundation", "bad.cap.v1", 1,
            :FunctionalFamilySupport, :EXACT_UNION, (:Choice,),
            SS._EQ_FOUNDATION_EXTENSIONAL, cert.capability.issuer_spec,
            cert.capability.trust_profile_digest)

        # Non-exact contract mode (:COVERAGE_ONLY) rejected in capability spec
        @test_throws ArgumentError SS._FoundationCapabilitySpec(
            t0.profile.digest, "BadFoundation", "bad.cap2.v1", 1,
            :FunctionalFamilySupport, :COVERAGE_ONLY, (:FunctionalReplacement,),
            SS._EQ_FOUNDATION_EXTENSIONAL, cert.capability.issuer_spec,
            cert.capability.trust_profile_digest)
    end

    # -----------------------------------------------------------------------
    # 6. Internal Replay Artifact & Defensive Re-Verification
    # -----------------------------------------------------------------------
    @testset "F4: Internal Replay Artifact & Tamper Rejection" begin
        t0 = TheorySnapshot()
        t0, decl_I = _f_test_admit_set(t0, "f_rep_I", "I")
        t0, decl_C = _f_test_admit_set(t0, "f_rep_C", "C")
        provider = SS._default_set_theory_provider(t0.profile.digest)
        rif = SS._RangeIndependentFamilyDescriptor(
            t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
            formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)

        res = SS._admit_foundation_family_support(
            t0, rif, provider.capabilities, provider.issuers,
            "settheory.functional_family_support.v1", "f_rep_U")
        artifact = SS._export_foundation_replay_artifact(res, rif)

        replayed = SS._replay_foundation_family_support(
            t0, artifact, provider.capabilities, provider.issuers)
        @test semantic_digest(replayed.carrier) == semantic_digest(res.carrier)
        @test replayed.certificate.digest == res.certificate.digest
        @test semantic_digest(replayed.coverage_theorem) == semantic_digest(res.coverage_theorem)

        # Wrong parent theory rejected
        t_other, _ = _f_test_admit_set(t0, "f_rep_other", "Other")
        @test_throws ArgumentError SS._replay_foundation_family_support(
            t_other, artifact, provider.capabilities, provider.issuers)
    end
end
