using Test
using SetSemantics

const S = SetSemantics

struct _RepairFakeExistenceBasis <: S._AbstractCarrierExistenceBasis
    origin_id::SemanticDigest
    foundation_digest::SemanticDigest
    capability_id::String
    digest::SemanticDigest
end

@testset "Campaign 3B1-PP-Repair: Carrier Consumption & Existence Authority" begin
    # Helper: build T0 with primitive sets A, B and object a0
    function build_t0()
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "rep.A", "A", ObjectKind)
        t0, setA = declare_set(t0, "rep.A", "A", ObjectKind,
            Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")))
        cB = set_candidate(t0, "rep.B", "B", ObjectKind)
        t0, setB = declare_set(t0, "rep.B", "B", ObjectKind,
            Tuple(assume_obligation(t0, cB, l) for l in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")))
        t0, obj0 = declare_object(t0, "rep.a0", "a0")
        return t0, setA, setB, obj0
    end

    function build_t1(t0, setA; key="rep.X")
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.repair", "Repair.Op", 1)
        reg = S._ClosedIssuerRegistry((
            S._RegisteredIssuerEntry(spec, "cap.repair", "1.0",
                S._hash_fields("RepairTrust", "1"),
                d -> (ok=true, extracted_refs=())),
        ))
        art = S._OriginParameterArtifact("Repair.Op", 1, UInt8[1, 2, 3],
            (declaration_ref(setA),), ())
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec,
            ObjectKind, eq1, art, key)
        rcpt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        obs = Tuple(assume_obligation(t0, cand, l)
            for l in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity"))
        basis = S._assume_carrier_existence(desc, "cap.repair",
            "explicit existence assumption for $key")
        t1, X = S._admit_constructed_carrier(t0, desc, rcpt, basis, obs, reg)
        return t1, X, desc, rcpt, cand, obs, basis, reg
    end

    @testset "IV-3B1PP-01 GREEN: Carrier Consumption Closure & T0 -> T1 -> T2" begin
        t0, setA, setB, obj0 = build_t0()
        t1, X, desc, rcpt, cand, obs, basis, reg = build_t1(t0, setA)
        @test S._validate_snapshot(t1)
        @test lookup(t1, declaration_ref(X)) == X
        @test S._require_admitted_set(t1, declaration_ref(X)) == X

        symX = formal_symbol(X)
        symA = formal_symbol(setA)
        sym0 = formal_symbol(obj0)

        # 1. Signature symbol checking
        phi_mem = MembershipFormula(sym0, symX)
        phi_fa = forall_in(symX, v -> ImpliesFormula(MembershipFormula(v, symX), MembershipFormula(v, symX)))
        phi_ex = exists_in(symX, v -> MembershipFormula(v, symX))
        prod_t = ProductSetTerm(symX, symA)
        @test S._check_signature_symbols!(t1, phi_mem) === nothing
        @test S._check_signature_symbols!(t1, phi_fa) === nothing
        @test S._check_signature_symbols!(t1, phi_ex) === nothing
        @test S._check_signature_symbols!(t1, prod_t) === nothing

        # 2. Axiom & Conjecture referencing X
        t2_ax, ax = declare_axiom(t1, "rep.ax.mem", "a0 in X", phi_mem)
        @test S._validate_snapshot(t2_ax)
        @test declaration_ref(X) in dependencies(ax)

        t2_conj, conj = declare_conjecture(t1, "rep.conj.ex", "exists x in X", phi_ex)
        @test S._validate_snapshot(t2_conj)
        @test declaration_ref(X) in dependencies(conj)

        # 3. Kernel-checked Theorem in T2 referencing X (T0 -> T1 -> T2)
        # Prove: (a0 in X) -> (a0 in X)
        taut_stmt = ImpliesFormula(phi_mem, phi_mem)
        cert = ProofCertificate((
            HypothesisNode(1),
            ImplicationIntroNode(phi_mem, 1),
        ), 2)
        pf = checked_proof(t1, taut_stmt, (), cert)
        t2_thm, thm = declare_theorem(t1, "rep.thm.taut", "tautology on X", taut_stmt, pf)
        @test S._validate_snapshot(t2_thm)
        @test verification_class(thm) === KernelChecked
        @test declaration_ref(X) in dependencies(thm)

        # 4. Map and Relation candidates & declarations with constructed carrier X
        mc = map_candidate(t1, "rep.f", "f: X -> B", X, X, setB)
        @test declaration_ref(X) in dependencies(mc)
        @test formal_symbol(t1, mc) isa FormalMapSymbol
        m_obs = Tuple(assume_obligation(t1, mc, l) for l in ("map.domain_inclusion", "map.respectfulness"))
        t2_map, f_decl = declare_map(t1, "rep.f", "f: X -> B", X, X, setB, m_obs)
        @test S._validate_snapshot(t2_map)
        @test lookup(t2_map, declaration_ref(f_decl)) == f_decl

        rc = relation_candidate(t1, "rep.R", "R on X x B", X, setB)
        @test declaration_ref(X) in dependencies(rc)
        @test formal_symbol(t1, rc) isa FormalRelationSymbol
        r_obs = Tuple(assume_obligation(t1, rc, l) for l in ("relation.respectfulness",))
        t2_rel, r_decl = declare_relation(t1, "rep.R", "R on X x B", X, setB, r_obs)
        @test S._validate_snapshot(t2_rel)
        @test lookup(t2_rel, declaration_ref(r_decl)) == r_decl

        # 5. Rejection of unadmitted / foreign / raw objects
        desc2 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest,
            desc.issuer_spec, ObjectKind, desc.equality_interpretation,
            desc.parameter, "rep.Unadmitted")
        cand_unadmitted = S._constructed_carrier_candidate(t0, desc2)
        @test_throws UnknownDeclarationReferenceError S._require_admitted_set(t1, declaration_ref(cand_unadmitted))
        @test_throws ArgumentError S._check_signature_symbols!(t1, MembershipFormula(sym0, formal_symbol(cand_unadmitted)))
        @test_throws UnknownDeclarationReferenceError map_candidate(t1, "bad.m", "bad", cand_unadmitted, cand_unadmitted, setB)
        @test_throws ArgumentError S._require_admitted_set(t1, declaration_ref(obj0))
        @test_throws MethodError S._require_formation_domain(desc)
    end

    @testset "IV-3B1PP-01 B6: Provisional ProvenObligation Path" begin
        t0, setA, setB, obj0 = build_t0()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.prov", "Prov.Op", 1)
        reg = S._ClosedIssuerRegistry((
            S._RegisteredIssuerEntry(spec, "cap.prov", "1.0",
                S._hash_fields("ProvTrust", "1"),
                d -> (ok=true, extracted_refs=())),
        ))
        art = S._OriginParameterArtifact("Prov.Op", 1, UInt8[9], (declaration_ref(setA),), ())
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec,
            ObjectKind, eq1, art, "prov.X")
        rcpt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        basis = S._assume_carrier_existence(desc, "cap.prov", "existence for prov.X")

        # Build a kernel-checked proof of setoid.reflexivity for provisional candidate `cand`
        # using an explicit T0 axiom (same kernel contract as SetDeclaration ProvenObligation)
        t0_bot, bot_ax = declare_axiom(t0, "prov.bot", "bottom axiom", BottomFormula())
        art_b = S._OriginParameterArtifact("Prov.Op", 1, UInt8[9], (declaration_ref(setA),), ())
        desc_b = S._CarrierOriginDescriptor(t0_bot.digest, t0_bot.profile.digest, spec,
            ObjectKind, eq1, art_b, "prov.X")
        rcpt_b = S._verify_carrier_origin(reg, desc_b)
        cand_b = S._constructed_carrier_candidate(t0_bot, desc_b)
        basis_b = S._assume_carrier_existence(desc_b, "cap.prov", "existence for prov.X")

        refl_formula = required_obligations(t0_bot, cand_b)[1][2]
        @test S._proof_candidate(t0_bot, refl_formula, cand_b) == cand_b
        cert_refl = ProofCertificate((
            HypothesisNode(1),
            FalseElimNode(1, refl_formula),
        ), 2)
        pf_refl = checked_proof(t0_bot, refl_formula,
            (TopLevelAxiomPremise(declaration_ref(bot_ax)),), cert_refl;
            candidate=cand_b)
        @test pf_refl.provisional_candidate == cand_b
        ob_refl = S.prove_obligation(t0_bot, cand_b, "setoid.reflexivity", pf_refl)
        @test ob_refl isa ProvenObligation
        ob_symm = S.assume_obligation(t0_bot, cand_b, "setoid.symmetry")
        ob_tran = S.assume_obligation(t0_bot, cand_b, "setoid.transitivity")

        t1_prov, X_prov = S._admit_constructed_carrier(t0_bot, desc_b, rcpt_b, basis_b,
            (ob_refl, ob_symm, ob_tran), reg)
        @test S._validate_snapshot(t1_prov)
        exp_prov = explain(t1_prov, X_prov)
        @test pf_refl.digest in exp_prov.proven_obligation_proofs
        @test any(a -> a.label == "carrier_origin.existence", exp_prov.admission_assumptions)
        entry_prov = S._entry_for(t1_prov, declaration_ref(X_prov))
        @test !any(a -> a.entry_digest == entry_prov.digest && a.label == "setoid.reflexivity",
            exp_prov.admission_assumptions)

        # Provisional candidate must NOT leak into non-obligation proof targets
        bad_target = MembershipFormula(formal_symbol(obj0), formal_symbol(cand_b))
        @test_throws ArgumentError S._proof_candidate(t0_bot, bad_target, cand_b)
    end

    @testset "IV-3B1PP-02 GREEN: Fail-Closed Existence Authority" begin
        t0, setA, _, _ = build_t0()
        _, _, desc, rcpt, _, obs, _, reg = build_t1(t0, setA; key="auth.X")

        fake = _RepairFakeExistenceBasis(
            S._structural_origin_id(desc), t0.profile.digest, "cap.repair",
            S._hash_fields("FAKE", "1"))
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, rcpt, fake, obs, reg)

        cand = S._constructed_carrier_candidate(t0, desc)
        fake_ev = S._ConstructedCarrierAdmissionEvidence(desc, rcpt, fake, obs, reg.digest)
        @test_throws ArgumentError S._constructed_carrier_admission(cand, t0.digest, fake_ev)
        @test_throws ArgumentError S._validate_existence_basis(fake, S._structural_origin_id(desc), t0.profile.digest, "cap.repair")
    end

    @testset "Stage E: Existence Assumption Propagation T0 -> T1 -> T2" begin
        t0, setA, _, obj0 = build_t0()
        t1, X, _, _, _, _, basis, _ = build_t1(t0, setA; key="prop.X")

        # Theorem depending on X
        phi_x = MembershipFormula(formal_symbol(obj0), formal_symbol(X))
        stmt_x = ImpliesFormula(phi_x, phi_x)
        cert_x = ProofCertificate((HypothesisNode(1), ImplicationIntroNode(phi_x, 1)), 2)
        pf_x = checked_proof(t1, stmt_x, (), cert_x)
        t2, thm_x = declare_theorem(t1, "prop.thm.x", "thm on X", stmt_x, pf_x)

        exp_x = explain(t2, thm_x)
        @test exp_x.verification === KernelChecked
        @test any(a -> a.label == "carrier_origin.existence" && a.digest == basis.digest,
            exp_x.admission_assumptions)
        @test any(a -> a.label == "setoid.reflexivity", exp_x.admission_assumptions)

        # Independent theorem depending only on setA (must NOT inherit X's existence assumption)
        phi_a = MembershipFormula(formal_symbol(obj0), formal_symbol(setA))
        stmt_a = ImpliesFormula(phi_a, phi_a)
        cert_a = ProofCertificate((HypothesisNode(1), ImplicationIntroNode(phi_a, 1)), 2)
        pf_a = checked_proof(t2, stmt_a, (), cert_a)
        t3, thm_a = declare_theorem(t2, "prop.thm.a", "thm on A", stmt_a, pf_a)

        exp_a = explain(t3, thm_a)
        @test exp_a.verification === KernelChecked
        @test !any(a -> a.label == "carrier_origin.existence", exp_a.admission_assumptions)

        # Formal TheoryBundle boundary still rejects T1 and T2 (no tag 10)
        @test_throws ArgumentError encode_bundle(TheoryBundle(t1))
        @test_throws ArgumentError encode_bundle(TheoryBundle(t2))
        b0 = encode_bundle(TheoryBundle(t0))
        @test replay_bundle(b0).theory.digest == t0.digest
    end
end
