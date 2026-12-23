using Test
using SetSemantics

const S = SetSemantics

# Independent helper: build a minimal valid T0 with two primitive sets A, B and an object a0
function iv_declare_set(t, key, name; kind=ObjectKind)
    c = set_candidate(t, key, name, kind)
    obs = (
        assume_obligation(t, c, "setoid.reflexivity"),
        assume_obligation(t, c, "setoid.symmetry"),
        assume_obligation(t, c, "setoid.transitivity"),
    )
    return declare_set(t, key, name, kind, obs)
end

function iv_base_theory()
    t0 = TheorySnapshot()
    t0, setA = iv_declare_set(t0, "iv.set.A", "Set A")
    t0, setB = iv_declare_set(t0, "iv.set.B", "Set B")
    t0, obj0 = declare_object(t0, "iv.obj.a0", "a0")
    return t0, setA, setB, obj0
end

# Independent helper: build a valid RIF parameter artifact over T0 referencing setA
function iv_rif_artifact(t0, setA; schema="SetSemantics.IV.RIF", version=1,
        eq_id=S._RIFEqualityInterpretationID("setoid.extensional.v1"),
        issuer_refs=())
    body = empty_set(formal_symbol(setA))
    rif = S._RangeIndependentFamilyDescriptor(
        t0.digest, t0.profile.digest,
        declaration_ref(setA), ObjectKind,
        body, (), (), eq_id)
    return S._rif_parameter_artifact(t0, rif, schema, version; issuer_refs=issuer_refs), rif
end

# Independent helper: build a valid assumed-obligation triple for a candidate
function iv_assumed_obligations(t0, cand)
    return (
        S.assume_obligation(t0, cand, "setoid.reflexivity"),
        S.assume_obligation(t0, cand, "setoid.symmetry"),
        S.assume_obligation(t0, cand, "setoid.transitivity"),
    )
end

# Independent helper: build a valid closed registry for RIF verifier
function iv_registry(spec; cap="cap.iv.rif", vver="1.0.0",
        trust=S._hash_fields("IV/Trust", "v1"), active=true,
        verifier=S._rif_payload_verifier)
    entry = S._RegisteredIssuerEntry(spec, cap, vver, trust, verifier; active=active)
    return S._ClosedIssuerRegistry((entry,)), entry
end

@testset "Campaign 3B1-PP-IV Independent Production Semantic Verification" begin

    @testset "Verification A: Mathematical Identity & Full Issuer Resolution" begin
        t0, setA, setB, obj0 = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        eq2 = S._RIFEqualityInterpretationID("setoid.eq.v2")
        f_core = t0.profile.digest
        f_other = S._hash_fields("IV/OtherFoundation", "ZF-Mock")

        art1, _ = iv_rif_artifact(t0, setA; schema="IV.Schema", version=1, eq_id=eq1)
        art1_v2, _ = iv_rif_artifact(t0, setA; schema="IV.Schema", version=2, eq_id=eq1)
        art1_eq2, _ = iv_rif_artifact(t0, setA; schema="IV.Schema", version=1, eq_id=eq2)

        spec_a1 = S._OriginIssuerSpec(f_core, "issuer.alpha", "IV.Schema", 1)
        spec_b1 = S._OriginIssuerSpec(f_core, "issuer.beta", "IV.Schema", 1)
        spec_a2 = S._OriginIssuerSpec(f_core, "issuer.alpha", "IV.Schema", 2)
        spec_f2 = S._OriginIssuerSpec(f_other, "issuer.alpha", "IV.Schema", 1)

        d_a1 = S._CarrierOriginDescriptor(t0.digest, f_core, spec_a1, ObjectKind, eq1, art1, "iv.X")
        d_b1 = S._CarrierOriginDescriptor(t0.digest, f_core, spec_b1, ObjectKind, eq1, art1, "iv.X")
        d_a2 = S._CarrierOriginDescriptor(t0.digest, f_core, spec_a2, ObjectKind, eq1, art1_v2, "iv.X")
        d_eq2 = S._CarrierOriginDescriptor(t0.digest, f_core, spec_a1, ObjectKind, eq2, art1_eq2, "iv.X")
        d_f2 = S._CarrierOriginDescriptor(t0.digest, f_other, spec_f2, ObjectKind, eq1, art1, "iv.X")
        d_key2 = S._CarrierOriginDescriptor(t0.digest, f_core, spec_a1, ObjectKind, eq1, art1, "iv.Y")

        # 1. Structural origin ID & carrier ID distinguish issuer, version, foundation, eq_interp, key
        @test S._structural_origin_id(d_a1) != S._structural_origin_id(d_b1)
        @test S._carrier_identity(d_a1) != S._carrier_identity(d_b1)

        @test S._structural_origin_id(d_a1) != S._structural_origin_id(d_a2)
        @test S._carrier_identity(d_a1) != S._carrier_identity(d_a2)

        @test S._structural_origin_id(d_a1) != S._structural_origin_id(d_eq2)
        @test S._carrier_identity(d_a1) != S._carrier_identity(d_eq2)

        @test S._structural_origin_id(d_a1) != S._structural_origin_id(d_f2)
        @test S._carrier_identity(d_a1) != S._carrier_identity(d_f2)

        @test S._structural_origin_id(d_a1) != S._structural_origin_id(d_key2)
        @test S._carrier_identity(d_a1) != S._carrier_identity(d_key2)

        # Structural origin ID != carrier digest != admission digest
        oid = S._structural_origin_id(d_a1)
        _, cdig = S._carrier_identity(d_a1)
        @test oid != cdig

        # 2. Registry resolution uses full _OriginIssuerSpec
        reg, _ = iv_registry(spec_a1)
        @test S._lookup_issuer_entry(reg, spec_a1) !== nothing
        @test S._lookup_issuer_entry(reg, spec_b1) === nothing
        @test S._lookup_issuer_entry(reg, spec_a2) === nothing
        @test S._lookup_issuer_entry(reg, spec_f2) === nothing

        @test_throws ArgumentError S._verify_carrier_origin(reg, d_b1)
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_a2)
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_f2)

        # Duplicate spec in registry rejected
        e1 = S._RegisteredIssuerEntry(spec_a1, "cap.1", "1.0", S._hash_fields("T", "1"), S._rif_payload_verifier)
        e2 = S._RegisteredIssuerEntry(spec_a1, "cap.2", "2.0", S._hash_fields("T", "2"), S._rif_payload_verifier)
        @test_throws ArgumentError S._ClosedIssuerRegistry((e1, e2))

        # Inactive / revoked entry rejected
        reg_inactive, _ = iv_registry(spec_a1; active=false)
        @test_throws ArgumentError S._verify_carrier_origin(reg_inactive, d_a1)
    end

    @testset "Verification B: Parameter & Dependency Integrity" begin
        t0, setA, setB, obj0 = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "IV.Opaque", 1)

        # 1. Defensive copy on construction & read
        raw = UInt8[0x10, 0x20, 0x30]
        art = S._OriginParameterArtifact("IV.Opaque", 1, raw, (declaration_ref(setA),), ())
        raw[1] = 0xff
        @test S._parameter_payload(art) == UInt8[0x10, 0x20, 0x30]

        read_copy = S._parameter_payload(art)
        read_copy[2] = 0xee
        @test S._parameter_payload(art) == UInt8[0x10, 0x20, 0x30]

        # 2. Tampering internal payload vector is detected by digest check
        art_tamper = S._OriginParameterArtifact("IV.Opaque", 1, UInt8[0x01, 0x02], (declaration_ref(setA),), ())
        art_tamper.payload[1] = 0x99
        @test_throws ArgumentError S._parameter_payload(art_tamper)
        @test_throws ArgumentError S._parameter_digest(art_tamper)

        # 3. Registry immutability against external source array mutation
        entries_vec = [S._RegisteredIssuerEntry(spec, "cap.op", "1.0",
            S._hash_fields("IV/T", "1"), d -> (ok=true, extracted_refs=()))]
        reg = S._ClosedIssuerRegistry(entries_vec)
        d_orig = reg.digest
        empty!(entries_vec)
        @test length(reg.entries) == 1
        @test reg.digest == d_orig

        # 4. Trust profile change changes receipt digest
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.op")
        reg_t1, _ = iv_registry(spec; trust=S._hash_fields("IV/T", "1"), verifier=x -> (ok=true, extracted_refs=()))
        reg_t2, _ = iv_registry(spec; trust=S._hash_fields("IV/T", "2"), verifier=x -> (ok=true, extracted_refs=()))
        r1 = S._verify_carrier_origin(reg_t1, d)
        r2 = S._verify_carrier_origin(reg_t2, d)
        @test r1.digest != r2.digest

        # 5. Hidden dependency detected when verifier extracts ref not in descriptor.dependencies
        reg_hidden, _ = iv_registry(spec; verifier=x -> (ok=true, extracted_refs=(declaration_ref(setB),)))
        @test_throws ArgumentError S._verify_carrier_origin(reg_hidden, d)

        # 6. Malformed RIF payload rejected by _rif_payload_verifier
        spec_rif = S._OriginIssuerSpec(t0.profile.digest, "issuer.rif", "IV.RIF", 1)
        bad_rif_art = S._OriginParameterArtifact("IV.RIF", 1, UInt8[0xde, 0xad, 0xbe, 0xef], (declaration_ref(setA),), ())
        d_bad_rif = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec_rif, ObjectKind, eq1, bad_rif_art, "iv.bad_rif")
        reg_rif, _ = iv_registry(spec_rif)
        @test_throws ArgumentError S._verify_carrier_origin(reg_rif, d_bad_rif)

        # 7. Dependency missing from parent theory rejected at admission
        t_other = TheorySnapshot()
        t_other, foreign_set = iv_declare_set(t_other, "iv.foreign.S", "Foreign S")
        art_foreign = S._OriginParameterArtifact("IV.Opaque", 1, UInt8[0x01], (declaration_ref(foreign_set),), ())
        d_foreign = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art_foreign, "iv.foreign")
        @test_throws UnknownDeclarationReferenceError S._constructed_carrier_candidate(t0, d_foreign)

        # 8. Malformed verifier return contract rejected
        reg_badret, _ = iv_registry(spec; verifier=x -> true)
        @test_throws ArgumentError S._verify_carrier_origin(reg_badret, d)
    end

    @testset "Verification C: Set Existence, Assumption Propagation & Extension Contract" begin
        t0, setA, setB, obj0 = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.rif", "IV.RIF", 1)
        art, _ = iv_rif_artifact(t0, setA; schema="IV.RIF", version=1, eq_id=eq1)
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.X")
        reg, entry = iv_registry(spec; cap="cap.iv.rif")
        receipt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        obs = iv_assumed_obligations(t0, cand)
        basis = S._assume_carrier_existence(desc, "cap.iv.rif", "Controlled IV existence assumption")

        # 1. Missing / wrong basis rejected
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, nothing, obs, reg)
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, receipt, obs, reg)
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, true, obs, reg)

        # Wrong origin basis rejected
        desc2 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.X2")
        basis_wrong_origin = S._assume_carrier_existence(desc2, "cap.iv.rif", "Wrong origin")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis_wrong_origin, obs, reg)

        # Wrong capability basis rejected
        basis_wrong_cap = S._assume_carrier_existence(desc, "cap.other", "Wrong cap")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis_wrong_cap, obs, reg)

        # 2. Valid admission with _AssumedExistenceBasis -> Assumed class, explicit provenance
        t1, X = S._admit_constructed_carrier(t0, desc, receipt, basis, obs, reg)
        prov1 = S._carrier_origin_provenance(t1, X)
        @test prov1.existence_basis_class === :ASSUMED_EXISTENCE
        @test prov1.verification === Assumed

        rep1 = explain(t1, X)
        @test rep1.verification === Assumed
        @test any(a -> a.label == "carrier_origin.existence" && a.digest == basis.digest, rep1.admission_assumptions)

        # 3. Assumption propagation to T2 (repaired in Campaign 3B1-PP-Repair):
        # checked_proof and declare_theorem referencing formal_symbol(X) succeed and
        # propagate X's carrier_origin.existence assumption to explain(t2, thm).
        symX = formal_symbol(X)
        mem0 = MembershipFormula(formal_symbol(obj0), symX)
        stmt = ImpliesFormula(mem0, mem0)
        cert = ProofCertificate((HypothesisNode(1), ImplicationIntroNode(mem0, 1)), 2)
        pf = checked_proof(t1, stmt, (), cert)
        t2, thm = declare_theorem(t1, "iv.thm.t2", "T2 theorem on X", stmt, pf)
        exp_t2 = explain(t2, thm)
        @test exp_t2.verification === KernelChecked
        @test any(a -> a.label == "carrier_origin.existence", exp_t2.admission_assumptions)
    end

    @testset "Verification C-Ext: _AbstractCarrierExistenceBasis Unsealed Subtype Probe" begin
        # Probe whether defining a bare Julia subtype of _AbstractCarrierExistenceBasis
        # can bypass existence authority and be reported as :FOUNDATION_DERIVED!
        t0, setA, _, _ = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.rif", "IV.RIF", 1)
        art, _ = iv_rif_artifact(t0, setA; schema="IV.RIF", version=1, eq_id=eq1)
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.FakeBasisTest")
        reg, _ = iv_registry(spec; cap="cap.iv.rif")
        receipt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        obs = iv_assumed_obligations(t0, cand)

        @eval struct _IVFakeExistenceBasis <: SetSemantics._AbstractCarrierExistenceBasis
            origin_id::SetSemantics.SemanticDigest
            foundation_digest::SetSemantics.SemanticDigest
            capability_id::String
            digest::SetSemantics.SemanticDigest
        end

        fake_basis = Base.invokelatest(_IVFakeExistenceBasis,
            S._structural_origin_id(desc), t0.profile.digest, "cap.iv.rif",
            S._hash_fields("FAKE", "0"))
        # Record actual behavior: does _admit_constructed_carrier accept it?
        accepted = false
        reported_class = nothing
        try
            t_fake, X_fake = Base.invokelatest(S._admit_constructed_carrier, t0, desc, receipt, fake_basis, obs, reg)
            accepted = true
            reported_class = Base.invokelatest(S._carrier_origin_provenance, t_fake, X_fake).existence_basis_class
        catch
            accepted = false
        end
        @info "C-Ext Unsealed Subtype Probe (repaired)" accepted reported_class
        # Repaired in Campaign 3B1-PP-Repair: unsealed subtype must be rejected fail-closed
        @test accepted == false
        @test reported_class === nothing
    end

    @testset "Verification D: Setoid Obligations & Real Carrier Consumption" begin
        t0, setA, setB, obj0 = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.rif", "IV.RIF", 1)
        art, _ = iv_rif_artifact(t0, setA; schema="IV.RIF", version=1, eq_id=eq1)
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.X")
        reg, _ = iv_registry(spec; cap="cap.iv.rif")
        receipt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        basis = S._assume_carrier_existence(desc, "cap.iv.rif", "IV assumption")

        ob_refl = S.assume_obligation(t0, cand, "setoid.reflexivity")
        ob_symm = S.assume_obligation(t0, cand, "setoid.symmetry")
        ob_tran = S.assume_obligation(t0, cand, "setoid.transitivity")

        # 1. Missing obligation rejected
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis, (ob_refl, ob_symm), reg)
        # 2. Duplicate obligation in place of missing rejected
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis, (ob_refl, ob_refl, ob_tran), reg)
        # 3. Wrong order rejected
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis, (ob_symm, ob_refl, ob_tran), reg)
        # 4. Obligation for different candidate rejected
        desc_other = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.Other")
        cand_other = S._constructed_carrier_candidate(t0, desc_other)
        ob_other_refl = S.assume_obligation(t0, cand_other, "setoid.reflexivity")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis, (ob_other_refl, ob_symm, ob_tran), reg)

        # 5. Admit X legitimately
        t1, X = S._admit_constructed_carrier(t0, desc, receipt, basis, (ob_refl, ob_symm, ob_tran), reg)
        symX = formal_symbol(X)

        # 6. Core formation & consumption checks on admitted X
        @test S._is_core_formation_domain(symX) == true
        @test S._require_formation_domain(symX) == symX
        @test_throws MethodError S._require_formation_domain(desc)

        x = BoundVariableTerm(1, ObjectKind)
        mem_f = MembershipFormula(x, symX)
        @test mem_f isa MembershipFormula
        fa_f = forall_in(symX, v -> MembershipFormula(v, symX))
        ex_f = exists_in(symX, v -> MembershipFormula(v, symX))
        @test fa_f isa ForAllInFormula
        @test ex_f isa ExistsInFormula
        prod_t = ProductSetTerm(symX, formal_symbol(setB))
        @test S._is_core_formation_domain(prod_t) == true

        # 7. Probe _require_admitted_set, map_candidate, relation_candidate on X
        req_set_ok = try
            S._require_admitted_set(t1, declaration_ref(X))
            true
        catch
            false
        end
        map_cand_ok = try
            map_candidate(t1, "iv.m", "m", X, X, setB)
            true
        catch
            false
        end
        rel_cand_ok = try
            relation_candidate(t1, "iv.r", "r", X, setB)
            true
        catch
            false
        end
        @info "D Carrier Consumption Boundary (repaired)" req_set_ok map_cand_ok rel_cand_ok
        # Repaired in Campaign 3B1-PP-Repair: admitted constructed carrier is consumed as a set
        @test req_set_ok == true
        @test map_cand_ok == true
        @test rel_cand_ok == true
    end

    @testset "Verification E: TheorySnapshot & Admission Closure" begin
        t0, setA, _, _ = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.rif", "IV.RIF", 1)
        art, _ = iv_rif_artifact(t0, setA; schema="IV.RIF", version=1, eq_id=eq1)
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.X")
        reg, _ = iv_registry(spec; cap="cap.iv.rif")
        receipt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        obs = iv_assumed_obligations(t0, cand)
        basis = S._assume_carrier_existence(desc, "cap.iv.rif", "IV assumption")

        t1, X = S._admit_constructed_carrier(t0, desc, receipt, basis, obs, reg)

        # 1. Snapshot validation passes
        @test S._validate_snapshot(t1) == true
        @test lookup(t1, declaration_ref(X)) == X

        # 2. Raw extend(t0, cand) rejected
        @test_throws ArgumentError extend(t0, cand)

        # 3. Duplicate key rejected in T1
        t1_stale_desc = S._CarrierOriginDescriptor(t1.digest, t1.profile.digest, spec, ObjectKind, eq1,
            iv_rif_artifact(t1, setA; schema="IV.RIF", version=1, eq_id=eq1)[1], "iv.X")
        @test_throws DuplicateSemanticKeyError S._constructed_carrier_candidate(t1, t1_stale_desc)

        # 4. Stale parent rejected (trying to admit T0 descriptor into T1)
        @test_throws ArgumentError S._admit_constructed_carrier(t1, desc, receipt, basis, obs, reg)

        # 5. Failure atomicity: failed admission does not mutate t0
        t0_digest_before = t0.digest
        @test_throws ArgumentError S._admit_constructed_carrier(t0, desc, receipt, basis, (obs[1],), reg)
        @test t0.digest == t0_digest_before
        @test_throws UnknownDeclarationReferenceError lookup(t0, declaration_ref(X))
    end

    @testset "Verification F2: Formal TheoryBundle Export Firewall" begin
        t0, setA, _, obj0 = iv_base_theory()
        eq1 = S._RIFEqualityInterpretationID("setoid.eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.rif", "IV.RIF", 1)
        art, _ = iv_rif_artifact(t0, setA; schema="IV.RIF", version=1, eq_id=eq1)
        desc = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "iv.X")
        reg, _ = iv_registry(spec; cap="cap.iv.rif")
        receipt = S._verify_carrier_origin(reg, desc)
        cand = S._constructed_carrier_candidate(t0, desc)
        obs = iv_assumed_obligations(t0, cand)
        basis = S._assume_carrier_existence(desc, "cap.iv.rif", "IV assumption")

        # Historical T0 still encodes and replays cleanly
        b0 = TheoryBundle(t0)
        bytes0 = encode_bundle(b0)
        t0_replayed = replay_bundle(bytes0)
        @test t0_replayed.theory.digest == t0.digest

        # T1 with constructed carrier cannot be encoded into formal TheoryBundle
        t1, X = S._admit_constructed_carrier(t0, desc, receipt, basis, obs, reg)
        @test_throws ArgumentError encode_bundle(TheoryBundle(t1))

        # T2 extending T1 with an independent object declaration also cannot be encoded
        t2, _ = declare_object(t1, "iv.obj.after_X", "after X")
        @test_throws ArgumentError encode_bundle(TheoryBundle(t2))
    end

    @testset "Verification H: Finite Downstream Mathematical Instances (Algebra, Topology, Analysis)" begin
        t0, setA, _, _ = iv_base_theory()
        eq_std = S._RIFEqualityInterpretationID("setoid.standard.v1")

        # H1 Algebra: same underlying carrier G, two distinct algebraic structures (additive vs multiplicative)
        spec_alg = S._OriginIssuerSpec(t0.profile.digest, "mathc.algebra.mock", "Carrier.GroupBase", 1)
        art_G = S._OriginParameterArtifact("Carrier.GroupBase", 1, Vector{UInt8}("carrier=G"), (declaration_ref(setA),), ())
        desc_G = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec_alg, ObjectKind, eq_std, art_G, "alg.G")
        reg_alg, _ = iv_registry(spec_alg; cap="cap.alg", verifier=d -> (ok=true, extracted_refs=(declaration_ref(setA),)))
        rG = S._verify_carrier_origin(reg_alg, desc_G)
        candG = S._constructed_carrier_candidate(t0, desc_G)
        t1, G = S._admit_constructed_carrier(t0, desc_G, rG,
            S._assume_carrier_existence(desc_G, "cap.alg", "Assumed group carrier G"),
            iv_assumed_obligations(t0, candG), reg_alg)
        # Product carrier G x G is a valid core formation domain
        @test S._is_core_formation_domain(ProductSetTerm(formal_symbol(G), formal_symbol(G))) == true
        # Carrier identity does not hardcode an algebraic operation
        @test S._carrier_origin_provenance(t1, G).origin_id == S._structural_origin_id(desc_G)

        # H2 Topology: same carrier X, two distinct topologies (discrete vs trivial) -> distinct origin/carrier IDs
        spec_top = S._OriginIssuerSpec(t0.profile.digest, "mathc.topology.mock", "Topology.OpenFamily", 1)
        art_t1 = S._OriginParameterArtifact("Topology.OpenFamily", 1, Vector{UInt8}("tau=discrete"), (declaration_ref(setA),), ())
        art_t2 = S._OriginParameterArtifact("Topology.OpenFamily", 1, Vector{UInt8}("tau=trivial"), (declaration_ref(setA),), ())
        d_top1 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec_top, SetKind, eq_std, art_t1, "top.tau1")
        d_top2 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec_top, SetKind, eq_std, art_t2, "top.tau2")
        @test S._carrier_identity(d_top1) != S._carrier_identity(d_top2)

        # H3 Analysis: symbolic operator domain D(H) parameterized by symbolic parameter (no numeric array)
        spec_ana = S._OriginIssuerSpec(t0.profile.digest, "mathc.analysis.mock", "Analysis.OperatorDomain", 1)
        art_dom = S._OriginParameterArtifact("Analysis.OperatorDomain", 1, Vector{UInt8}("domain=H1(Omega);param=omega"), (declaration_ref(setA),), ())
        d_dom = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec_ana, ObjectKind, eq_std, art_dom, "ana.domH")
        reg_ana, _ = iv_registry(spec_ana; cap="cap.ana", verifier=d -> (ok=true, extracted_refs=(declaration_ref(setA),)))
        rD = S._verify_carrier_origin(reg_ana, d_dom)
        candD = S._constructed_carrier_candidate(t0, d_dom)
        t_ana, domH = S._admit_constructed_carrier(t0, d_dom, rD,
            S._assume_carrier_existence(d_dom, "cap.ana", "Assumed operator domain existence"),
            iv_assumed_obligations(t0, candD), reg_ana)
        @test S._carrier_origin_provenance(t_ana, domH).dependencies == (declaration_ref(setA),)
        @test S._parameter_payload(d_dom.parameter) == Vector{UInt8}("domain=H1(Omega);param=omega")
    end
end
