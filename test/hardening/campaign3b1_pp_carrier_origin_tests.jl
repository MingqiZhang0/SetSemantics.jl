using Test
using SetSemantics

const S = SetSemantics

function _make_base_theory()
    t0 = TheorySnapshot(SemanticSetCore())
    t1, X = declare_set(t0, "X", "X", ObjectKind,
        Tuple(assume_obligation(t0, set_candidate(t0, "X", "X", ObjectKind), lbl)
              for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")))
    t2, Y = declare_set(t1, "Y", "Y", ObjectKind,
        Tuple(assume_obligation(t1, set_candidate(t1, "Y", "Y", ObjectKind), lbl)
              for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")))
    t3, I = declare_set(t2, "I", "I", ObjectKind,
        Tuple(assume_obligation(t2, set_candidate(t2, "I", "I", ObjectKind), lbl)
              for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")))
    return t3, X, Y, I
end

function _opaque_ref_verifier_for(ref_map::Dict{String,DeclarationRef})
    return function (d::S._CarrierOriginDescriptor)
        text = String(S._parameter_payload(d.parameter))
        extracted = DeclarationRef[]
        for m in eachmatch(r"ref:([A-Za-z0-9_]+)", text)
            key = String(m.captures[1])
            haskey(ref_map, key) || return (ok=false, extracted_refs=())
            push!(extracted, ref_map[key])
        end
        return (ok=true, extracted_refs=Tuple(extracted))
    end
end

function _assumed_setoid_obligations(theory::TheorySnapshot,
        candidate::S._ConstructedCarrierDeclaration)
    return Tuple(assume_obligation(theory, candidate, lbl)
        for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity"))
end

@testset "Campaign 3B1-PP: General Carrier-Origin Production-Path Prototype" begin
    t0, X, Y, I = _make_base_theory()
    refX = declaration_ref(X)
    refY = declaration_ref(Y)
    refI = declaration_ref(I)
    ref_map = Dict("X" => refX, "Y" => refY, "I" => refI)
    core_fd = semantic_digest(SemanticSetCore())
    alt_fd = S._digest_bytes("Test/AltFoundation/v1", UInt8[0x01, 0x02])
    trust_a = S._digest_bytes("Test/TrustProfile/v1", Vector{UInt8}("trust-A"))
    trust_b = S._digest_bytes("Test/TrustProfile/v1", Vector{UInt8}("trust-B"))
    eq_ext = S._RIFEqualityInterpretationID("eq.extensional.v1")
    eq_alt = S._RIFEqualityInterpretationID("eq.quotient.v1")

    spec_v1 = S._OriginIssuerSpec(core_fd, "issuer.SetTheory", "schema.PowerSet", 1)
    spec_v2 = S._OriginIssuerSpec(core_fd, "issuer.SetTheory", "schema.PowerSet", 2)
    spec_alt_issuer = S._OriginIssuerSpec(core_fd, "issuer.AltTheory", "schema.PowerSet", 1)
    spec_alt_found = S._OriginIssuerSpec(alt_fd, "issuer.SetTheory", "schema.PowerSet", 1)
    spec_rif = S._OriginIssuerSpec(core_fd, "issuer.SetTheory", "schema.RIFSupport", 1)
    spec_revoked = S._OriginIssuerSpec(core_fd, "issuer.Revoked", "schema.PowerSet", 1)

    v_opaque = _opaque_ref_verifier_for(ref_map)
    v_reject = _ -> (ok=false, extracted_refs=())

    entries = [
        S._RegisteredIssuerEntry(spec_v1, "cap.powerset.v1", "verifier.1.0", trust_a, v_opaque; active=true),
        S._RegisteredIssuerEntry(spec_v2, "cap.powerset.v2", "verifier.2.0", trust_a, v_reject; active=true),
        S._RegisteredIssuerEntry(spec_alt_issuer, "cap.alt.powerset.v1", "verifier.1.0", trust_b, v_opaque; active=true),
        S._RegisteredIssuerEntry(spec_rif, "cap.rif.support.v1", "verifier.rif.1.0", trust_a, S._rif_payload_verifier; active=true),
        S._RegisteredIssuerEntry(spec_revoked, "cap.powerset.revoked", "verifier.0.9", trust_a, v_opaque; active=false),
    ]
    reg = S._ClosedIssuerRegistry(entries)

    @testset "PP-G01: Full Issuer Identity & Registry Governance" begin
        p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
        p_x_v2 = S._OriginParameterArtifact("schema.PowerSet", 2, Vector{UInt8}("ref:X"), (refX,), ())
        d_v1 = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_x, "PX_1")
        d_v2 = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v2, SetKind, eq_ext, p_x_v2, "PX_2")
        d_alt_issuer = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_alt_issuer, SetKind, eq_ext, p_x, "PX_1")
        d_alt_found = S._CarrierOriginDescriptor(t0.digest, alt_fd, spec_alt_found, SetKind, eq_ext, p_x, "PX_1")
        d_revoked = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_revoked, SetKind, eq_ext, p_x, "PX_rev")

        # Same schema, different issuer -> distinct receipts & trust profiles
        r1 = S._verify_carrier_origin(reg, d_v1)
        r_alt = S._verify_carrier_origin(reg, d_alt_issuer)
        @test r1.trust_profile_digest == trust_a
        @test r_alt.trust_profile_digest == trust_b
        @test r1.digest != r_alt.digest

        # Same issuer & schema, different version -> dispatches to v2 verifier (which rejects)
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_v2)

        # Same schema & version, different foundation -> unregistered -> fails closed
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_alt_found)

        # Revoked/inactive capability -> fails closed
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_revoked)

        # Duplicate issuer spec in registry construction rejected
        @test_throws ArgumentError S._ClosedIssuerRegistry([
            entries[1],
            S._RegisteredIssuerEntry(spec_v1, "cap.hijack", "verifier.evil", trust_b, v_opaque)
        ])

        # Unregistered issuer rejected
        spec_unreg = S._OriginIssuerSpec(core_fd, "issuer.Impostor", "schema.PowerSet", 1)
        d_unreg = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_unreg, SetKind, eq_ext, p_x, "PX_unreg")
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_unreg)
    end

    @testset "PP-G02 & Stage 3: Existence Basis Separation, Obligations & Staged Admission" begin
        p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
        d1 = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_x, "PX")
        r1 = S._verify_carrier_origin(reg, d1)

        # Verification receipt alone does NOT admit or prove existence
        cand = S._constructed_carrier_candidate(t0, d1, "PowerSet(X)")
        @test_throws UnknownDeclarationReferenceError lookup(t0, declaration_ref(cand))

        # Controlled assumed existence basis + setoid obligations -> T0 -> T1
        basis = S._assume_carrier_existence(d1, "cap.powerset.v1",
            "controlled fixture assumption for 3B1-PP prototype")
        obs = _assumed_setoid_obligations(t0, cand)
        t1, admitted = S._admit_constructed_carrier(t0, d1, r1, basis, obs, reg;
            display_name="PowerSet(X)")
        @test admitted == cand
        @test lookup(t1, declaration_ref(admitted)) == admitted
        @test S._validate_snapshot(t1)

        # Verification class MUST remain Assumed (never KernelChecked)
        rep = explain(t1, admitted)
        @test rep.verification === Assumed
        @test any(a -> a.label == "carrier_origin.existence", rep.admission_assumptions)
        @test any(a -> a.label == "setoid.reflexivity", rep.admission_assumptions)
        @test any(a -> a.label == "setoid.symmetry", rep.admission_assumptions)
        @test any(a -> a.label == "setoid.transitivity", rep.admission_assumptions)
        @test refX in rep.statement_references

        prov = S._carrier_origin_provenance(t1, admitted)
        @test prov.provenance === S._FOUNDATION_CONSTRUCTED_CARRIER
        @test prov.existence_basis_class === :ASSUMED_EXISTENCE
        @test prov.verification === Assumed
        @test prov.registry_digest == reg.digest
        @test prov.obligation_labels == ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")

        # Missing or wrong setoid obligations rejected
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d1, r1, basis, obs[1:2], reg)
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d1, r1, basis, (obs[2], obs[1], obs[3]), reg)

        # Wrong capability in existence basis rejected
        wrong_cap_basis = S._assume_carrier_existence(d1, "cap.wrong", "mismatch")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d1, r1, wrong_cap_basis, obs, reg)

        # Stale parent T1 rejected for T0 descriptor
        @test_throws ArgumentError S._admit_constructed_carrier(t1, d1, r1, basis, obs, reg)

        # PP-G06: Unsafe formal TheoryBundle export strictly rejected
        @test_throws ArgumentError encode_bundle(TheoryBundle(t1))
    end

    @testset "PP-G03: Carrier Identity & Equality Interpretation" begin
        p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
        d_ext = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_x, "C1")
        d_alt = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_alt, p_x, "C1")
        d_alt_issuer = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_alt_issuer, SetKind, eq_ext, p_x, "C1")

        # Different equality interpretation -> distinct carrier identity
        @test S._carrier_identity(d_ext) != S._carrier_identity(d_alt)
        # Different construction / issuer of potentially extensionally equal sets -> distinct carrier identity
        @test S._carrier_identity(d_ext) != S._carrier_identity(d_alt_issuer)
    end

    @testset "PP-G04: Deep Immutability & Tamper Detection" begin
        raw = Vector{UInt8}("ref:X")
        p = S._OriginParameterArtifact("schema.PowerSet", 1, raw, (refX,), ())
        # Mutating caller's original buffer has zero effect
        raw[1] = UInt8('Z')
        @test String(S._parameter_payload(p)) == "ref:X"
        # Direct in-process tampering with internal payload buffer is detected
        p.payload[1] = UInt8('Z')
        @test_throws ArgumentError S._parameter_payload(p)
        @test_throws ArgumentError S._parameter_digest(p)

        # Mutating caller's registry input array has zero effect
        entries_copy = copy(entries)
        reg2 = S._ClosedIssuerRegistry(entries_copy)
        empty!(entries_copy)
        @test length(reg2.entries) == length(entries)
    end

    @testset "PP-G05: Parameter Schema & Provenance Consistency" begin
        p_wrong_schema = S._OriginParameterArtifact("schema.Other", 1, Vector{UInt8}("ref:X"), (refX,), ())
        p_wrong_ver = S._OriginParameterArtifact("schema.PowerSet", 2, Vector{UInt8}("ref:X"), (refX,), ())
        p_ok = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())

        @test_throws ArgumentError S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_wrong_schema, "K")
        @test_throws ArgumentError S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_wrong_ver, "K")
        @test_throws ArgumentError S._CarrierOriginDescriptor(t0.digest, alt_fd, spec_v1, SetKind, eq_ext, p_ok, "K")
        @test_throws ArgumentError S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, FormulaKind, eq_ext, p_ok, "K")

        # LOCAL_WITNESS_CARRIER rejected on persistent encode & verify
        d_local = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_ok, "K_loc";
            provenance=S._LOCAL_WITNESS_CARRIER)
        @test_throws ArgumentError S._encode_carrier_origin_descriptor(d_local)
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_local)
        @test_throws ArgumentError S._constructed_carrier_candidate(t0, d_local)
    end

    @testset "Stage 2: RIF Adapter & Hidden Dependency Defense" begin
        # Build a real _RangeIndependentFamilyDescriptor over t0
        body = empty_set(formal_symbol(I))
        rif = S._RangeIndependentFamilyDescriptor(t0.digest, core_fd, refI, ObjectKind,
            body, (), (), eq_ext)
        p_rif = S._rif_parameter_artifact(t0, rif, "schema.RIFSupport", 1)
        @test refI in p_rif.core_refs
        d_rif = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_rif, ObjectKind, eq_ext, p_rif, "U_rif")
        r_rif = S._verify_carrier_origin(reg, d_rif)
        @test refI in r_rif.issuer_extracted_refs

        # Hidden RIF dependency: strip core_refs while keeping RIF payload -> verifier rejects!
        p_rif_hidden = S._OriginParameterArtifact("schema.RIFSupport", 1,
            S._encode_rif_descriptor(rif), (), ())
        d_rif_hidden = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_rif, ObjectKind, eq_ext, p_rif_hidden, "U_rif_hid")
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_rif_hidden)

        # Hidden opaque dependency: payload references ref:Y but dependencies only list refX
        p_hid = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X;ref:Y"), (refX,), ())
        d_hid = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_hid, "PX_hid")
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_hid)
    end

    @testset "Stage 4: Authority Firewall & Failure Atomicity" begin
        p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
        d1 = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_x, "PX_fw")
        r1 = S._verify_carrier_origin(reg, d1)

        # None of these are FormalTerm or core formation domains
        @test !(d1 isa FormalTerm)
        @test !(d1 isa AbstractDeclaration)
        @test !(p_x isa FormalTerm)
        @test !(r1 isa FormalTerm)
        @test_throws MethodError S._is_core_formation_domain(d1)
        @test_throws MethodError S._is_core_formation_domain(p_x)
        @test_throws MethodError S._is_core_formation_domain(r1)

        # Raw descriptor without receipt/basis rejected
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d1, nothing, nothing, (), reg)
    end

    @testset "Stage 5: Canonical TLV Codec & Replay" begin
        p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
        d1 = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_v1, SetKind, eq_ext, p_x, "PX_wire")
        wire = S._encode_carrier_origin_descriptor(d1)
        d1_dec = S._parse_carrier_origin_descriptor(wire)
        @test d1_dec == d1
        @test S._encode_carrier_origin_descriptor(d1_dec) == wire
        @test S._structural_origin_id(d1_dec) == S._structural_origin_id(d1)
        @test S._carrier_identity(d1_dec) == S._carrier_identity(d1)

        # Negative codec tests
        @test_throws PortableArtifactParseError S._parse_carrier_origin_descriptor(vcat(wire, UInt8[0x00]))
        @test_throws PortableArtifactParseError S._parse_carrier_origin_descriptor(wire[1:end-5])
        @test_throws PortableArtifactLimitError S._parse_carrier_origin_descriptor(wire; limits=ReplayLimits(max_bytes=16))

        # Replay into fresh T0 produces identical TheorySnapshot digest
        cand = S._constructed_carrier_candidate(t0, d1, "PX_wire")
        basis = S._assume_carrier_existence(d1, "cap.powerset.v1", "replay test")
        obs = _assumed_setoid_obligations(t0, cand)
        t1_orig, _ = S._admit_constructed_carrier(t0, d1, S._verify_carrier_origin(reg, d1), basis, obs, reg)
        t1_rep, _ = S._replay_constructed_carrier(t0, wire, basis, obs, reg)
        @test t1_rep.digest == t1_orig.digest

        # Replay with empty registry fails closed
        empty_reg = S._ClosedIssuerRegistry(S._RegisteredIssuerEntry[])
        @test_throws ArgumentError S._replay_constructed_carrier(t0, wire, basis, obs, empty_reg)
    end

    @testset "Stage 6: Downstream Mathematical Library Boundary Cases (A-G)" begin
        # Case A: Group (G, *) shares carrier G with G x G core product; no new P origin for G x G
        prod_XX = product_set(formal_symbol(X), formal_symbol(X))
        @test S._is_core_formation_domain(prod_XX)

        # Cases B-G: Quotient G/N, Topology P(X), Function space Y^X, L2, Operator Domain, Floquet R/(hbar*omega*Z)
        for (schema_name, key_name, payload_str, deps) in (
            ("schema.Quotient", "G_mod_N", "ref:X;rel=normal_subgroup", (refX,)),
            ("schema.PowerSet", "Pow_X", "ref:X;topology_ambient", (refX,)),
            ("schema.FunctionSpace", "Y_pow_X", "ref:X;ref:Y", (refX, refY)),
            ("schema.L2Space", "L2_Omega_mu", "ref:X;measurable;sq_int;ae_eq", (refX,)),
            ("schema.OperatorDomain", "Dom_H", "ref:X;subset_inclusion", (refX,)),
            ("schema.FloquetQuasiEnergy", "R_mod_hbar_omega_Z", "ref:X;exact_quotient=hbar*omega*Z", (refX,)),
        )
            spec_case = S._OriginIssuerSpec(core_fd, "issuer.FutureMathLib", schema_name, 1)
            param_case = S._OriginParameterArtifact(schema_name, 1, Vector{UInt8}(payload_str), deps, ())
            desc_case = S._CarrierOriginDescriptor(t0.digest, core_fd, spec_case, ObjectKind, eq_alt, param_case, key_name)
            wire_case = S._encode_carrier_origin_descriptor(desc_case)
            @test S._parse_carrier_origin_descriptor(wire_case) == desc_case
            @test all(d -> d in desc_case.dependencies, deps)
        end
    end
end
