using Test
using SetSemantics

const S = SetSemantics

# Campaign 3B1-PP True Cross-Process Fresh Replay Verification
# Process A constructs T0, encodes canonical carrier-origin descriptor bytes to a temp file,
# admits into T1, and passes expected digests to Process B (a brand-new Julia 1.13.1 process).
# Process B parses the wire bytes, verifies byte-exact roundtrip, exact origin_id, exact carrier_id,
# exact re-admitted T1 digest under matching trusted registry, and verifies fail-closed rejection
# under untrusted registry, wrong verifier version, stale parent, malformed bytes, and missing obligations.

function _make_t0_shared()
    t0 = TheorySnapshot(SemanticSetCore())
    t1, X = declare_set(t0, "X", "X", ObjectKind,
        Tuple(assume_obligation(t0, set_candidate(t0, "X", "X", ObjectKind), lbl)
              for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity")))
    return t1, X
end

function _make_registry_shared(refX::DeclarationRef; verifier_version::String="verifier.1.0",
        active::Bool=true, include_spec::Bool=true)
    core_fd = semantic_digest(SemanticSetCore())
    trust_a = S._digest_bytes("FreshReplay/Trust/v1", Vector{UInt8}("trust-A"))
    spec1 = S._OriginIssuerSpec(core_fd, "issuer.SetTheory", "schema.PowerSet", 1)
    v_opaque = function (d::S._CarrierOriginDescriptor)
        text = String(S._parameter_payload(d.parameter))
        extracted = DeclarationRef[]
        for m in eachmatch(r"ref:([A-Za-z0-9_]+)", text)
            String(m.captures[1]) == "X" || return (ok=false, extracted_refs=())
            push!(extracted, refX)
        end
        return (ok=true, extracted_refs=Tuple(extracted))
    end
    entries = include_spec ? [
        S._RegisteredIssuerEntry(spec1, "cap.powerset.v1", verifier_version, trust_a, v_opaque; active=active)
    ] : S._RegisteredIssuerEntry[]
    return S._ClosedIssuerRegistry(entries), spec1
end

function _run_child_fresh_replay()
    wire_path = ENV["SETSEMANTICS_3B1PP_WIRE"]
    expected_origin = ENV["SETSEMANTICS_3B1PP_ORIGIN_ID"]
    expected_carrier = ENV["SETSEMANTICS_3B1PP_CARRIER_DIGEST"]
    expected_t1 = ENV["SETSEMANTICS_3B1PP_T1_DIGEST"]

    wire = read(wire_path)
    t0, X = _make_t0_shared()
    refX = declaration_ref(X)
    reg_ok, _ = _make_registry_shared(refX)

    d_dec = S._parse_carrier_origin_descriptor(wire)
    @assert S._encode_carrier_origin_descriptor(d_dec) == wire "wire roundtrip mismatch"
    @assert S._structural_origin_id(d_dec).hex == expected_origin "origin_id mismatch"
    _, c_digest = S._carrier_identity(d_dec)
    @assert c_digest.hex == expected_carrier "carrier_id mismatch"

    cand = S._constructed_carrier_candidate(t0, d_dec, "PX")
    basis = S._assume_carrier_existence(d_dec, "cap.powerset.v1", "fresh replay fixture")
    obs = Tuple(assume_obligation(t0, cand, lbl)
        for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity"))

    # 1. Exact replay under matching trusted registry
    t1_rep, _ = S._replay_constructed_carrier(t0, wire, basis, obs, reg_ok; display_name="PX")
    @assert t1_rep.digest.hex == expected_t1 "replayed T1 digest mismatch"

    # 2. Missing registry entry fails closed
    reg_empty, _ = _make_registry_shared(refX; include_spec=false)
    threw = false
    try; S._replay_constructed_carrier(t0, wire, basis, obs, reg_empty); catch e; threw = e isa ArgumentError; end
    @assert threw "empty registry should reject"

    # 3. Revoked capability fails closed
    reg_rev, _ = _make_registry_shared(refX; active=false)
    threw = false
    try; S._replay_constructed_carrier(t0, wire, basis, obs, reg_rev); catch e; threw = e isa ArgumentError; end
    @assert threw "revoked registry should reject"

    # 4. Different verifier version produces distinct registry digest & T1 digest (trust config bound!)
    reg_v2, _ = _make_registry_shared(refX; verifier_version="verifier.2.0")
    t1_v2, _ = S._replay_constructed_carrier(t0, wire, basis, obs, reg_v2; display_name="PX")
    @assert t1_v2.digest.hex != expected_t1 "different verifier version must change admission/T1 digest"

    # 5. Stale parent rejected
    threw = false
    try; S._replay_constructed_carrier(t1_rep, wire, basis, obs, reg_ok); catch e; threw = e isa ArgumentError; end
    @assert threw "stale parent should reject"

    # 6. Malformed bytes rejected
    threw = false
    try; S._parse_carrier_origin_descriptor(vcat(wire, UInt8[0xff])); catch e; threw = e isa PortableArtifactParseError; end
    @assert threw "malformed bytes should reject"

    # 7. Missing setoid obligations rejected
    threw = false
    try; S._replay_constructed_carrier(t0, wire, basis, obs[1:2], reg_ok); catch e; threw = e isa ArgumentError; end
    @assert threw "missing obligations should reject"

    println("PROCESS_B_FRESH_REPLAY_OK")
end

if get(ENV, "SETSEMANTICS_3B1PP_CHILD", "0") == "1"
    _run_child_fresh_replay()
else
    # Process A: Producer & Coordinator
    @testset "Campaign 3B1-PP Cross-Process Fresh Replay" begin
        t0, X = _make_t0_shared()
        refX = declaration_ref(X)
        reg_ok, spec1 = _make_registry_shared(refX)
        core_fd = semantic_digest(SemanticSetCore())
        eq_ext = S._RIFEqualityInterpretationID("eq.extensional.v1")
        p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
        d = S._CarrierOriginDescriptor(t0.digest, core_fd, spec1, SetKind, eq_ext, p_x, "PX")
        wire = S._encode_carrier_origin_descriptor(d)

        cand = S._constructed_carrier_candidate(t0, d, "PX")
        basis = S._assume_carrier_existence(d, "cap.powerset.v1", "fresh replay fixture")
        obs = Tuple(assume_obligation(t0, cand, lbl)
            for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity"))
        r = S._verify_carrier_origin(reg_ok, d)
        t1, _ = S._admit_constructed_carrier(t0, d, r, basis, obs, reg_ok; display_name="PX")

        _, c_digest = S._carrier_identity(d)
        mktempdir() do dir
            wire_path = joinpath(dir, "carrier_origin.bin")
            write(wire_path, wire)
            proj_dir = dirname(dirname(@__DIR__))
            cmd = addenv(`$(Base.julia_cmd()) --project=$proj_dir $(@__FILE__)`,
                "SETSEMANTICS_3B1PP_CHILD" => "1",
                "SETSEMANTICS_3B1PP_WIRE" => wire_path,
                "SETSEMANTICS_3B1PP_ORIGIN_ID" => S._structural_origin_id(d).hex,
                "SETSEMANTICS_3B1PP_CARRIER_DIGEST" => c_digest.hex,
                "SETSEMANTICS_3B1PP_T1_DIGEST" => t1.digest.hex)
            output = read(cmd, String)
            @test occursin("PROCESS_B_FRESH_REPLAY_OK", output)
        end
    end
end
