# Campaign 3B1-F Closure: Genuine Cross-Process Fresh Replay Verification
# Process A constructs T0, RIF, guarded carrier, exports canonical bytes + digests.
# Process B (fresh Julia process) reconstructs T0, parses artifact, re-verifies,
# checks exact digests, and verifies negative scenarios.

using Serialization
using Test
using SetSemantics

const SS = SetSemantics

function build_t0()
    t0 = TheorySnapshot()
    for (k, n) in (("fp_I", "I"), ("fp_C", "C"))
        c = set_candidate(t0, k, n, ObjectKind)
        obs = Tuple(assume_obligation(t0, c, l) for (l, _) in required_obligations(t0, c))
        t0, _ = admit_mathematical(t0, c, obs)
    end
    return t0
end

if get(ENV, "SETSEMANTICS_F_REPLAY_ROLE", "A") == "A"
    println("=== Process A (PID=$(getpid())): Constructing & Exporting ===")
    t0 = build_t0()
    entries = theory_entries(t0)
    decl_I = entries[1].declaration
    decl_C = entries[2].declaration
    provider = SS._default_set_theory_provider(t0.profile.digest)
    rif = SS._RangeIndependentFamilyDescriptor(
        t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
        formal_symbol(decl_C), (), (), SS._EQ_FOUNDATION_EXTENSIONAL)
    guard_q = ImpliesFormula(BottomFormula(), BottomFormula())
    res = SS._admit_foundation_family_support(
        t0, rif, provider.capabilities, provider.issuers,
        "settheory.functional_family_support.guarded.v1", "fp_guarded_U";
        display_name="U_fp", guard=guard_q)
    art = SS._export_foundation_replay_artifact(res, rif)

    tmpfile = tempname() * ".bin"
    payload = (
        schema=art.schema,
        version=art.version,
        parent_digest_hex=art.parent_digest.hex,
        foundation_digest_hex=art.foundation_digest.hex,
        capability_id=art.capability_id,
        declaration_key=art.declaration_key,
        display_name=art.display_name,
        element_kind=art.element_kind,
        encoded_rif=art.encoded_rif,
        has_guard=art.has_guard,
        encoded_guard=art.encoded_guard,
        encoded_origin_descriptor=art.encoded_origin_descriptor,
        expected_carrier_hex=art.expected_carrier_digest.hex,
        expected_cert_hex=art.expected_certificate_digest.hex,
        expected_fwd_hex=art.expected_forward_digest.hex,
        expected_bwd_hex=art.expected_backward_digest.hex,
        expected_cov_hex=semantic_digest(res.coverage_theorem).hex,
    )
    serialize(tmpfile, payload)
    println("Process A exported artifact to $tmpfile")
    println("  carrier_digest = $(payload.expected_carrier_hex)")
    println("  cert_digest    = $(payload.expected_cert_hex)")

    repo_root = normpath(joinpath(@__DIR__, "..", ".."))
    cmd = addenv(`$(Base.julia_cmd()) --project=$repo_root $(@__FILE__)`,
        "SETSEMANTICS_F_REPLAY_ROLE" => "B",
        "SETSEMANTICS_F_REPLAY_FILE" => tmpfile)
    try
        run(cmd)
    finally
        isfile(tmpfile) && rm(tmpfile; force=true)
    end
else
    println("=== Process B (PID=$(getpid())): Fresh-Process Replay & Negative Checks ===")
    tmpfile = ENV["SETSEMANTICS_F_REPLAY_FILE"]
    p = deserialize(tmpfile)
    t0 = build_t0()
    provider = SS._default_set_theory_provider(t0.profile.digest)

    art = SS._FoundationReplayArtifact(
        p.schema, p.version,
        SemanticDigest(p.parent_digest_hex),
        SemanticDigest(p.foundation_digest_hex),
        p.capability_id, p.declaration_key, p.display_name, p.element_kind,
        p.encoded_rif, p.has_guard, p.encoded_guard, p.encoded_origin_descriptor,
        SemanticDigest(p.expected_carrier_hex),
        SemanticDigest(p.expected_cert_hex),
        SemanticDigest(p.expected_fwd_hex),
        SemanticDigest(p.expected_bwd_hex))

    @testset "Fresh-Process F Replay (Process B)" begin
        replayed = SS._replay_foundation_family_support(
            t0, art, provider.capabilities, provider.issuers)
        @test semantic_digest(replayed.carrier).hex == p.expected_carrier_hex
        @test replayed.certificate.digest.hex == p.expected_cert_hex
        @test semantic_digest(replayed.forward_axiom).hex == p.expected_fwd_hex
        @test semantic_digest(replayed.backward_axiom).hex == p.expected_bwd_hex
        @test semantic_digest(replayed.coverage_theorem).hex == p.expected_cov_hex

        # Negative 1: Changed guard rejected
        @test_throws ArgumentError SS._replay_foundation_family_support(
            t0, art, provider.capabilities, provider.issuers; guard=BottomFormula())
        # Negative 2: Unguarded replay of guarded artifact rejected
        @test_throws ArgumentError SS._replay_foundation_family_support(
            t0, art, provider.capabilities, provider.issuers; guard=nothing)
        # Negative 3: Wrong parent theory rejected
        c_extra = set_candidate(t0, "fp_extra", "Extra", ObjectKind)
        obs_extra = Tuple(assume_obligation(t0, c_extra, l) for (l, _) in required_obligations(t0, c_extra))
        t_other, _ = admit_mathematical(t0, c_extra, obs_extra)
        @test_throws ArgumentError SS._replay_foundation_family_support(
            t_other, art, provider.capabilities, provider.issuers)
        # Negative 4: Formal TheoryBundle STILL rejects constructed carrier
        @test_throws ArgumentError encode_bundle(TheoryBundle(replayed.theory))
    end
    println("Process B fresh-process replay PASSED!")
end
