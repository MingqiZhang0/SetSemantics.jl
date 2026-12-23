using Test
using SetSemantics

const S = SetSemantics

# Campaign 3B1-PP Negative-Input Contract Tests (10 adversarial input fixtures)
# Governance note (IV-3B1PP-03): Originally labeled "mutations", these 10 cases
# exercise adversarial / negative inputs against unmodified production code.
# Real isolated production source-code mutations live in:
#   scripts/verification/run_pp_real_mutations.jl

struct MutantResult
    id::String
    description::String
    status::Symbol # :KILLED, :SURVIVED, :EQUIVALENT, :INVALID, :UNREACHABLE, :INFRASTRUCTURE_FAILURE
    detail::String
end

function run_3b1pp_mutations()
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

    refX, refY, refI = declaration_ref(X), declaration_ref(Y), declaration_ref(I)
    ref_map = Dict("X" => refX, "Y" => refY, "I" => refI)
    core_fd = semantic_digest(SemanticSetCore())
    trust_a = S._digest_bytes("Mut/Trust/v1", Vector{UInt8}("A"))
    eq_ext = S._RIFEqualityInterpretationID("eq.extensional.v1")

    spec1 = S._OriginIssuerSpec(core_fd, "issuer.SetTheory", "schema.PowerSet", 1)
    spec_rif = S._OriginIssuerSpec(core_fd, "issuer.SetTheory", "schema.RIFSupport", 1)

    v_opaque = function (d::S._CarrierOriginDescriptor)
        text = String(S._parameter_payload(d.parameter))
        extracted = DeclarationRef[]
        for m in eachmatch(r"ref:([A-Za-z0-9_]+)", text)
            key = String(m.captures[1])
            haskey(ref_map, key) || return (ok=false, extracted_refs=())
            push!(extracted, ref_map[key])
        end
        return (ok=true, extracted_refs=Tuple(extracted))
    end

    reg = S._ClosedIssuerRegistry([
        S._RegisteredIssuerEntry(spec1, "cap.powerset.v1", "v1.0", trust_a, v_opaque),
        S._RegisteredIssuerEntry(spec_rif, "cap.rif.v1", "v1.0", trust_a, S._rif_payload_verifier),
    ])

    p_x = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), (refX,), ())
    d_ok = S._CarrierOriginDescriptor(t3.digest, core_fd, spec1, SetKind, eq_ext, p_x, "PX")
    r_ok = S._verify_carrier_origin(reg, d_ok)
    cand_ok = S._constructed_carrier_candidate(t3, d_ok, "PX")
    basis_ok = S._assume_carrier_existence(d_ok, "cap.powerset.v1", "fixture")
    obs_ok = Tuple(assume_obligation(t3, cand_ok, lbl)
        for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity"))

    results = MutantResult[]

    function check_killed(id, desc, f)
        try
            f()
            push!(results, MutantResult(id, desc, :SURVIVED, "unexpectedly succeeded"))
        catch err
            if err isa ArgumentError || err isa PortableArtifactParseError ||
               err isa UnknownDeclarationReferenceError || err isa DuplicateSemanticKeyError ||
               err isa MethodError
                push!(results, MutantResult(id, desc, :KILLED, sprint(showerror, err)))
            else
                push!(results, MutantResult(id, desc, :INFRASTRUCTURE_FAILURE, sprint(showerror, err)))
            end
        end
    end

    # M1: Schema-only issuer dispatch (wrong issuer_id with same schema)
    check_killed("M01", "Schema-only issuer lookup (impostor issuer same schema)", () -> begin
        spec_imp = S._OriginIssuerSpec(core_fd, "issuer.Impostor", "schema.PowerSet", 1)
        d_imp = S._CarrierOriginDescriptor(t3.digest, core_fd, spec_imp, SetKind, eq_ext, p_x, "PX_imp")
        S._verify_carrier_origin(reg, d_imp)
    end)

    # M2: Skip mathematical existence basis (mismatched capability)
    check_killed("M02", "Skip/mismatch mathematical existence basis", () -> begin
        bad_basis = S._assume_carrier_existence(d_ok, "cap.wrong.v1", "wrong")
        S._admit_constructed_carrier(t3, d_ok, r_ok, bad_basis, obs_ok, reg)
    end)

    # M3: Skip setoid obligations
    check_killed("M03", "Skip per-carrier setoid obligations", () -> begin
        S._admit_constructed_carrier(t3, d_ok, r_ok, basis_ok, (), reg)
    end)

    # M4: Skip core dependency recomputation (RIF hidden dependency)
    check_killed("M04", "Skip RIF core dependency recomputation", () -> begin
        body = empty_set(formal_symbol(I))
        rif = S._RangeIndependentFamilyDescriptor(t3.digest, core_fd, refI, ObjectKind, body, (), (), eq_ext)
        p_hid = S._OriginParameterArtifact("schema.RIFSupport", 1, S._encode_rif_descriptor(rif), (), ())
        d_hid = S._CarrierOriginDescriptor(t3.digest, core_fd, spec_rif, ObjectKind, eq_ext, p_hid, "U_hid")
        S._verify_carrier_origin(reg, d_hid)
    end)

    # M5: Skip issuer dependency verification (opaque hidden ref:Y)
    check_killed("M05", "Skip opaque issuer dependency verification", () -> begin
        p_hid = S._OriginParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X;ref:Y"), (refX,), ())
        d_hid = S._CarrierOriginDescriptor(t3.digest, core_fd, spec1, SetKind, eq_ext, p_hid, "PX_hid")
        S._verify_carrier_origin(reg, d_hid)
    end)

    # M6: Accept forged/mismatched receipt
    check_killed("M06", "Accept receipt from different descriptor", () -> begin
        d_other = S._CarrierOriginDescriptor(t3.digest, core_fd, spec1, SetKind, eq_ext, p_x, "PX_other")
        cand_other = S._constructed_carrier_candidate(t3, d_other, "PX_other")
        basis_other = S._assume_carrier_existence(d_other, "cap.powerset.v1", "fixture")
        obs_other = Tuple(assume_obligation(t3, cand_other, lbl)
            for lbl in ("setoid.reflexivity", "setoid.symmetry", "setoid.transitivity"))
        S._admit_constructed_carrier(t3, d_other, r_ok, basis_other, obs_other, reg)
    end)

    # M7: Skip parent/foundation check (stale parent T4)
    check_killed("M07", "Skip parent theory digest check (stale parent)", () -> begin
        t4, _ = S._admit_constructed_carrier(t3, d_ok, r_ok, basis_ok, obs_ok, reg)
        S._admit_constructed_carrier(t4, d_ok, r_ok, basis_ok, obs_ok, reg)
    end)

    # M8: Allow raw origin descriptor as core formation domain
    check_killed("M08", "Allow raw origin descriptor as core formation domain", () -> begin
        S._require_formation_domain(d_ok)
    end)

    # M9: Allow unverified replay without registered issuer
    check_killed("M09", "Allow replay without registered issuer", () -> begin
        wire = S._encode_carrier_origin_descriptor(d_ok)
        empty_reg = S._ClosedIssuerRegistry(S._RegisteredIssuerEntry[])
        S._replay_constructed_carrier(t3, wire, basis_ok, obs_ok, empty_reg)
    end)

    # M10: Allow unsafe formal TheoryBundle export losing origin provenance
    check_killed("M10", "Allow unsafe formal TheoryBundle export of constructed carrier", () -> begin
        t4, _ = S._admit_constructed_carrier(t3, d_ok, r_ok, basis_ok, obs_ok, reg)
        encode_bundle(TheoryBundle(t4))
    end)

    return results
end

@testset "Campaign 3B1-PP Mutation Suite (10 Contract Mutants)" begin
    results = run_3b1pp_mutations()
    killed = count(r -> r.status === :KILLED, results)
    for r in results
        println("$(r.id) [$(r.status)] $(r.description) -> $(r.detail)")
        @test r.status === :KILLED
    end
    println("Summary: $killed/$(length(results)) KILLED")
end
