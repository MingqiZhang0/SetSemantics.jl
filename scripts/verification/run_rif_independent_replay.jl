# Campaign 3B1-RP — Independent Fresh-Process Replay Probe (RIR-REPLAY-01..04)
#
# Usage:
#   Process A (producer): julia --project=. --startup-file=no scripts/verification/run_rif_independent_replay.jl produce <bytes_path>
#   Process B (consumer): julia --project=. --startup-file=no scripts/verification/run_rif_independent_replay.jl consume <bytes_path> <expected_digest>
#   Orchestrator (default): spawns fresh Process A and fresh Process B via Base.julia_cmd().

using SetSemantics
using Test

const SS = SetSemantics

function build_replay_state()
    t0 = TheorySnapshot()
    t1, I_decl = declare_object(t0, "iv.replay.I", "I")
    t2, A_decl = declare_object(t1, "iv.replay.A", "A")
    I_ref = declaration_ref(I_decl)
    eq_id = SS._RIFEqualityInterpretationID("iv.replay.eq.v1")
    state = SS._RIFValidationState(
        theory_digest(t2),
        semantic_digest(foundation(t2)),
        I_ref,
        ("iv.replay.eq.v1",),
        (),
    )
    return (; t2, I_ref, eq_id, state)
end

if isempty(ARGS)
    tmp = mktempdir()
    bytes_path = joinpath(tmp, "rif_descriptor.bin")
    julia_exe = first(Base.julia_cmd().exec)
    proj = Base.active_project()

    out_a = read(`$julia_exe --project=$proj --startup-file=no $(@__FILE__) produce $bytes_path`, String)
    digest_a = strip(out_a)
    println("PROCESS_A_DIGEST=", digest_a)

    run(`$julia_exe --project=$proj --startup-file=no $(@__FILE__) consume $bytes_path $digest_a`)
    rm(tmp; recursive=true, force=true)
elseif ARGS[1] == "produce"
    bytes_path = ARGS[2]
    fx = build_replay_state()
    bv0 = BoundVariableTerm(0, ObjectKind)
    I_term = DeclaredConstantTerm("iv.replay.I", SetKind)
    A_term = DeclaredConstantTerm("iv.replay.A", SetKind)
    s_bv0 = singleton_set(I_term, bv0; context=FormationContext((membership_formula(bv0, I_term),)))
    body = union_set(I_term, s_bv0, A_term)
    desc = SS._RangeIndependentFamilyDescriptor(
        fx.state.parent_digest, fx.state.foundation_digest,
        fx.I_ref, ObjectKind, body, (), (), fx.eq_id)
    bytes = SS._encode_rif_descriptor(desc)
    write(bytes_path, bytes)
    println(SS._rif_descriptor_digest(desc).hex)
elseif ARGS[1] == "consume"
    bytes_path = ARGS[2]
    expected_digest = ARGS[3]
    bytes = read(bytes_path)
    parsed = SS._parse_rif_descriptor(bytes)

    @testset "Independent Fresh-Process Replay (Process B)" begin
        # RIR-REPLAY-01 & RIR-REPLAY-02: Identical digest & byte-exact re-encode
        @test SS._rif_descriptor_digest(parsed).hex == expected_digest
        @test SS._encode_rif_descriptor(parsed) == bytes
        fx = build_replay_state()
        @test Set(parsed.dependencies) == Set(("iv.replay.A", "iv.replay.I", fx.I_ref.semantic_id))
        @test parsed.equality_interpretation.id == "iv.replay.eq.v1"

        # RIR-REPLAY-03: Without externally supplied matching state, validation MUST fail
        empty_state = SS._RIFValidationState(
            theory_digest(TheorySnapshot()),
            semantic_digest(foundation(TheorySnapshot())),
            DeclarationRef("iv.wrong", SS._digest_bytes("wrong", UInt8[0])),
            (),
            (),
        )
        @test_throws ArgumentError SS._validate_rif_descriptor(parsed, empty_state)

        # With independently supplied matching state, validation succeeds
        @test SS._validate_rif_descriptor(parsed, fx.state; index_kind=ObjectKind) === true
    end
    println("PROCESS_B_REPLAY_OK=true")
else
    error("Unknown mode: $(ARGS[1])")
end
