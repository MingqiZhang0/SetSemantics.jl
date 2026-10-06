# Campaign 3B1-RP production prototype (Part 22/57): fresh-process replay probe for
# the internal range-independent family descriptor (src/formal/range_independent_families.jl).
#
# Process A (--write <dir>): builds a four-descriptor battery entirely through package
# APIs, encodes each descriptor, writes <dir>/<name>.bin, and prints one identity line
# per descriptor:
#   3B1-RP REPLAY IDENTITY <name> <sha256-wire-hex> <descriptor-digest-hex> <manifest-csv>
#
# Process B (--read <dir>, spawned by the parent as a fresh Base.julia_cmd() child):
# rebuilds every fixture (snapshot, declarations, validation state) independently
# through the same public construction path — nothing is recovered from the wire bytes
# beyond the descriptor syntax itself (RIR-REPLAY-03: registries/state are supplied
# out-of-band, never from the bytes) — then decodes, revalidates, re-encodes, and
# requires byte-exact re-encode, digest equality, and manifest equality before printing
# the same identity lines. It also asserts that tampered artifacts (trailing bytes, a
# flipped byte in the trailing dependency-manifest field) reject at decode/revalidation.
#
# --selftest (also the no-args default): process A into a mktempdir, spawn process B,
# require child exit 0 and exact equality of the two identity-line sets, then print
#   CAMPAIGN3B1-RP FRESH-PROCESS REPLAY PASS
# Any mismatch or failure exits nonzero with a CAMPAIGN3B1-RP FRESH-PROCESS REPLAY FAIL
# message.
#
# Battery:
#   1. constant-family         body mentions no bound variable (union over admitted sets)
#   2. index-dependent-family  body mentions BoundVariableTerm(0, ObjectKind) (singleton)
#   3. qualified-family        one membership requirement over BV0
#   4. empty-manifest-family   body/requirements contribute no declaration dependencies;
#                              the derived manifest still always retains the index carrier
#                              (_rif_derived_dependencies pushes index_carrier.semantic_id
#                              unconditionally), so "empty" means carrier-only here.

using SetSemantics, SHA

const SS = SetSemantics
const PROBE_ROOT = dirname(dirname(dirname(abspath(@__FILE__))))
const INDEX_KEY = "rif.replay.I"
const CONSTANT_KEY = "rif.replay.A"
const EQUALITY_INTERPRETATION = "rif.replay.equality.v1"
const DESCRIPTOR_NAMES = ("constant-family", "index-dependent-family",
    "qualified-family", "empty-manifest-family")

"""Build the full fixture set from scratch through package APIs only.

Deterministic across processes: declaration semantic ids and theory/foundation
digests are content-derived, so two fresh Julia sessions running this function
produce byte-identical descriptor encodings. The replay probe itself enforces
that claim — a session-nondeterministic identity would fail validation in
process B and break the parent's identity-line comparison.
"""
function _build_fixtures()
    root = TheorySnapshot()
    index_candidate = set_candidate(root, INDEX_KEY, "I", ObjectKind)
    theory_i, index_declaration = declare_set(root, INDEX_KEY, "I", ObjectKind,
        Tuple(assume_obligation(root, index_candidate, label) for
            (label, _) in required_obligations(root, index_candidate)))
    constant_candidate = set_candidate(theory_i, CONSTANT_KEY, "A", ObjectKind)
    theory, constant_declaration = declare_set(theory_i, CONSTANT_KEY, "A", ObjectKind,
        Tuple(assume_obligation(theory_i, constant_candidate, label) for
            (label, _) in required_obligations(theory_i, constant_candidate)))

    index_set = formal_symbol(index_declaration)
    constant_set = formal_symbol(constant_declaration)
    carrier = declaration_ref(index_declaration)
    parent = theory_digest(theory)
    foundation = SemanticSetCore().digest
    equality = SS._RIFEqualityInterpretationID(EQUALITY_INTERPRETATION)

    index = BoundVariableTerm(0, ObjectKind)
    membership = membership_formula(index, index_set)
    index_context = FormationContext(membership)
    respectfulness = (carrier.semantic_id,)

    descriptors = (
        SS._RangeIndependentFamilyDescriptor(parent, foundation, carrier, ObjectKind,
            union_set(index_set, constant_set, empty_set(index_set)),
            (), respectfulness, equality),
        SS._RangeIndependentFamilyDescriptor(parent, foundation, carrier, ObjectKind,
            singleton_set(index_set, index; context=index_context),
            (), respectfulness, equality),
        SS._RangeIndependentFamilyDescriptor(parent, foundation, carrier, ObjectKind,
            empty_set(index_set),
            (membership,), respectfulness, equality),
        SS._RangeIndependentFamilyDescriptor(parent, foundation, carrier, ObjectKind,
            empty_set(ParameterTerm("rif.replay.probe.U", SetKind)),
            (), (), equality),
    )
    state = SS._RIFValidationState(parent, foundation, carrier,
        (EQUALITY_INTERPRETATION,), respectfulness)
    return (; descriptors, state)
end

function _identity_line(name::AbstractString, wire::Vector{UInt8},
        descriptor::SS._RangeIndependentFamilyDescriptor)
    return string("3B1-RP REPLAY IDENTITY ", name, " ",
        bytes2hex(sha256(wire)), " ",
        SS._rif_descriptor_digest(descriptor).hex, " ",
        join(descriptor.dependencies, ","))
end

function _write_phase(dir::AbstractString)
    mkpath(dir)
    fixtures = _build_fixtures()
    lines = String[]
    for (name, descriptor) in zip(DESCRIPTOR_NAMES, fixtures.descriptors)
        wire = SS._encode_rif_descriptor(descriptor)
        write(joinpath(dir, string(name, ".bin")), wire)
        line = _identity_line(name, wire, descriptor)
        println(line)
        push!(lines, line)
    end
    return lines
end

"""Whether `thunk()` runs without throwing; used to assert tamper rejection."""
_accepted(thunk::Function) = try
    thunk()
    true
catch
    false
end

function _tamper_negative(dir::AbstractString)
    source = read(joinpath(dir, "constant-family.bin"))
    trailing = vcat(source, UInt8[0x00])
    _accepted(() -> SS._parse_rif_descriptor(trailing)) && error(
        "tamper negative failed: descriptor with trailing bytes decoded cleanly")
    flipped = copy(source)
    flipped[end] = flipped[end] ⊻ 0xff
    _accepted(() -> begin
        descriptor = SS._parse_rif_descriptor(flipped)
        SS._validate_rif_descriptor(descriptor, _build_fixtures().state;
            index_kind=ObjectKind)
    end) && error(
        "tamper negative failed: descriptor with a flipped manifest byte survived decode and revalidation")
    println("3B1-RP REPLAY NEGATIVE tampered-artifacts-rejected")
    return nothing
end

function _read_phase(dir::AbstractString)
    # Independent rebuild in this fresh process: no Julia session state, registry,
    # or validation state crosses over from process A (RIR-REPLAY-03).
    fixtures = _build_fixtures()
    lines = String[]
    for (name, expected) in zip(DESCRIPTOR_NAMES, fixtures.descriptors)
        path = joinpath(dir, string(name, ".bin"))
        isfile(path) || error("missing descriptor artifact: $path")
        wire = read(path)
        decoded = SS._parse_rif_descriptor(wire)
        SS._validate_rif_descriptor(decoded, fixtures.state; index_kind=ObjectKind) ||
            error("descriptor revalidation did not hold for $name")
        reencoded = SS._encode_rif_descriptor(decoded)
        reencoded == wire || error("byte-exact re-encode failed for $name")
        SS._rif_descriptor_digest(decoded) == SS._rif_descriptor_digest(expected) ||
            error("descriptor digest mismatch after fresh-process replay for $name")
        decoded.dependencies == expected.dependencies ||
            error("dependency manifest mismatch after fresh-process replay for $name")
        decoded == expected ||
            error("decoded descriptor differs from the independently rebuilt fixture for $name")
        line = _identity_line(name, wire, decoded)
        println(line)
        push!(lines, line)
    end
    _tamper_negative(dir)
    return lines
end

_identity_lines(text::AbstractString) = String[strip(line) for line in
    split(text, '\n'; keepempty=false) if startswith(line, "3B1-RP REPLAY IDENTITY")]

function _selftest()
    mktempdir() do dir
        parent_lines = _write_phase(dir)
        command = `$(Base.julia_cmd()) --project=$PROBE_ROOT --startup-file=no $(abspath(@__FILE__)) --read $dir`
        child_out = IOBuffer()
        child_err = IOBuffer()
        process = run(pipeline(command, stdout=child_out, stderr=child_err); wait=false)
        wait(process)
        child_text = String(take!(child_out))
        print(child_text)
        child_lines = _identity_lines(child_text)
        process.exitcode == 0 || error(
            "fresh-process replay child exited $(process.exitcode); stderr: $(String(take!(child_err)))")
        sort(child_lines) == sort(parent_lines) || error(
            "identity line mismatch between processes A and B\nA: $(join(parent_lines, "\nA: "))\nB: $(join(child_lines, "\nB: "))")
        println("CAMPAIGN3B1-RP FRESH-PROCESS REPLAY PASS")
    end
    return nothing
end

function _main(args)
    if isempty(args) || args == ["--selftest"]
        _selftest()
    elseif length(args) == 2 && args[1] == "--write"
        _write_phase(args[2])
    elseif length(args) == 2 && args[1] == "--read"
        _read_phase(args[2])
    else
        println(stderr, "usage: julia --project=. scripts/hardening/rif_descriptor_replay.jl",
            " [--selftest | --write <dir> | --read <dir>]")
        return 1
    end
    return 0
end

try
    exit(_main(ARGS))
catch err
    println(stderr, "CAMPAIGN3B1-RP FRESH-PROCESS REPLAY FAIL: ", sprint(showerror, err))
    exit(1)
end
