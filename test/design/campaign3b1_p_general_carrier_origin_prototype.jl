# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
# Campaign 3B1-P: General Carrier-Origin Protocol (Layered Structured Origin Artifact)
# Extends the 3B0-P persistent protocol model to validate:
#   - Layered separation: OriginDescriptor (syntax) vs ParameterArtifact vs IssuerReceipt vs AdmittedCarrier
#   - Opaque / structured issuer parameters and hidden-dependency rejection
#   - Mathematical identity separation (structural origin ID != carrier ID != mathematical equality)
#   - Authority firewall (encode/decode/descriptor/unverified receipt mint zero authority)
#   - Failure atomicity and fresh-state replay
module Campaign3B1PGeneralOriginPrototype

using SHA, Test

function _len_prefix_digest(domain::String, parts...)
    io = IOBuffer()
    write(io, UInt32(ncodeunits(domain)), domain)
    for p in parts
        s = string(p)
        write(io, UInt32(ncodeunits(s)), s)
    end
    return bytes2hex(sha256(take!(io)))
end

function _canon_tuple_digest(domain::String, items::Tuple)
    return _len_prefix_digest(domain, items...)
end

# ---------------------------------------------------------------------------
# Layer 1: Closed Issuer Identity & Parameter Artifact (Syntax Only)
# ---------------------------------------------------------------------------

struct IssuerSpec
    foundation::String
    issuer_id::String
    schema::String
    version::Int
end

"""
Structured parameter artifact separating:
- `payload`: opaque canonical bytes owned by the issuer schema
- `core_refs`: declaration/carrier IDs extractable by the core IR (e.g. RIF descriptor refs)
- `issuer_refs`: declaration/carrier IDs declared by the issuer as referenced inside `payload`
- `embedded_oracle_refs`: test-only ground-truth refs actually inside `payload` (models what
  an independent issuer verifier checks to catch hidden dependencies in opaque bytes)
"""
struct ParameterArtifact
    schema::String
    version::Int
    payload::Vector{UInt8}
    core_refs::Tuple{Vararg{String}}
    issuer_refs::Tuple{Vararg{String}}
end

function parameter_digest(p::ParameterArtifact)
    return _len_prefix_digest("ParamArtifact/v1", p.schema, p.version,
        bytes2hex(p.payload),
        _canon_tuple_digest("CoreRefs/v1", p.core_refs),
        _canon_tuple_digest("IssuerRefs/v1", p.issuer_refs))
end

# ---------------------------------------------------------------------------
# Layer 2: Origin Descriptor (Pure Syntax — ZERO Authority)
# ---------------------------------------------------------------------------

struct OriginDescriptor
    foundation::String
    parent_theory::String
    issuer_id::String
    schema::String
    version::Int
    element_kind::Symbol
    equality_interpretation::String
    parameter::ParameterArtifact
    dependencies::Tuple{Vararg{String}} # sorted union of core_refs and issuer_refs
    declaration_key::String
    provenance::Symbol
end

function origin_descriptor(foundation::String, parent_theory::String, spec::IssuerSpec,
        element_kind::Symbol, equality_interpretation::String,
        parameter::ParameterArtifact, declaration_key::String;
        provenance::Symbol = :FOUNDATION_CONSTRUCTED_CARRIER)
    deps = Tuple(sort!(unique!(String[parameter.core_refs..., parameter.issuer_refs...])))
    return OriginDescriptor(foundation, parent_theory, spec.issuer_id, spec.schema,
        spec.version, element_kind, equality_interpretation, parameter, deps,
        declaration_key, provenance)
end

"""Structural origin identity: binds construction provenance & parameters."""
function structural_origin_id(d::OriginDescriptor)
    return _len_prefix_digest("OriginDescriptor/v1",
        d.foundation, d.parent_theory, d.issuer_id, d.schema, d.version,
        d.element_kind, d.equality_interpretation,
        parameter_digest(d.parameter),
        _canon_tuple_digest("Deps/v1", d.dependencies),
        d.declaration_key, d.provenance)
end

"""
Carrier identity: distinct from display name, mathematical equality, and admission ID.
Note: two distinct valid constructions of extensionally equal sets produce distinct
carrier IDs because SetSemantics does not conflate structural identity with set equality.
"""
function carrier_id(d::OriginDescriptor)
    return _len_prefix_digest("CarrierID/v1",
        d.foundation, d.parent_theory, d.issuer_id, d.schema, d.version,
        d.element_kind, parameter_digest(d.parameter), d.declaration_key)
end

# ---------------------------------------------------------------------------
# Canonical Wire Codec (Pure Syntax — Decode Mints ZERO Authority)
# ---------------------------------------------------------------------------

function encode_descriptor(d::OriginDescriptor)
    io = IOBuffer()
    write(io, "P3B1DESC", UInt8(0x01))
    for s in (d.foundation, d.parent_theory, d.issuer_id, d.schema,
              string(d.element_kind), d.equality_interpretation,
              d.declaration_key, string(d.provenance))
        write(io, UInt32(ncodeunits(s)), s)
    end
    write(io, Int64(d.version))
    write(io, UInt32(ncodeunits(d.parameter.schema)), d.parameter.schema)
    write(io, Int64(d.parameter.version))
    write(io, UInt32(length(d.parameter.payload)), d.parameter.payload)
    write(io, UInt32(length(d.parameter.core_refs)))
    for r in d.parameter.core_refs
        write(io, UInt32(ncodeunits(r)), r)
    end
    write(io, UInt32(length(d.parameter.issuer_refs)))
    for r in d.parameter.issuer_refs
        write(io, UInt32(ncodeunits(r)), r)
    end
    write(io, UInt32(length(d.dependencies)))
    for r in d.dependencies
        write(io, UInt32(ncodeunits(r)), r)
    end
    return take!(io)
end

function _read_str(io::IO)
    n = read(io, UInt32)
    bytes = read(io, n)
    length(bytes) == n || throw(ArgumentError("truncated string"))
    return String(bytes)
end

function decode_descriptor(bytes::Vector{UInt8})
    io = IOBuffer(bytes)
    magic = String(read(io, 8))
    magic == "P3B1DESC" || throw(ArgumentError("bad magic"))
    ver = read(io, UInt8)
    ver == 0x01 || throw(ArgumentError("unknown wire version"))
    foundation = _read_str(io)
    parent_theory = _read_str(io)
    issuer_id = _read_str(io)
    schema = _read_str(io)
    element_kind = Symbol(_read_str(io))
    eq_interp = _read_str(io)
    decl_key = _read_str(io)
    prov = Symbol(_read_str(io))
    spec_ver = Int(read(io, Int64))
    p_schema = _read_str(io)
    p_ver = Int(read(io, Int64))
    plen = read(io, UInt32)
    payload = read(io, plen)
    length(payload) == plen || throw(ArgumentError("truncated payload"))
    ncore = read(io, UInt32)
    core_refs = Tuple(_read_str(io) for _ in 1:ncore)
    nissuer = read(io, UInt32)
    issuer_refs = Tuple(_read_str(io) for _ in 1:nissuer)
    ndeps = read(io, UInt32)
    deps = Tuple(_read_str(io) for _ in 1:ndeps)
    eof(io) || throw(ArgumentError("trailing bytes"))
    expected_deps = Tuple(sort!(unique!(String[core_refs..., issuer_refs...])))
    deps == expected_deps || throw(ArgumentError("decoded dependency manifest mismatch"))
    param = ParameterArtifact(p_schema, p_ver, payload, core_refs, issuer_refs)
    return OriginDescriptor(foundation, parent_theory, issuer_id, schema, spec_ver,
        element_kind, eq_interp, param, deps, decl_key, prov)
end

# ---------------------------------------------------------------------------
# Layer 3: Closed Issuer Verifier & Admission State (Authority Boundary)
# ---------------------------------------------------------------------------

"""
Verification receipt produced by a reviewed external issuer validator.
Registration of an IssuerSpec alone NEVER authorizes a descriptor;
the validator must verify the parameter payload AND dependency completeness.
"""
struct IssuerVerificationReceipt
    spec::IssuerSpec
    origin_id::String
    deps_digest::String
    verified_complete::Bool
end

struct ClosedIssuerRegistry
    specs::Tuple{Vararg{IssuerSpec}}
    # Maps schema => verifier function (d::OriginDescriptor) -> Bool
    # Models an independent mathematical verifier checking opaque payload & hidden deps.
    verifiers::Dict{String,Function}
end

function verify_with_issuer(reg::ClosedIssuerRegistry, d::OriginDescriptor)
    spec = IssuerSpec(d.foundation, d.issuer_id, d.schema, d.version)
    spec in reg.specs || throw(ArgumentError("unregistered issuer/schema/version"))
    haskey(reg.verifiers, d.schema) || throw(ArgumentError("no verifier for schema"))
    ok = reg.verifiers[d.schema](d)
    ok || throw(ArgumentError("issuer verification failed (invalid payload or hidden dependency)"))
    return IssuerVerificationReceipt(spec, structural_origin_id(d),
        _canon_tuple_digest("Deps/v1", d.dependencies), true)
end

struct TheoryState
    id::String
    foundation::String
    ancestry::Tuple{Vararg{String}}
    carriers::Tuple{Vararg{String}}
    dependencies::Tuple{Vararg{Pair{String,Tuple{Vararg{String}}}}}
end

function root_state(foundation::String = "foundation.ZFC_like";
        initial_carriers::Tuple{Vararg{String}} = ("I", "X", "Y"))
    deps = Tuple(c => () for c in initial_carriers)
    return TheoryState(_len_prefix_digest("Root/v1", foundation, initial_carriers...),
        foundation, (), initial_carriers, deps)
end

function _check_acyclic_and_closed(graph)
    marks = Dict{String,Int}()
    nodes = Dict(graph)
    function visit(id)
        get(marks, id, 0) == 1 && throw(ArgumentError("dependency cycle"))
        get(marks, id, 0) == 2 && return
        haskey(nodes, id) || throw(ArgumentError("missing dependency: $id"))
        marks[id] = 1
        for dep in nodes[id]
            visit(dep)
        end
        marks[id] = 2
    end
    for id in keys(nodes)
        visit(id)
    end
    return true
end

function admit_carrier(t::TheoryState, d::OriginDescriptor,
        receipt::IssuerVerificationReceipt, reg::ClosedIssuerRegistry)
    d.parent_theory == t.id || throw(ArgumentError("stale or foreign parent theory"))
    d.foundation == t.foundation || throw(ArgumentError("foreign foundation"))
    d.provenance === :FOUNDATION_CONSTRUCTED_CARRIER ||
        throw(ArgumentError("wrong provenance class for constructed carrier route"))
    spec = IssuerSpec(d.foundation, d.issuer_id, d.schema, d.version)
    spec in reg.specs || throw(ArgumentError("unregistered issuer"))
    receipt.verified_complete || throw(ArgumentError("unverified issuer receipt"))
    receipt.spec == spec || throw(ArgumentError("receipt issuer mismatch"))
    receipt.origin_id == structural_origin_id(d) ||
        throw(ArgumentError("receipt origin digest mismatch"))
    receipt.deps_digest == _canon_tuple_digest("Deps/v1", d.dependencies) ||
        throw(ArgumentError("receipt dependency digest mismatch"))
    # Re-run verifier defensively (prevents forged receipt structs)
    haskey(reg.verifiers, d.schema) && reg.verifiers[d.schema](d) ||
        throw(ArgumentError("defensive issuer re-verification failed"))
    cid = carrier_id(d)
    cid in t.carriers && throw(ArgumentError("duplicate carrier identity"))
    _check_acyclic_and_closed((t.dependencies..., cid => d.dependencies))
    child_id = _len_prefix_digest("TheoryStep/v1", t.id, structural_origin_id(d))
    return TheoryState(child_id, t.foundation, (t.id, t.ancestry...),
        (t.carriers..., cid), (t.dependencies..., cid => d.dependencies)), cid
end

# Authority firewall: raw descriptor without receipt or non-descriptor rejected
admit_carrier(::TheoryState, ::Any, ::Any, ::ClosedIssuerRegistry) =
    throw(ArgumentError("invalid origin admission arguments"))

function consume_carrier(consumer_theory::TheoryState, issuer_theory::TheoryState, cid::String)
    consumer_theory.foundation == issuer_theory.foundation ||
        throw(ArgumentError("foreign foundation carrier consumption"))
    (consumer_theory.id == issuer_theory.id || issuer_theory.id in consumer_theory.ancestry) ||
        throw(ArgumentError("stale, sibling, or reverse-stage carrier consumption"))
    cid in consumer_theory.carriers ||
        throw(ArgumentError("unadmitted carrier cannot be consumed"))
    return cid
end

# ---------------------------------------------------------------------------
# Experimental Verification Suite (17 Scenarios)
# ---------------------------------------------------------------------------

"""
Toy opaque-payload convention for testing hidden-dependency detection:
payload bytes encode ASCII `ref:<ID>` tokens. The independent issuer verifier
parses every `ref:<ID>` in `payload` and requires it to appear in `d.dependencies`.
"""
function _opaque_payload_verifier(d::OriginDescriptor)
    text = String(copy(d.parameter.payload))
    for m in eachmatch(r"ref:([A-Za-z0-9_]+)", text)
        needed = String(m.captures[1])
        needed in d.dependencies || return false
    end
    return true
end

function run_tests()
    @testset "Campaign 3B1-P General Carrier-Origin Prototype" begin
        t0 = root_state("foundation.A")
        spec1 = IssuerSpec("foundation.A", "issuer.SetTheory.v1", "schema.ReplacementUnion", 1)
        spec2 = IssuerSpec("foundation.A", "issuer.AltTheory.v1", "schema.ReplacementUnion", 1)
        spec_pow = IssuerSpec("foundation.A", "issuer.SetTheory.v1", "schema.PowerSet", 1)
        reg = ClosedIssuerRegistry((spec1, spec2, spec_pow),
            Dict("schema.ReplacementUnion" => _opaque_payload_verifier,
                 "schema.PowerSet" => _opaque_payload_verifier))

        # 1. Two different origins for carriers
        p1 = ParameterArtifact("schema.ReplacementUnion", 1, Vector{UInt8}("ref:I"), ("I",), ())
        p_pow = ParameterArtifact("schema.PowerSet", 1, Vector{UInt8}("ref:X"), ("X",), ())
        d1 = origin_descriptor("foundation.A", t0.id, spec1, :ObjectKind, "eq.ext.v1", p1, "U1")
        d_pow = origin_descriptor("foundation.A", t0.id, spec_pow, :SetKind, "eq.ext.v1", p_pow, "PX")
        @test carrier_id(d1) != carrier_id(d_pow)
        @test structural_origin_id(d1) != structural_origin_id(d_pow)

        # 2. Same key & parameters, different issuer -> distinct carrier IDs
        d1_alt_issuer = origin_descriptor("foundation.A", t0.id, spec2, :ObjectKind, "eq.ext.v1", p1, "U1")
        @test carrier_id(d1) != carrier_id(d1_alt_issuer)

        # 3. Different foundation -> distinct carrier IDs & cross-foundation rejection
        t0_B = root_state("foundation.B")
        spec_B = IssuerSpec("foundation.B", "issuer.SetTheory.v1", "schema.ReplacementUnion", 1)
        d1_B = origin_descriptor("foundation.B", t0_B.id, spec_B, :ObjectKind, "eq.ext.v1", p1, "U1")
        @test carrier_id(d1) != carrier_id(d1_B)

        # 4. Parameter change -> identity change
        p1_mod = ParameterArtifact("schema.ReplacementUnion", 1, Vector{UInt8}("ref:I;guard=Q"), ("I",), ())
        d1_mod = origin_descriptor("foundation.A", t0.id, spec1, :ObjectKind, "eq.ext.v1", p1_mod, "U1")
        @test carrier_id(d1) != carrier_id(d1_mod)

        # 5. Valid external verification state & admission (external declaration dependency)
        r1 = verify_with_issuer(reg, d1)
        t1, u1 = admit_carrier(t0, d1, r1, reg)
        @test u1 == carrier_id(d1)
        @test u1 in t1.carriers
        @test !(u1 in t0.carriers)
        @test consume_carrier(t1, t1, u1) == u1

        # 6. Missing dependency rejected
        p_miss = ParameterArtifact("schema.ReplacementUnion", 1, Vector{UInt8}("ref:MISSING"), ("MISSING",), ())
        d_miss = origin_descriptor("foundation.A", t0.id, spec1, :ObjectKind, "eq.ext.v1", p_miss, "U_miss")
        r_miss = verify_with_issuer(reg, d_miss)
        @test_throws ArgumentError admit_carrier(t0, d_miss, r_miss, reg)

        # 7. Hidden dependency inside opaque parameter rejected!
        p_hidden = ParameterArtifact("schema.ReplacementUnion", 1, Vector{UInt8}("ref:I;ref:Y"), ("I",), ())
        d_hidden = origin_descriptor("foundation.A", t0.id, spec1, :ObjectKind, "eq.ext.v1", p_hidden, "U_hid")
        @test_throws ArgumentError verify_with_issuer(reg, d_hidden)
        # Even with a forged receipt claiming verified_complete=true, defensive re-check rejects!
        forged_hidden_receipt = IssuerVerificationReceipt(spec1, structural_origin_id(d_hidden),
            _canon_tuple_digest("Deps/v1", d_hidden.dependencies), true)
        @test_throws ArgumentError admit_carrier(t0, d_hidden, forged_hidden_receipt, reg)

        # 8. Wrong / impersonated issuer rejected
        spec_fake = IssuerSpec("foundation.A", "issuer.Impostor", "schema.ReplacementUnion", 1)
        d_fake = origin_descriptor("foundation.A", t0.id, spec_fake, :ObjectKind, "eq.ext.v1", p1, "U_fake")
        @test_throws ArgumentError verify_with_issuer(reg, d_fake)

        # 9. Stale theory rejected (admitting T0 descriptor into T1)
        @test_throws ArgumentError admit_carrier(t1, d1, r1, reg)

        # 10. Foreign carrier consumption rejected (sibling / reverse / foreign foundation)
        t1_sib, u_pow = admit_carrier(t0, d_pow, verify_with_issuer(reg, d_pow), reg)
        @test_throws ArgumentError consume_carrier(t1_sib, t1, u1)
        @test_throws ArgumentError consume_carrier(t0, t1, u1)
        @test_throws ArgumentError consume_carrier(t0_B, t1, u1)

        # 11 & 12. Two different constructions of mathematically equivalent sets -> distinct carrier IDs
        # Structural identity does NOT imply or collapse mathematical equality.
        d_equiv_A = origin_descriptor("foundation.A", t0.id, spec1, :ObjectKind, "eq.ext.v1", p1, "SetA")
        d_equiv_B = origin_descriptor("foundation.A", t0.id, spec2, :ObjectKind, "eq.ext.v1", p1, "SetB")
        @test carrier_id(d_equiv_A) != carrier_id(d_equiv_B)

        # 13. Unadmitted descriptor cannot be consumed (authority firewall)
        @test_throws ArgumentError consume_carrier(t0, t0, carrier_id(d_equiv_A))

        # 14 & 15. Invalid external verification state rejected
        bad_receipt = IssuerVerificationReceipt(spec1, structural_origin_id(d1),
            _canon_tuple_digest("Deps/v1", d1.dependencies), false)
        @test_throws ArgumentError admit_carrier(t0, d1, bad_receipt, reg)

        # 16. Failed operation leaves zero authority debris (failure atomicity)
        snap_before = (t0.id, t0.carriers, t0.dependencies)
        @test_throws ArgumentError admit_carrier(t0, d_miss, r_miss, reg)
        @test (t0.id, t0.carriers, t0.dependencies) == snap_before

        # 17. Encode/decode is byte-exact and mints zero authority
        wire = encode_descriptor(d1)
        d1_dec = decode_descriptor(wire)
        @test encode_descriptor(d1_dec) == wire
        @test structural_origin_id(d1_dec) == structural_origin_id(d1)
        @test carrier_id(d1_dec) == carrier_id(d1)
        # Decoded descriptor still has zero authority in t0 until admitted with valid receipt
        @test_throws ArgumentError consume_carrier(t0, t0, carrier_id(d1_dec))
        # Replay into fresh root_state reproduces exact child theory ID and carrier ID
        t1_replay, u1_replay = admit_carrier(root_state("foundation.A"), d1_dec,
            verify_with_issuer(reg, d1_dec), reg)
        @test t1_replay.id == t1.id
        @test u1_replay == u1
    end
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    Campaign3B1PGeneralOriginPrototype.run_tests()
end
