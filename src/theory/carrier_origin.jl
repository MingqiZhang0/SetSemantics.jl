# Campaign 3B1-PP production-path prototype: General Carrier-Origin Protocol.
# Internal only (not exported; no public API or formal TheoryBundle wire schema change).
#
# Separation of concerns:
# - _OriginParameterArtifact: structured parameter bytes + core_refs + issuer_refs (not a proof).
# - _CarrierOriginDescriptor: pure syntax (not FormalTerm, not AbstractDeclaration, zero authority).
# - _ClosedIssuerRegistry: immutable reviewed registry keyed by full _OriginIssuerSpec.
# - _OriginVerificationReceipt: technical dependency/schema verification receipt (not existence proof).
# - _AbstractCarrierExistenceBasis: explicit mathematical existence basis (separate from dependency check).
# - _ConstructedCarrierDeclaration: internal AbstractDeclaration admitted into TheorySnapshot (T0 -> T1),
#   explicitly rejected by formal TheoryBundle export to prevent provenance loss.

const _CARRIER_ORIGIN_ENVELOPE_SCHEMA = "SetSemanticsCarrierOriginDescriptor"
const _CARRIER_ORIGIN_ENVELOPE_VERSION = 0x01
const _CARRIER_ORIGIN_DESCRIPTOR_DOMAIN = "SetSemantics/CarrierOriginDescriptor/v1"
const _CARRIER_IDENTITY_DOMAIN = "SetSemantics/ConstructedCarrierIdentity/v1"
const _CARRIER_PARAMETER_DOMAIN = "SetSemantics/OriginParameterArtifact/v1"
const _CARRIER_PAYLOAD_DOMAIN = "SetSemantics/OriginParameterPayload/v1"
const _CARRIER_RECEIPT_DOMAIN = "SetSemantics/OriginVerificationReceipt/v1"
const _CARRIER_REGISTRY_DOMAIN = "SetSemantics/ClosedIssuerRegistry/v1"
const _CARRIER_EXISTENCE_DOMAIN = "SetSemantics/CarrierExistenceBasis/v1"

"""Provenance classification for carrier origins."""
@enum _CarrierOriginProvenance::UInt8 begin
    _ASSUMED_CARRIER = 1
    _FOUNDATION_CONSTRUCTED_CARRIER = 2
    _LOCAL_WITNESS_CARRIER = 3
end

function _validate_nonempty_utf8(value::AbstractString, label::AbstractString)
    text = String(value)
    isempty(text) && throw(ArgumentError("$label cannot be empty"))
    isvalid(text) || throw(ArgumentError("$label must be valid UTF-8"))
    return text
end

function _canonical_refs(refs)
    items = DeclarationRef[ref for ref in refs]
    sort!(items; by=ref -> (ref.semantic_id, ref.digest.hex))
    unique!(items)
    return Tuple(items)
end

function _canonical_ref_union(left::Tuple{Vararg{DeclarationRef}},
        right::Tuple{Vararg{DeclarationRef}})
    return _canonical_refs((left..., right...))
end

function _refs_digest(domain::AbstractString, refs::Tuple{Vararg{DeclarationRef}})
    io = IOBuffer()
    _wu32(io, length(refs))
    for ref in refs
        _write_string!(io, ref.semantic_id)
        _write_string!(io, ref.digest.hex)
    end
    return _digest_bytes(domain, take!(io))
end

# ---------------------------------------------------------------------------
# Layer 1: Full Issuer Identity & Structured Parameter Artifact
# ---------------------------------------------------------------------------

"""Full issuer identity key: (foundation_digest, issuer_id, schema, version)."""
struct _OriginIssuerSpec
    foundation_digest::SemanticDigest
    issuer_id::String
    schema::String
    version::Int

    function _OriginIssuerSpec(foundation_digest::SemanticDigest,
            issuer_id::AbstractString, schema::AbstractString, version::Integer)
        iid = _validate_nonempty_utf8(issuer_id, "issuer id")
        sch = _validate_nonempty_utf8(schema, "issuer schema")
        ver = Int(version)
        ver >= 1 || throw(ArgumentError("issuer schema version must be >= 1"))
        return new(foundation_digest, iid, sch, ver)
    end
end

Base.:(==)(a::_OriginIssuerSpec, b::_OriginIssuerSpec) =
    a.foundation_digest == b.foundation_digest &&
    a.issuer_id == b.issuer_id &&
    a.schema == b.schema &&
    a.version == b.version
Base.isequal(a::_OriginIssuerSpec, b::_OriginIssuerSpec) =
    isequal(a.foundation_digest, b.foundation_digest) &&
    isequal(a.issuer_id, b.issuer_id) &&
    isequal(a.schema, b.schema) &&
    isequal(a.version, b.version)
Base.hash(s::_OriginIssuerSpec, h::UInt) =
    hash(s.version, hash(s.schema, hash(s.issuer_id, hash(s.foundation_digest, h))))

function _issuer_spec_digest(spec::_OriginIssuerSpec)
    return _hash_fields("SetSemantics/OriginIssuerSpec/v1",
        spec.foundation_digest.hex, spec.issuer_id, spec.schema, string(spec.version))
end

"""Structured parameter artifact with defensive payload copy and integrity digest."""
struct _OriginParameterArtifact
    schema::String
    version::Int
    payload::Vector{UInt8}
    payload_digest::SemanticDigest
    core_refs::Tuple{Vararg{DeclarationRef}}
    issuer_refs::Tuple{Vararg{DeclarationRef}}

    function _OriginParameterArtifact(schema::AbstractString, version::Integer,
            payload::AbstractVector{UInt8},
            core_refs::Tuple{Vararg{DeclarationRef}},
            issuer_refs::Tuple{Vararg{DeclarationRef}})
        sch = _validate_nonempty_utf8(schema, "parameter schema")
        ver = Int(version)
        ver >= 1 || throw(ArgumentError("parameter schema version must be >= 1"))
        copied = Vector{UInt8}(copy(payload))
        pdigest = _digest_bytes(_CARRIER_PAYLOAD_DOMAIN, copied)
        crefs = _canonical_refs(core_refs)
        irefs = _canonical_refs(issuer_refs)
        return new(sch, ver, copied, pdigest, crefs, irefs)
    end
end

function _parameter_payload(artifact::_OriginParameterArtifact)
    actual = _digest_bytes(_CARRIER_PAYLOAD_DOMAIN, artifact.payload)
    actual == artifact.payload_digest || throw(ArgumentError(
        "parameter payload integrity check failed (mutated payload detected)"))
    return copy(artifact.payload)
end

function _parameter_digest(artifact::_OriginParameterArtifact)
    _parameter_payload(artifact) # enforces payload integrity
    return _hash_fields(_CARRIER_PARAMETER_DOMAIN,
        artifact.schema, string(artifact.version), artifact.payload_digest.hex,
        _refs_digest("SetSemantics/OriginCoreRefs/v1", artifact.core_refs).hex,
        _refs_digest("SetSemantics/OriginIssuerRefs/v1", artifact.issuer_refs).hex)
end

Base.:(==)(a::_OriginParameterArtifact, b::_OriginParameterArtifact) =
    a.schema == b.schema && a.version == b.version &&
    a.payload_digest == b.payload_digest &&
    _parameter_payload(a) == _parameter_payload(b) &&
    a.core_refs == b.core_refs && a.issuer_refs == b.issuer_refs

# ---------------------------------------------------------------------------
# Layer 2: Carrier Origin Descriptor (Pure Syntax — ZERO Authority)
# ---------------------------------------------------------------------------

"""Pure syntax descriptor for a constructed carrier origin.

Not a FormalTerm, not an AbstractDeclaration, and grants zero carrier authority.
"""
struct _CarrierOriginDescriptor
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    issuer_spec::_OriginIssuerSpec
    element_kind::FormalKind
    equality_interpretation::_RIFEqualityInterpretationID
    parameter::_OriginParameterArtifact
    dependencies::Tuple{Vararg{DeclarationRef}}
    declaration_key::String
    provenance::_CarrierOriginProvenance

    function _CarrierOriginDescriptor(parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            issuer_spec::_OriginIssuerSpec,
            element_kind::FormalKind,
            equality_interpretation::_RIFEqualityInterpretationID,
            parameter::_OriginParameterArtifact,
            dependencies::Tuple{Vararg{DeclarationRef}},
            declaration_key::AbstractString,
            provenance::_CarrierOriginProvenance)
        _require_term_kind(element_kind)
        key = _validate_nonempty_utf8(declaration_key, "declaration key")
        issuer_spec.foundation_digest == foundation_digest || throw(ArgumentError(
            "issuer spec foundation does not match descriptor foundation"))
        issuer_spec.schema == parameter.schema || throw(ArgumentError(
            "issuer spec schema does not match parameter schema"))
        issuer_spec.version == parameter.version || throw(ArgumentError(
            "issuer spec version does not match parameter version"))
        expected_deps = _canonical_ref_union(parameter.core_refs, parameter.issuer_refs)
        dependencies == expected_deps || throw(ArgumentError(
            "descriptor dependency manifest does not match canonical parameter refs"))
        _parameter_payload(parameter)
        return new(parent_digest, foundation_digest, issuer_spec, element_kind,
            equality_interpretation, parameter, dependencies, key, provenance)
    end
end

function _CarrierOriginDescriptor(parent_digest::SemanticDigest,
        foundation_digest::SemanticDigest,
        issuer_spec::_OriginIssuerSpec,
        element_kind::FormalKind,
        equality_interpretation::_RIFEqualityInterpretationID,
        parameter::_OriginParameterArtifact,
        declaration_key::AbstractString;
        provenance::_CarrierOriginProvenance=_FOUNDATION_CONSTRUCTED_CARRIER)
    deps = _canonical_ref_union(parameter.core_refs, parameter.issuer_refs)
    return _CarrierOriginDescriptor(parent_digest, foundation_digest, issuer_spec,
        element_kind, equality_interpretation, parameter, deps, declaration_key, provenance)
end

Base.:(==)(a::_CarrierOriginDescriptor, b::_CarrierOriginDescriptor) =
    a.parent_digest == b.parent_digest &&
    a.foundation_digest == b.foundation_digest &&
    a.issuer_spec == b.issuer_spec &&
    a.element_kind === b.element_kind &&
    a.equality_interpretation == b.equality_interpretation &&
    a.parameter == b.parameter &&
    a.dependencies == b.dependencies &&
    a.declaration_key == b.declaration_key &&
    a.provenance === b.provenance

"""Structural origin identity binding all descriptor fields."""
function _structural_origin_id(descriptor::_CarrierOriginDescriptor)
    return _hash_fields(_CARRIER_ORIGIN_DESCRIPTOR_DOMAIN,
        descriptor.foundation_digest.hex,
        descriptor.parent_digest.hex,
        _issuer_spec_digest(descriptor.issuer_spec).hex,
        string(descriptor.element_kind),
        descriptor.equality_interpretation.id,
        _parameter_digest(descriptor.parameter).hex,
        _refs_digest("SetSemantics/OriginDeps/v1", descriptor.dependencies).hex,
        descriptor.declaration_key,
        string(descriptor.provenance))
end

"""Carrier identity binding foundation, parent, issuer, kind, equality interpretation,
parameter digest, and declaration key (PP-G03). Distinct from mathematical equality."""
function _carrier_identity(descriptor::_CarrierOriginDescriptor)
    content = join((
        descriptor.parent_digest.hex,
        _issuer_spec_digest(descriptor.issuer_spec).hex,
        string(descriptor.element_kind),
        descriptor.equality_interpretation.id,
        _parameter_digest(descriptor.parameter).hex
    ), "\0")
    deps = DeclarationRef[ref for ref in descriptor.dependencies]
    profile = _SEMANTIC_SET_CORE
    # Note: carrier identity binds descriptor.foundation_digest explicitly even for
    # non-core research foundations.
    io = IOBuffer()
    for field in (descriptor.foundation_digest.hex, _CARRIER_IDENTITY_DOMAIN,
            descriptor.declaration_key, content)
        _write_string!(io, field)
    end
    for ref in deps
        _write_string!(io, ref.semantic_id)
        _write_string!(io, ref.digest.hex)
    end
    digest = _digest_bytes(_CARRIER_IDENTITY_DOMAIN, take!(io))
    sem_id = "carrier:$(descriptor.declaration_key):$(digest.hex[1:16])"
    return (sem_id, digest)
end

# ---------------------------------------------------------------------------
# Layer 3: Canonical TLV Binary Codec (PROTOTYPE_INTERNAL_V1, Isolated)
# ---------------------------------------------------------------------------

function _encode_carrier_origin_descriptor(descriptor::_CarrierOriginDescriptor)
    descriptor.provenance === _LOCAL_WITNESS_CARRIER && throw(ArgumentError(
        "LOCAL_WITNESS_CARRIER cannot be encoded on the persistent origin route"))
    payload = _parameter_payload(descriptor.parameter)
    io = IOBuffer()
    _wstr(io, _CARRIER_ORIGIN_ENVELOPE_SCHEMA)
    _wbyte(io, _CARRIER_ORIGIN_ENVELOPE_VERSION)
    _rif_wfield(io, 0x01, _rif_payload(buf -> _rif_wdigest_raw(buf, descriptor.parent_digest)))
    _rif_wfield(io, 0x02, _rif_payload(buf -> _rif_wdigest_raw(buf, descriptor.foundation_digest)))
    _rif_wfield(io, 0x03, _rif_payload(buf -> begin
        _rif_wdigest_raw(buf, descriptor.issuer_spec.foundation_digest)
        _wstr(buf, descriptor.issuer_spec.issuer_id)
        _wstr(buf, descriptor.issuer_spec.schema)
        _wu32(buf, descriptor.issuer_spec.version)
    end))
    _rif_wfield(io, 0x04, _rif_payload(buf -> _wkind(buf, descriptor.element_kind)))
    _rif_wfield(io, 0x05, _rif_payload(buf -> _wstr(buf, descriptor.equality_interpretation.id)))
    _rif_wfield(io, 0x06, _rif_payload(buf -> begin
        _wstr(buf, descriptor.parameter.schema)
        _wu32(buf, descriptor.parameter.version)
        _wu32(buf, length(payload))
        write(buf, payload)
        _wu32(buf, length(descriptor.parameter.core_refs))
        for ref in descriptor.parameter.core_refs
            _wref(buf, ref)
        end
        _wu32(buf, length(descriptor.parameter.issuer_refs))
        for ref in descriptor.parameter.issuer_refs
            _wref(buf, ref)
        end
    end))
    _rif_wfield(io, 0x07, _rif_payload(buf -> begin
        _wu32(buf, length(descriptor.dependencies))
        for ref in descriptor.dependencies
            _wref(buf, ref)
        end
    end))
    _rif_wfield(io, 0x08, _rif_payload(buf -> _wstr(buf, descriptor.declaration_key)))
    _rif_wfield(io, 0x09, _rif_payload(buf -> _wbyte(buf, UInt8(descriptor.provenance))))
    return take!(io)
end

function _read_ref_tuple(reader::_PortableReader, limits::ReplayLimits)
    count = _ru32(reader)
    count <= limits.max_collection || throw(PortableArtifactLimitError("too many origin refs"))
    refs = Vector{DeclarationRef}(undef, count)
    for i in 1:count
        _rtick(reader, 1)
        refs[i] = _rref(reader)
    end
    return Tuple(refs)
end

function _parse_carrier_origin_descriptor(bytes::AbstractVector{UInt8};
        limits::ReplayLimits=ReplayLimits())
    length(bytes) <= limits.max_bytes || throw(
        PortableArtifactLimitError("origin descriptor exceeds byte limit"))
    reader = _PortableReader(Vector{UInt8}(bytes), 1, 0, limits)
    schema = _rstr(reader)
    schema == _CARRIER_ORIGIN_ENVELOPE_SCHEMA || throw(
        PortableArtifactParseError("unknown carrier-origin descriptor schema"))
    version = _rbyte(reader)
    version == _CARRIER_ORIGIN_ENVELOPE_VERSION || throw(
        PortableArtifactVersionError("unsupported carrier-origin descriptor version"))

    fields = Vector{Vector{UInt8}}(undef, 9)
    for expected_tag in 0x01:0x09
        _rtick(reader, 1)
        tag = _rbyte(reader)
        tag == expected_tag || throw(PortableArtifactParseError(
            "unexpected or out-of-order carrier-origin field tag"))
        flen = _ru32(reader)
        flen <= limits.max_bytes || throw(PortableArtifactLimitError("origin field exceeds byte limit"))
        length(reader.bytes) - reader.position + 1 >= flen || throw(
            PortableArtifactParseError("truncated carrier-origin field"))
        fields[Int(expected_tag)] = reader.bytes[reader.position:(reader.position + flen - 1)]
        reader.position += flen
    end
    reader.position == length(reader.bytes) + 1 || throw(
        PortableArtifactParseError("trailing bytes in carrier-origin descriptor"))

    r1 = _rif_subreader(fields[1], limits)
    parent_digest = _rif_rdigest_raw(r1)
    _rif_require_exhausted(r1)

    r2 = _rif_subreader(fields[2], limits)
    foundation_digest = _rif_rdigest_raw(r2)
    _rif_require_exhausted(r2)

    r3 = _rif_subreader(fields[3], limits)
    spec_foundation = _rif_rdigest_raw(r3)
    issuer_id = _rstr(r3)
    issuer_schema = _rstr(r3)
    issuer_version = Int(_ru32(r3))
    _rif_require_exhausted(r3)
    issuer_spec = try
        _OriginIssuerSpec(spec_foundation, issuer_id, issuer_schema, issuer_version)
    catch err
        throw(PortableArtifactParseError("invalid issuer spec: $(sprint(showerror, err))"))
    end

    r4 = _rif_subreader(fields[4], limits)
    element_kind = _rkind(r4)
    _rif_require_exhausted(r4)

    r5 = _rif_subreader(fields[5], limits)
    eq_id_str = _rstr(r5)
    _rif_require_exhausted(r5)
    eq_interp = try
        _RIFEqualityInterpretationID(eq_id_str)
    catch err
        throw(PortableArtifactParseError("invalid equality interpretation: $(sprint(showerror, err))"))
    end

    r6 = _rif_subreader(fields[6], limits)
    p_schema = _rstr(r6)
    p_version = Int(_ru32(r6))
    plen = _ru32(r6)
    plen <= limits.max_bytes || throw(PortableArtifactLimitError("parameter payload exceeds byte limit"))
    length(r6.bytes) - r6.position + 1 >= plen || throw(
        PortableArtifactParseError("truncated parameter payload"))
    p_payload = r6.bytes[r6.position:(r6.position + plen - 1)]
    r6.position += plen
    core_refs = _read_ref_tuple(r6, limits)
    issuer_refs = _read_ref_tuple(r6, limits)
    _rif_require_exhausted(r6)
    # Enforce canonical ordering/uniqueness on decoded refs
    core_refs == _canonical_refs(core_refs) || throw(
        PortableArtifactParseError("non-canonical core_refs in decoded parameter artifact"))
    issuer_refs == _canonical_refs(issuer_refs) || throw(
        PortableArtifactParseError("non-canonical issuer_refs in decoded parameter artifact"))
    parameter = try
        _OriginParameterArtifact(p_schema, p_version, p_payload, core_refs, issuer_refs)
    catch err
        throw(PortableArtifactParseError("invalid parameter artifact: $(sprint(showerror, err))"))
    end

    r7 = _rif_subreader(fields[7], limits)
    deps = _read_ref_tuple(r7, limits)
    _rif_require_exhausted(r7)

    r8 = _rif_subreader(fields[8], limits)
    decl_key = _rstr(r8)
    _rif_require_exhausted(r8)

    r9 = _rif_subreader(fields[9], limits)
    prov_byte = _rbyte(r9)
    _rif_require_exhausted(r9)
    prov = if prov_byte == UInt8(_ASSUMED_CARRIER)
        _ASSUMED_CARRIER
    elseif prov_byte == UInt8(_FOUNDATION_CONSTRUCTED_CARRIER)
        _FOUNDATION_CONSTRUCTED_CARRIER
    elseif prov_byte == UInt8(_LOCAL_WITNESS_CARRIER)
        throw(PortableArtifactParseError("LOCAL_WITNESS_CARRIER is rejected on persistent decode"))
    else
        throw(PortableArtifactParseError("unknown carrier-origin provenance tag"))
    end

    return try
        _CarrierOriginDescriptor(parent_digest, foundation_digest, issuer_spec,
            element_kind, eq_interp, parameter, deps, decl_key, prov)
    catch err
        throw(PortableArtifactParseError("invalid carrier-origin descriptor: $(sprint(showerror, err))"))
    end
end

# ---------------------------------------------------------------------------
# Layer 4: Closed Reviewed Issuer Registry & Verification Receipt
# ---------------------------------------------------------------------------

"""One reviewed, immutable issuer entry bound to full _OriginIssuerSpec."""
struct _RegisteredIssuerEntry
    spec::_OriginIssuerSpec
    capability_id::String
    verifier_version::String
    trust_profile_digest::SemanticDigest
    active::Bool
    verifier::Function

    function _RegisteredIssuerEntry(spec::_OriginIssuerSpec,
            capability_id::AbstractString, verifier_version::AbstractString,
            trust_profile_digest::SemanticDigest, verifier::Function;
            active::Bool=true)
        cap = _validate_nonempty_utf8(capability_id, "capability id")
        vver = _validate_nonempty_utf8(verifier_version, "verifier version")
        return new(spec, cap, vver, trust_profile_digest, active, verifier)
    end
end

"""Immutable, explicitly passed, closed issuer registry (no global mutable state)."""
struct _ClosedIssuerRegistry
    entries::Tuple{Vararg{_RegisteredIssuerEntry}}
    digest::SemanticDigest

    function _ClosedIssuerRegistry(entries)
        list = _RegisteredIssuerEntry[e for e in entries]
        seen = Set{_OriginIssuerSpec}()
        for e in list
            e.spec in seen && throw(ArgumentError(
                "duplicate issuer spec in ClosedIssuerRegistry: $(e.spec)"))
            push!(seen, e.spec)
        end
        sort!(list; by=e -> (e.spec.foundation_digest.hex, e.spec.issuer_id,
            e.spec.schema, e.spec.version))
        io = IOBuffer()
        for e in list
            _write_string!(io, _issuer_spec_digest(e.spec).hex)
            _write_string!(io, e.capability_id)
            _write_string!(io, e.verifier_version)
            _write_string!(io, e.trust_profile_digest.hex)
            _write_string!(io, e.active ? "1" : "0")
        end
        reg_digest = _digest_bytes(_CARRIER_REGISTRY_DOMAIN, take!(io))
        return new(Tuple(list), reg_digest)
    end
end

function _lookup_issuer_entry(registry::_ClosedIssuerRegistry, spec::_OriginIssuerSpec)
    for entry in registry.entries
        entry.spec == spec && return entry
    end
    return nothing
end

struct _OriginReceiptSeal end
const _ORIGIN_RECEIPT_SEAL = _OriginReceiptSeal()

"""Technical verification receipt from a reviewed issuer verifier.

Proves schema/parameter/dependency verification under a specific registry & trust profile;
does NOT by itself prove mathematical set existence or grant carrier authority.
"""
struct _OriginVerificationReceipt
    spec::_OriginIssuerSpec
    origin_id::SemanticDigest
    parameter_digest::SemanticDigest
    dependencies_digest::SemanticDigest
    parent_digest::SemanticDigest
    trust_profile_digest::SemanticDigest
    verifier_version::String
    registry_digest::SemanticDigest
    issuer_extracted_refs::Tuple{Vararg{DeclarationRef}}
    digest::SemanticDigest

    function _OriginVerificationReceipt(spec::_OriginIssuerSpec,
            origin_id::SemanticDigest, parameter_digest::SemanticDigest,
            dependencies_digest::SemanticDigest, parent_digest::SemanticDigest,
            trust_profile_digest::SemanticDigest, verifier_version::String,
            registry_digest::SemanticDigest,
            issuer_extracted_refs::Tuple{Vararg{DeclarationRef}},
            digest::SemanticDigest, seal::_OriginReceiptSeal)
        seal === _ORIGIN_RECEIPT_SEAL || throw(ArgumentError("invalid origin receipt seal"))
        expected = _receipt_digest(spec, origin_id, parameter_digest, dependencies_digest,
            parent_digest, trust_profile_digest, verifier_version, registry_digest,
            issuer_extracted_refs)
        digest == expected || throw(ArgumentError("invalid origin receipt digest"))
        return new(spec, origin_id, parameter_digest, dependencies_digest, parent_digest,
            trust_profile_digest, verifier_version, registry_digest,
            issuer_extracted_refs, digest)
    end
end

function _receipt_digest(spec::_OriginIssuerSpec, origin_id::SemanticDigest,
        parameter_digest::SemanticDigest, dependencies_digest::SemanticDigest,
        parent_digest::SemanticDigest, trust_profile_digest::SemanticDigest,
        verifier_version::String, registry_digest::SemanticDigest,
        issuer_extracted_refs::Tuple{Vararg{DeclarationRef}})
    return _hash_fields(_CARRIER_RECEIPT_DOMAIN,
        _issuer_spec_digest(spec).hex, origin_id.hex, parameter_digest.hex,
        dependencies_digest.hex, parent_digest.hex, trust_profile_digest.hex,
        verifier_version, registry_digest.hex,
        _refs_digest("SetSemantics/OriginExtractedRefs/v1", issuer_extracted_refs).hex)
end

"""Run the reviewed verifier registered for exact `descriptor.issuer_spec`."""
function _verify_carrier_origin(registry::_ClosedIssuerRegistry,
        descriptor::_CarrierOriginDescriptor)
    descriptor.provenance === _LOCAL_WITNESS_CARRIER && throw(ArgumentError(
        "LOCAL_WITNESS_CARRIER cannot be verified on the persistent origin route"))
    entry = _lookup_issuer_entry(registry, descriptor.issuer_spec)
    entry === nothing && throw(ArgumentError(
        "unregistered issuer spec: $(descriptor.issuer_spec)"))
    entry.active || throw(ArgumentError(
        "issuer capability is revoked or inactive: $(entry.capability_id)"))
    # Integrity check payload before invoking verifier
    _parameter_payload(descriptor.parameter)
    result = entry.verifier(descriptor)
    if !(result isa NamedTuple && haskey(result, :ok) && haskey(result, :extracted_refs))
        throw(ArgumentError("issuer verifier returned invalid result contract"))
    end
    result.ok === true || throw(ArgumentError(
        "issuer verification failed (invalid payload or hidden dependency)"))
    extracted = _canonical_refs(result.extracted_refs)
    for ref in extracted
        ref in descriptor.dependencies || throw(ArgumentError(
            "hidden dependency detected: $(ref.semantic_id) not in descriptor dependencies"))
    end
    origin_id = _structural_origin_id(descriptor)
    pdigest = _parameter_digest(descriptor.parameter)
    ddigest = _refs_digest("SetSemantics/OriginDeps/v1", descriptor.dependencies)
    rdigest = _receipt_digest(entry.spec, origin_id, pdigest, ddigest,
        descriptor.parent_digest, entry.trust_profile_digest,
        entry.verifier_version, registry.digest, extracted)
    return _OriginVerificationReceipt(entry.spec, origin_id, pdigest, ddigest,
        descriptor.parent_digest, entry.trust_profile_digest,
        entry.verifier_version, registry.digest, extracted, rdigest, _ORIGIN_RECEIPT_SEAL)
end

# ---------------------------------------------------------------------------
# Layer 5: RIF Adapter (Core Dependency Extraction)
# ---------------------------------------------------------------------------

"""Build an `_OriginParameterArtifact` from a canonical `_RangeIndependentFamilyDescriptor`.

Recomputes `_rif_derived_dependencies` from the RIF syntax and resolves each
referenced declaration in `theory` to its exact `DeclarationRef`.
"""
function _rif_parameter_artifact(theory::TheorySnapshot,
        rif::_RangeIndependentFamilyDescriptor,
        schema::AbstractString, version::Integer;
        issuer_refs::Tuple{Vararg{DeclarationRef}}=())
    _rif_session_local(rif) && throw(ArgumentError(
        "session-local RIF descriptor cannot enter persistent origin parameter"))
    rif.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "RIF foundation does not match theory foundation"))
    rif.parent_digest == theory.digest || throw(ArgumentError(
        "RIF parent digest does not match theory digest"))
    derived_ids = _rif_derived_dependencies(rif.body, rif.membership_requirements,
        rif.respectfulness_requirements, rif.index_carrier)
    resolved = DeclarationRef[]
    for id in derived_ids
        found = nothing
        for entry in theory_entries(theory)
            if semantic_id(entry.declaration) == id
                found = declaration_ref(entry.declaration)
                break
            end
        end
        found === nothing && throw(ArgumentError(
            "RIF dependency $id is not admitted in parent theory"))
        push!(resolved, found)
    end
    payload = _encode_rif_descriptor(rif)
    return _OriginParameterArtifact(schema, version, payload,
        _canonical_refs(resolved), _canonical_refs(issuer_refs))
end

"""Reviewed deterministic verifier for RIF-backed parameter payloads."""
function _rif_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    rif = try
        _parse_rif_descriptor(payload)
    catch
        return (ok=false, extracted_refs=())
    end
    _rif_session_local(rif) && return (ok=false, extracted_refs=())
    rif.foundation_digest == descriptor.foundation_digest ||
        return (ok=false, extracted_refs=())
    rif.parent_digest == descriptor.parent_digest ||
        return (ok=false, extracted_refs=())
    rif.equality_interpretation == descriptor.equality_interpretation ||
        return (ok=false, extracted_refs=())
    derived_ids = _rif_derived_dependencies(rif.body, rif.membership_requirements,
        rif.respectfulness_requirements, rif.index_carrier)
    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    extracted = DeclarationRef[]
    for id in derived_ids
        haskey(core_id_map, id) || return (ok=false, extracted_refs=())
        push!(extracted, core_id_map[id])
    end
    return (ok=true, extracted_refs=Tuple(extracted))
end

# ---------------------------------------------------------------------------
# Layer 6: Mathematical Existence Basis (Strict Separation from Dep Check)
# ---------------------------------------------------------------------------

abstract type _AbstractCarrierExistenceBasis end

struct _ExistenceBasisSeal end
const _EXISTENCE_BASIS_SEAL = _ExistenceBasisSeal()

"""Controlled assumption / fixture existence basis.

Always results in `Assumed` verification class; never `KernelChecked` or `AdmissionChecked`.
"""
struct _AssumedExistenceBasis <: _AbstractCarrierExistenceBasis
    origin_id::SemanticDigest
    foundation_digest::SemanticDigest
    capability_id::String
    assumption_note::String
    digest::SemanticDigest

    function _AssumedExistenceBasis(origin_id::SemanticDigest,
            foundation_digest::SemanticDigest, capability_id::AbstractString,
            assumption_note::AbstractString, digest::SemanticDigest,
            seal::_ExistenceBasisSeal)
        seal === _EXISTENCE_BASIS_SEAL || throw(ArgumentError("invalid existence basis seal"))
        cap = _validate_nonempty_utf8(capability_id, "capability id")
        note = _validate_nonempty_utf8(assumption_note, "assumption note")
        expected = _hash_fields(_CARRIER_EXISTENCE_DOMAIN, "ASSUMED",
            origin_id.hex, foundation_digest.hex, cap, note)
        digest == expected || throw(ArgumentError("invalid existence basis digest"))
        return new(origin_id, foundation_digest, cap, note, digest)
    end
end

function _assume_carrier_existence(descriptor::_CarrierOriginDescriptor,
        capability_id::AbstractString, assumption_note::AbstractString)
    origin_id = _structural_origin_id(descriptor)
    cap = _validate_nonempty_utf8(capability_id, "capability id")
    note = _validate_nonempty_utf8(assumption_note, "assumption note")
    digest = _hash_fields(_CARRIER_EXISTENCE_DOMAIN, "ASSUMED",
        origin_id.hex, descriptor.foundation_digest.hex, cap, note)
    return _AssumedExistenceBasis(origin_id, descriptor.foundation_digest,
        cap, note, digest, _EXISTENCE_BASIS_SEAL)
end

const _ALLOWED_FOUNDATION_AXIOM_RULES = (
    :FunctionalReplacement,
    :ExactUnion,
    :Extensionality,
    :BoundedSeparation,
    :ParameterizedSeparation,
    :Pairing,
    :UniqueChoice,
)
const _ALLOWED_FOUNDATION_CONSTRUCTION_KINDS = (
    :FunctionalReplacement,
    :ExactUnion,
    :FunctionalFamilySupport,
    :BoundedSeparation,
    :CartesianProduct,
    :FunctionalRelationMap,
    :QuotientCarrier,
)
const _ALLOWED_FOUNDATION_CONTRACT_MODES = (
    :EXACT_IMAGE,
    :EXACT_UNION,
    :EXACT_SEPARATION,
    :EXACT_PRODUCT,
    :STRICT_UNIQUE_EXISTENCE,
)

function _foundation_existence_basis_digest(origin_id::SemanticDigest,
        foundation_digest::SemanticDigest, parent_digest::SemanticDigest,
        capability_id::String, capability_digest::SemanticDigest,
        construction_kind::Symbol, contract_mode::Symbol,
        axiom_rules::Tuple{Vararg{Symbol}},
        equality_interpretation::_RIFEqualityInterpretationID,
        premise_refs::Tuple{Vararg{DeclarationRef}},
        premise_assumptions::Tuple{Vararg{AdmissionAssumptionRef}},
        construction_digest::SemanticDigest)
    io = IOBuffer()
    for field in ("FOUNDATION_DERIVED", origin_id.hex, foundation_digest.hex,
            parent_digest.hex, capability_id, capability_digest.hex,
            string(construction_kind), string(contract_mode),
            join((string(r) for r in axiom_rules), ","),
            equality_interpretation.id,
            _refs_digest("SetSemantics/FoundationPremiseRefs/v1", premise_refs).hex,
            construction_digest.hex)
        _write_string!(io, field)
    end
    _wu32(io, length(premise_assumptions))
    for a in premise_assumptions
        _write_string!(io, a.entry_digest.hex)
        _write_string!(io, a.label)
        _write_string!(io, a.digest.hex)
    end
    return _digest_bytes(_CARRIER_EXISTENCE_DOMAIN, take!(io))
end

"""Reviewed foundation-derived carrier existence basis (Campaign 3B1-F).

Sealed: can only be constructed through the reviewed foundation construction
verification path. Binds exact origin, foundation, parent theory, capability,
construction contract, axiom rules, equality interpretation, T0 premise refs,
inherited assumptions, and construction certificate digest.
"""
struct _FoundationDerivedExistenceBasis <: _AbstractCarrierExistenceBasis
    origin_id::SemanticDigest
    foundation_digest::SemanticDigest
    parent_digest::SemanticDigest
    capability_id::String
    capability_digest::SemanticDigest
    construction_kind::Symbol
    contract_mode::Symbol
    axiom_rules::Tuple{Vararg{Symbol}}
    equality_interpretation::_RIFEqualityInterpretationID
    premise_refs::Tuple{Vararg{DeclarationRef}}
    premise_assumptions::Tuple{Vararg{AdmissionAssumptionRef}}
    construction_digest::SemanticDigest
    digest::SemanticDigest

    function _FoundationDerivedExistenceBasis(origin_id::SemanticDigest,
            foundation_digest::SemanticDigest, parent_digest::SemanticDigest,
            capability_id::AbstractString, capability_digest::SemanticDigest,
            construction_kind::Symbol, contract_mode::Symbol,
            axiom_rules::Tuple{Vararg{Symbol}},
            equality_interpretation::_RIFEqualityInterpretationID,
            premise_refs::Tuple{Vararg{DeclarationRef}},
            premise_assumptions::Tuple{Vararg{AdmissionAssumptionRef}},
            construction_digest::SemanticDigest, digest::SemanticDigest,
            seal::_ExistenceBasisSeal)
        seal === _EXISTENCE_BASIS_SEAL || throw(ArgumentError("invalid existence basis seal"))
        cap = _validate_nonempty_utf8(capability_id, "capability id")
        construction_kind in _ALLOWED_FOUNDATION_CONSTRUCTION_KINDS || throw(ArgumentError(
            "unsupported foundation construction kind: $construction_kind"))
        contract_mode in _ALLOWED_FOUNDATION_CONTRACT_MODES || throw(ArgumentError(
            "foundation existence basis requires an exact construction contract mode; got $contract_mode"))
        isempty(axiom_rules) && throw(ArgumentError(
            "foundation existence basis must declare at least one reviewed axiom rule"))
        for rule in axiom_rules
            rule in _ALLOWED_FOUNDATION_AXIOM_RULES || throw(ArgumentError(
                "disallowed or unknown foundation axiom rule: $rule"))
        end
        crefs = _canonical_refs(premise_refs)
        cassumptions = Tuple(sort!(collect(premise_assumptions);
            by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))
        expected = _foundation_existence_basis_digest(origin_id, foundation_digest,
            parent_digest, cap, capability_digest, construction_kind, contract_mode,
            axiom_rules, equality_interpretation, crefs, cassumptions, construction_digest)
        digest == expected || throw(ArgumentError("invalid foundation existence basis digest"))
        return new(origin_id, foundation_digest, parent_digest, cap, capability_digest,
            construction_kind, contract_mode, axiom_rules, equality_interpretation,
            crefs, cassumptions, construction_digest, digest)
    end
end

# ---------------------------------------------------------------------------
# Layer 7: Constructed Carrier Declaration & Staged TheorySnapshot Admission
# ---------------------------------------------------------------------------

struct _ConstructedCarrierSeal end
const _CONSTRUCTED_CARRIER_SEAL = _ConstructedCarrierSeal()

"""Internal declaration for a foundation-constructed carrier admitted into TheorySnapshot.

Distinct from `SetDeclaration` (cannot be downgraded to primitive SetDeclaration) and
rejected by formal `TheoryBundle` export to prevent provenance loss.
"""
struct _ConstructedCarrierDeclaration <: AbstractCarrierDeclaration
    semantic_key::String
    display_name::String
    element_kind::FormalKind
    equality_interpretation::_RIFEqualityInterpretationID
    origin_id::SemanticDigest
    parent_digest::SemanticDigest
    issuer_spec::_OriginIssuerSpec
    provenance::_CarrierOriginProvenance
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function _ConstructedCarrierDeclaration(key::String, name::String,
            kind::FormalKind, eq_interp::_RIFEqualityInterpretationID,
            origin_id::SemanticDigest, parent_digest::SemanticDigest,
            issuer_spec::_OriginIssuerSpec, provenance::_CarrierOriginProvenance,
            dependency_refs::Tuple{Vararg{DeclarationRef}},
            sem_id::String, foundation_digest::SemanticDigest,
            digest::SemanticDigest, seal::_ConstructedCarrierSeal)
        seal === _CONSTRUCTED_CARRIER_SEAL || throw(ArgumentError("invalid constructed carrier seal"))
        _research_text(key, name)
        _require_term_kind(kind)
        provenance === _FOUNDATION_CONSTRUCTED_CARRIER || throw(ArgumentError(
            "constructed carrier declaration requires FOUNDATION_CONSTRUCTED_CARRIER provenance"))
        foundation_digest == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        return new(key, name, kind, eq_interp, origin_id, parent_digest,
            issuer_spec, provenance, dependency_refs, sem_id, foundation_digest, digest)
    end
end

semantic_key(d::_ConstructedCarrierDeclaration) = d.semantic_key
display_name(d::_ConstructedCarrierDeclaration) = d.display_name
semantic_id(d::_ConstructedCarrierDeclaration) = d.semantic_id
_declaration_foundation(d::_ConstructedCarrierDeclaration) = d.foundation_digest
dependencies(d::_ConstructedCarrierDeclaration) = d.dependency_refs
_declaration_digest(d::_ConstructedCarrierDeclaration) = d.digest
semantic_digest(d::_ConstructedCarrierDeclaration) = d.digest
declaration_ref(d::_ConstructedCarrierDeclaration) = DeclarationRef(d.semantic_id, d.digest)
portability(::_ConstructedCarrierDeclaration) = Portable
is_portable(::_ConstructedCarrierDeclaration) = true
_is_set_declaration(::_ConstructedCarrierDeclaration) = true
_is_provisional_obligation_candidate(::_ConstructedCarrierDeclaration) = true

element_kind(d::_ConstructedCarrierDeclaration) = d.element_kind
formal_symbol(d::_ConstructedCarrierDeclaration) = DeclaredConstantTerm(d.semantic_id, SetKind)

function required_obligations(d::_ConstructedCarrierDeclaration)
    laws = setoid_law_formulas(formal_symbol(d); element_kind=d.element_kind)
    return (("setoid.reflexivity", laws.reflexive),
            ("setoid.symmetry", laws.symmetric),
            ("setoid.transitivity", laws.transitive))
end
required_obligations(::TheorySnapshot, d::_ConstructedCarrierDeclaration) =
    required_obligations(d)

function _obligation_formula(theory::TheorySnapshot,
        candidate::_ConstructedCarrierDeclaration, label::String)
    for (known_label, formula) in required_obligations(theory, candidate)
        known_label == label && return formula
    end
    throw(ArgumentError("unknown obligation label: $label"))
end

function assume_obligation(theory::TheorySnapshot,
        candidate::_ConstructedCarrierDeclaration, label::AbstractString)
    name = String(label)
    formula = _obligation_formula(theory, candidate, name)
    ref = declaration_ref(candidate)
    digest = _assumed_obligation_digest(ref, name, formula, theory.profile.digest)
    return AssumedObligation(ref, name, formula, theory.profile.digest,
        digest, _OBLIGATION_SEAL)
end

function prove_obligation(theory::TheorySnapshot,
        candidate::_ConstructedCarrierDeclaration, label::AbstractString,
        proof::CheckedProofArtifact)
    name = String(label)
    formula = _obligation_formula(theory, candidate, name)
    proof.checking_theory_digest == theory.digest ||
        throw(ArgumentError("obligation proof checking theory mismatch"))
    proof.provisional_candidate !== nothing &&
        declaration_ref(proof.provisional_candidate) == declaration_ref(candidate) ||
        throw(ArgumentError("obligation proof provisional candidate mismatch"))
    semantic_digest(proof.target) == semantic_digest(formula) ||
        throw(ArgumentError("obligation proof target mismatch"))
    digest = _proven_obligation_digest(declaration_ref(candidate), name, formula, proof)
    return ProvenObligation(declaration_ref(candidate), name, formula, proof,
        digest, _OBLIGATION_SEAL)
end

function _validate_constructed_obligations(theory::TheorySnapshot,
        candidate::_ConstructedCarrierDeclaration, evidence::Tuple)
    required = required_obligations(theory, candidate)
    length(evidence) == length(required) || throw(ArgumentError("missing carrier setoid obligation"))
    for (index, (label, formula)) in enumerate(required)
        item = evidence[index]
        (item isa AssumedObligation || item isa ProvenObligation) ||
            throw(ArgumentError("foreign obligation evidence"))
        item.candidate == declaration_ref(candidate) ||
            throw(ArgumentError("wrong obligation candidate"))
        item.label == label || throw(ArgumentError("wrong or duplicate obligation label"))
        semantic_digest(item.formula) == semantic_digest(formula) ||
            throw(ArgumentError("wrong obligation formula"))
        if item isa AssumedObligation
            item.foundation_digest == theory.profile.digest ||
                throw(ArgumentError("wrong obligation foundation"))
            item.digest == _assumed_obligation_digest(item.candidate, item.label,
                item.formula, item.foundation_digest) || throw(ArgumentError("invalid assumption"))
        else
            item.proof.checking_theory_digest == theory.digest ||
                throw(ArgumentError("obligation proof parent mismatch"))
            checked_proof(theory, item.formula, item.proof.premises,
                item.proof.certificate; candidate=candidate).digest == item.proof.digest ||
                throw(ArgumentError("invalid obligation proof"))
            item.digest == _proven_obligation_digest(item.candidate, item.label,
                item.formula, item.proof) || throw(ArgumentError("invalid proven obligation"))
        end
    end
    return nothing
end

function _validate_origin_prerequisites(theory::TheorySnapshot,
        descriptor::_CarrierOriginDescriptor)
    descriptor.provenance === _FOUNDATION_CONSTRUCTED_CARRIER || throw(ArgumentError(
        "constructed carrier admission requires FOUNDATION_CONSTRUCTED_CARRIER provenance"))
    descriptor.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "origin descriptor foundation mismatch"))
    descriptor.parent_digest == theory.digest || throw(ArgumentError(
        "stale or foreign parent theory digest"))
    _contains_semantic_key(theory, descriptor.declaration_key) &&
        throw(DuplicateSemanticKeyError(descriptor.declaration_key))
    sem_id, digest = _carrier_identity(descriptor)
    self_ref = DeclarationRef(sem_id, digest)
    for dep in descriptor.dependencies
        dep == self_ref && throw(ArgumentError("self-supporting carrier dependency rejected"))
        lookup(theory, dep) # throws UnknownDeclarationReferenceError if missing in T0
    end
    return (sem_id, digest)
end

"""Construct a provisional `_ConstructedCarrierDeclaration` candidate for obligation checking."""
function _constructed_carrier_candidate(theory::TheorySnapshot,
        descriptor::_CarrierOriginDescriptor,
        display_name::AbstractString=descriptor.declaration_key)
    sem_id, digest = _validate_origin_prerequisites(theory, descriptor)
    return _ConstructedCarrierDeclaration(
        descriptor.declaration_key, String(display_name),
        descriptor.element_kind, descriptor.equality_interpretation,
        _structural_origin_id(descriptor), descriptor.parent_digest,
        descriptor.issuer_spec, descriptor.provenance, descriptor.dependencies,
        sem_id, theory.profile.digest, digest, _CONSTRUCTED_CARRIER_SEAL)
end

struct _ConstructedCarrierAdmissionEvidence
    descriptor::_CarrierOriginDescriptor
    receipt::_OriginVerificationReceipt
    existence_basis::_AbstractCarrierExistenceBasis
    obligations::Tuple{Vararg{AbstractObligationEvidence}}
    registry_digest::SemanticDigest
end

function _validate_existence_basis(basis::_AbstractCarrierExistenceBasis,
        origin_id::SemanticDigest, foundation_digest::SemanticDigest,
        expected_capability_id::Union{Nothing,String}=nothing;
        parent_theory::Union{Nothing,TheorySnapshot}=nothing,
        expected_equality_interpretation::Union{Nothing,_RIFEqualityInterpretationID}=nothing,
        self_ref::Union{Nothing,DeclarationRef}=nothing)
    if basis isa _AssumedExistenceBasis
        expected_digest = _hash_fields(_CARRIER_EXISTENCE_DOMAIN, "ASSUMED",
            basis.origin_id.hex, basis.foundation_digest.hex,
            basis.capability_id, basis.assumption_note)
        basis.digest == expected_digest || throw(ArgumentError(
            "invalid existence basis digest"))
        basis.origin_id == origin_id || throw(ArgumentError(
            "existence basis does not match descriptor origin id"))
        basis.foundation_digest == foundation_digest || throw(ArgumentError(
            "existence basis foundation mismatch"))
        if expected_capability_id !== nothing
            basis.capability_id == expected_capability_id || throw(ArgumentError(
                "existence basis capability does not match registered issuer"))
        end
        return nothing
    elseif basis isa _FoundationDerivedExistenceBasis
        expected_digest = _foundation_existence_basis_digest(
            basis.origin_id, basis.foundation_digest, basis.parent_digest,
            basis.capability_id, basis.capability_digest, basis.construction_kind,
            basis.contract_mode, basis.axiom_rules, basis.equality_interpretation,
            basis.premise_refs, basis.premise_assumptions, basis.construction_digest)
        basis.digest == expected_digest || throw(ArgumentError(
            "invalid foundation existence basis digest"))
        basis.origin_id == origin_id || throw(ArgumentError(
            "foundation existence basis does not match descriptor origin id"))
        basis.foundation_digest == foundation_digest || throw(ArgumentError(
            "foundation existence basis foundation mismatch"))
        if expected_capability_id !== nothing
            basis.capability_id == expected_capability_id || throw(ArgumentError(
                "foundation existence basis capability does not match registered issuer"))
        end
        if expected_equality_interpretation !== nothing
            basis.equality_interpretation == expected_equality_interpretation ||
                throw(ArgumentError(
                    "foundation existence basis equality interpretation mismatch"))
        end
        if parent_theory !== nothing
            basis.parent_digest == parent_theory.digest || throw(ArgumentError(
                "foundation existence basis parent theory digest mismatch"))
            for pref in basis.premise_refs
                if self_ref !== nothing && pref == self_ref
                    throw(ArgumentError("self-supporting foundation premise rejected"))
                end
                lookup(parent_theory, pref)
            end
        end
        return nothing
    end
    throw(ArgumentError(
        "unsupported or unverified carrier existence basis type: $(typeof(basis))"))
end

function _constructed_carrier_admission(candidate::_ConstructedCarrierDeclaration,
        parent::SemanticDigest, evidence::_ConstructedCarrierAdmissionEvidence)
    basis = evidence.existence_basis
    (basis isa _AssumedExistenceBasis || basis isa _FoundationDerivedExistenceBasis) ||
        throw(ArgumentError(
            "unsupported or unverified carrier existence basis type: $(typeof(basis))"))
    has_assumed_existence = basis isa _AssumedExistenceBasis
    has_assumed_premise = (basis isa _FoundationDerivedExistenceBasis) &&
        !isempty(basis.premise_assumptions)
    is_assumed = has_assumed_existence || has_assumed_premise ||
        any(item -> item isa AssumedObligation, evidence.obligations)
    class = is_assumed ? Assumed : AdmissionChecked
    io = IOBuffer()
    _write_string!(io, _structural_origin_id(evidence.descriptor).hex)
    _write_string!(io, evidence.receipt.digest.hex)
    _write_string!(io, evidence.existence_basis.digest.hex)
    _write_string!(io, evidence.registry_digest.hex)
    for item in evidence.obligations
        _write_string!(io, item.label)
        _write_string!(io, item.digest.hex)
    end
    evidence_digest = _digest_bytes("SetSemantics/ConstructedCarrierAdmissionEvidence/v1",
        take!(io))
    ref = declaration_ref(candidate)
    return AdmissionArtifact(ref, parent, class, evidence_digest,
        _admission_digest(ref, parent, class, evidence_digest),
        _ADMISSION_ARTIFACT_SEAL, evidence)
end

function _validate_declaration_parent(theory::TheorySnapshot,
        declaration::_ConstructedCarrierDeclaration)
    declaration.parent_digest == theory.digest || throw(ArgumentError(
        "constructed carrier parent digest mismatch"))
    declaration.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "constructed carrier foundation mismatch"))
    self_ref = declaration_ref(declaration)
    for dep in declaration.dependency_refs
        dep == self_ref && throw(ArgumentError("self-supporting carrier dependency"))
        lookup(theory, dep)
    end
    return nothing
end

function _admission_matches(declaration::_ConstructedCarrierDeclaration,
        admission::AdmissionArtifact)
    ev = admission.evidence
    ev isa _ConstructedCarrierAdmissionEvidence || return false
    try
        return semantic_digest(admission) == semantic_digest(
            _constructed_carrier_admission(declaration, admission.parent_theory_digest, ev))
    catch
        return false
    end
end

function _validate_admission_parent(theory::TheorySnapshot,
        declaration::_ConstructedCarrierDeclaration, admission::AdmissionArtifact)
    ev = admission.evidence
    ev isa _ConstructedCarrierAdmissionEvidence || throw(ArgumentError(
        "missing constructed carrier admission evidence"))
    _validate_origin_prerequisites(theory, ev.descriptor)
    origin_id = _structural_origin_id(ev.descriptor)
    origin_id == declaration.origin_id || throw(ArgumentError("origin id mismatch"))
    ev.receipt.origin_id == origin_id || throw(ArgumentError("receipt origin id mismatch"))
    ev.receipt.parent_digest == theory.digest || throw(ArgumentError("receipt parent mismatch"))
    ev.receipt.spec == ev.descriptor.issuer_spec || throw(ArgumentError("receipt issuer mismatch"))
    ev.receipt.parameter_digest == _parameter_digest(ev.descriptor.parameter) ||
        throw(ArgumentError("receipt parameter digest mismatch"))
    ev.receipt.dependencies_digest == _refs_digest("SetSemantics/OriginDeps/v1",
        ev.descriptor.dependencies) || throw(ArgumentError("receipt dependencies digest mismatch"))
    _validate_existence_basis(ev.existence_basis, origin_id, theory.profile.digest;
        parent_theory=theory,
        expected_equality_interpretation=ev.descriptor.equality_interpretation,
        self_ref=declaration_ref(declaration))
    _validate_constructed_obligations(theory, declaration, ev.obligations)
    return nothing
end

function _revalidate_foundation_basis_capability(
        ::_FoundationDerivedExistenceBasis,
        ::_CarrierOriginDescriptor,
        ::_RegisteredIssuerEntry,
        cap_registry)
    throw(ArgumentError(
        "foundation-derived existence basis requires an explicit _FoundationCapabilityRegistry for revalidation"))
end

"""Staged T0 -> T1 admission of a foundation-constructed carrier.

Defensively re-runs the registered issuer verifier, validates mathematical existence basis
(including explicit foundation capability registry revalidation for foundation-derived bases),
checks T0 prerequisites & acyclicity, validates per-carrier setoid obligations, and
commits atomically into `TheorySnapshot`.
"""
function _admit_constructed_carrier(theory::TheorySnapshot,
        descriptor::_CarrierOriginDescriptor,
        receipt::_OriginVerificationReceipt,
        existence_basis::_AbstractCarrierExistenceBasis,
        obligations::Tuple,
        registry::_ClosedIssuerRegistry;
        display_name::AbstractString=descriptor.declaration_key,
        cap_registry=nothing)
    # 1. T0 prerequisites & candidate construction
    candidate = _constructed_carrier_candidate(theory, descriptor, display_name)
    # 2. Defensive issuer re-verification (never trust caller-supplied receipt alone)
    fresh_receipt = _verify_carrier_origin(registry, descriptor)
    receipt.digest == fresh_receipt.digest || throw(ArgumentError(
        "supplied receipt does not match defensive issuer re-verification"))
    # 3. Validate mathematical existence basis (fail-closed)
    origin_id = _structural_origin_id(descriptor)
    entry = _lookup_issuer_entry(registry, descriptor.issuer_spec)
    entry !== nothing || throw(ArgumentError("existence basis capability does not match registered issuer"))
    _validate_existence_basis(existence_basis, origin_id, theory.profile.digest,
        entry.capability_id;
        parent_theory=theory,
        expected_equality_interpretation=descriptor.equality_interpretation,
        self_ref=declaration_ref(candidate))
    if existence_basis isa _FoundationDerivedExistenceBasis
        _revalidate_foundation_basis_capability(existence_basis, descriptor, entry, cap_registry)
    end
    # 4. Validate per-carrier setoid obligations
    _validate_constructed_obligations(theory, candidate, obligations)
    # 5. Atomic TheorySnapshot commit (T0 -> T1)
    ev = _ConstructedCarrierAdmissionEvidence(descriptor, fresh_receipt,
        existence_basis, Tuple{Vararg{AbstractObligationEvidence}}(obligations),
        registry.digest)
    admission = _constructed_carrier_admission(candidate, theory.digest, ev)
    return _extend_checked_entry(theory, candidate, admission), candidate
end

# Authority firewall: reject any non-descriptor / missing-receipt / raw-term admission attempt
_admit_constructed_carrier(::TheorySnapshot, ::Any, ::Any, ::Any, ::Any, ::_ClosedIssuerRegistry; kwargs...) =
    throw(ArgumentError("invalid constructed carrier admission arguments"))

"""Defensive portable replay of an encoded carrier-origin descriptor into `parent_theory`."""
function _replay_constructed_carrier(parent_theory::TheorySnapshot,
        encoded_descriptor::AbstractVector{UInt8},
        existence_basis::_AbstractCarrierExistenceBasis,
        obligations::Tuple,
        registry::_ClosedIssuerRegistry;
        display_name::AbstractString="",
        cap_registry=nothing,
        limits::ReplayLimits=ReplayLimits())
    descriptor = _parse_carrier_origin_descriptor(encoded_descriptor; limits=limits)
    name = isempty(display_name) ? descriptor.declaration_key : display_name
    receipt = _verify_carrier_origin(registry, descriptor)
    return _admit_constructed_carrier(parent_theory, descriptor, receipt,
        existence_basis, obligations, registry;
        display_name=name, cap_registry=cap_registry)
end

# ---------------------------------------------------------------------------
# Layer 8: Unified Carrier-Origin Provenance Query
# ---------------------------------------------------------------------------

struct _CarrierOriginProvenanceSummary
    declaration::DeclarationRef
    provenance::_CarrierOriginProvenance
    origin_id::SemanticDigest
    issuer_spec::_OriginIssuerSpec
    dependencies::Tuple{Vararg{DeclarationRef}}
    existence_basis_class::Symbol
    capability_id::String
    verification::VerificationClass
    registry_digest::SemanticDigest
    obligation_labels::Tuple{Vararg{String}}
end

function _carrier_origin_provenance(theory::TheorySnapshot,
        declaration::_ConstructedCarrierDeclaration)
    ref = declaration_ref(declaration)
    entry = _entry_for(theory, ref)
    ev = entry.admission.evidence::_ConstructedCarrierAdmissionEvidence
    basis_class = if ev.existence_basis isa _AssumedExistenceBasis
        :ASSUMED_EXISTENCE
    elseif ev.existence_basis isa _FoundationDerivedExistenceBasis
        :FOUNDATION_DERIVED_EXISTENCE
    else
        throw(ArgumentError("unsupported or unverified carrier existence basis type"))
    end
    labels = Tuple(item.label for item in ev.obligations)
    return _CarrierOriginProvenanceSummary(
        ref, declaration.provenance, declaration.origin_id, declaration.issuer_spec,
        declaration.dependency_refs, basis_class, ev.existence_basis.capability_id,
        entry.admission.verification, ev.registry_digest, labels)
end

_admission_obligations(ev::_ConstructedCarrierAdmissionEvidence) = ev.obligations

function admission_assumption_refs(theory::TheorySnapshot,
        candidate::_ConstructedCarrierDeclaration)
    cursor = theory
    while cursor.added !== nothing
        entry = cursor.added::TheoryEntry
        if declaration_ref(entry.declaration) == declaration_ref(candidate)
            ev = entry.admission.evidence::_ConstructedCarrierAdmissionEvidence
            return Tuple(AdmissionAssumptionRef(entry.digest, item.label,
                item.digest) for item in ev.obligations if
                item isa AssumedObligation)
        end
        cursor = cursor.parent::TheorySnapshot
    end
    throw(UnknownDeclarationReferenceError(declaration_ref(candidate)))
end
