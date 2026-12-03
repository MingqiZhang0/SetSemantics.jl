# Campaign 3B1-RP production-path prototype: range-independent family descriptor
# over the canonical formal IR. Internal only. The descriptor is plain syntax:
# it is not a FormalTerm, carries no authority fields, and grants no admission.

"""Schema tag bound into the dedicated descriptor envelope (PROTOTYPE_INTERNAL_V1)."""
const _RIF_DESCRIPTOR_SCHEMA = "SetSemanticsRIFDescriptor"
const _RIF_DESCRIPTOR_VERSION = 0x01
const _RIF_DESCRIPTOR_DIGEST_DOMAIN = "SetSemantics/RangeIndependentFamilyDescriptor/v1"

"""Smallest internal identity record for an equality interpretation.

Shape validation only. The id names an interpretation; it does not prove
respectfulness and is not equated with contextual setoid equality (RIR-EQ-06).
Semantic validation of interpretations is deferred to campaign 3B1-F.
"""
struct _RIFEqualityInterpretationID
    id::String

    function _RIFEqualityInterpretationID(id::AbstractString)
        value = String(id)
        isempty(value) && throw(ArgumentError(
            "an equality interpretation id cannot be empty"))
        isvalid(value) || throw(ArgumentError(
            "an equality interpretation id must be valid UTF-8"))
        all(character -> !isspace(character) && !iscntrl(character), value) ||
            throw(ArgumentError(
                "an equality interpretation id cannot contain whitespace or control characters"))
        return new(value)
    end
end

Base.:(==)(left::_RIFEqualityInterpretationID, right::_RIFEqualityInterpretationID) =
    left.id == right.id
Base.isequal(left::_RIFEqualityInterpretationID, right::_RIFEqualityInterpretationID) =
    isequal(left.id, right.id)
Base.hash(id::_RIFEqualityInterpretationID, seed::UInt) = hash(id.id, seed)

# Free open de Bruijn coordinates at top level, using the existing binder-depth
# walker. An index of 0 refers to the descriptor's implicit index binder.
function _rif_open_bound_indices(node::_FormalIRNode)
    indices = Int[]
    for variable in free_variables(node)
        if variable isa Tuple && length(variable) == 3 && variable[1] === :bound
            push!(indices, variable[2]::Int)
        end
    end
    return indices
end

function _rif_syntax_session_local(body::FormalTerm, membership_requirements)
    is_portable(body) || return true
    any(index -> index >= 1, _rif_open_bound_indices(body)) && return true
    for requirement in membership_requirements
        is_portable(requirement) || return true
        any(index -> index >= 1, _rif_open_bound_indices(requirement)) && return true
    end
    return false
end

"""Recompute the dependency manifest from descriptor syntax; never caller-authoritative."""
function _rif_derived_dependencies(body::FormalTerm, membership_requirements,
        respectfulness_requirements, index_carrier::DeclarationRef)
    ids = Set{String}(declaration_ids(body))
    for requirement in membership_requirements
        union!(ids, declaration_ids(requirement))
    end
    push!(ids, index_carrier.semantic_id)
    union!(ids, respectfulness_requirements)
    return Tuple(sort!(collect(ids)))
end

"""A range-independent family descriptor over the canonical formal IR.

The body is interpreted under one implicit binder `BV0 : index_kind`, exactly as
`FormalSetFamily.body` is interpreted under its index binder. The descriptor is
pure syntax: it is not a `FormalTerm`, stores no output carrier or ambient, and
carries no authority. Equality and hashing are structural only and never denote
extensional family equality. A descriptor whose body or requirements are
non-portable, or that mentions bound variables beyond the implicit binder, is
session-local: it may be constructed as syntax only (kind checks skipped) and
is terminally rejected by encoding, digesting, valuation, and validation.
"""
struct _RangeIndependentFamilyDescriptor
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    index_carrier::DeclarationRef
    index_kind::FormalKind
    body::FormalTerm
    membership_requirements::Tuple{Vararg{MembershipFormula}}
    respectfulness_requirements::Tuple{Vararg{String}}
    equality_interpretation::_RIFEqualityInterpretationID
    dependencies::Tuple{Vararg{String}}

    function _RangeIndependentFamilyDescriptor(parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest, index_carrier::DeclarationRef,
            index_kind::FormalKind, body::FormalTerm,
            membership_requirements::Tuple{Vararg{MembershipFormula}},
            respectfulness_requirements::Tuple{Vararg{String}},
            equality_interpretation::_RIFEqualityInterpretationID,
            dependencies::Tuple{Vararg{String}})
        _require_term_kind(index_kind)
        all(id -> !isempty(id), respectfulness_requirements) || throw(ArgumentError(
            "respectfulness requirement ids cannot be empty"))
        derived = _rif_derived_dependencies(body, membership_requirements,
            respectfulness_requirements, index_carrier)
        dependencies == derived || throw(ArgumentError(
            "dependency manifest does not match the descriptor syntax"))
        if !_rif_syntax_session_local(body, membership_requirements)
            formal_kind(body) === SetKind || throw(ArgumentError(
                "a range-independent family descriptor body must have SetKind"))
            _check_bound_term_kinds(body, (index_kind,))
            for requirement in membership_requirements
                _check_bound_kinds(requirement, (index_kind,))
            end
            body_ids = declaration_ids(body)
            all(id -> id in body_ids, respectfulness_requirements) || throw(ArgumentError(
                "respectfulness requirements must name declarations referenced by the body"))
        end
        return new(parent_digest, foundation_digest, index_carrier, index_kind, body,
            membership_requirements, respectfulness_requirements,
            equality_interpretation, dependencies)
    end
end

function _RangeIndependentFamilyDescriptor(parent_digest::SemanticDigest,
        foundation_digest::SemanticDigest, index_carrier::DeclarationRef,
        index_kind::FormalKind, body::FormalTerm,
        membership_requirements::Tuple{Vararg{MembershipFormula}},
        respectfulness_requirements::Tuple{Vararg{String}},
        equality_interpretation::_RIFEqualityInterpretationID;
        dependencies::Union{Nothing,Tuple{Vararg{String}}}=nothing)
    manifest = dependencies === nothing ? _rif_derived_dependencies(body,
        membership_requirements, respectfulness_requirements, index_carrier) : dependencies
    return _RangeIndependentFamilyDescriptor(parent_digest, foundation_digest,
        index_carrier, index_kind, body, membership_requirements,
        respectfulness_requirements, equality_interpretation, manifest)
end

Base.:(==)(left::_RangeIndependentFamilyDescriptor,
        right::_RangeIndependentFamilyDescriptor) =
    all(index -> getfield(left, index) == getfield(right, index),
        1:fieldcount(_RangeIndependentFamilyDescriptor))
Base.isequal(left::_RangeIndependentFamilyDescriptor,
        right::_RangeIndependentFamilyDescriptor) =
    all(index -> isequal(getfield(left, index), getfield(right, index)),
        1:fieldcount(_RangeIndependentFamilyDescriptor))
function Base.hash(descriptor::_RangeIndependentFamilyDescriptor, seed::UInt)
    value = hash(_RangeIndependentFamilyDescriptor, seed)
    for index in 1:fieldcount(_RangeIndependentFamilyDescriptor)
        value = hash(getfield(descriptor, index), value)
    end
    return value
end

"""Whether a descriptor is confined to the current session. Derived, never stored."""
_rif_session_local(descriptor::_RangeIndependentFamilyDescriptor) =
    _rif_syntax_session_local(descriptor.body, descriptor.membership_requirements)

function _rif_wdigest_raw(io::IO, digest::SemanticDigest)
    raw = hex2bytes(digest.hex)
    length(raw) == 32 || throw(ArgumentError("a descriptor digest must be 32 bytes"))
    write(io, raw)
    return nothing
end

function _rif_rdigest_raw(reader::_PortableReader)
    length(reader.bytes) - reader.position + 1 >= 32 || throw(
        PortableArtifactParseError("truncated descriptor digest"))
    raw = reader.bytes[reader.position:reader.position + 31]
    reader.position += 32
    return SemanticDigest(bytes2hex(raw))
end

function _rif_payload(writer)
    buffer = IOBuffer()
    writer(buffer)
    return take!(buffer)
end

function _rif_wfield(io::IO, tag::Integer, payload::Vector{UInt8})
    _wbyte(io, tag)
    _wu32(io, length(payload))
    write(io, payload)
    return nothing
end

_rif_subreader(payload::Vector{UInt8}, limits::ReplayLimits) =
    _PortableReader(payload, 1, 0, limits)

function _rif_require_exhausted(reader::_PortableReader)
    reader.position == length(reader.bytes) + 1 || throw(
        PortableArtifactParseError("trailing bytes inside a descriptor field"))
    return nothing
end

"""Encode a closed descriptor into the dedicated internal TLV envelope.

The envelope is independent of the portable `_wformal` tag space: the schema tag
and version are module constants, fields are strict TLV in canonical order
0x01-0x09, and formal syntax rides the existing `_wformal` encoding unchanged.
Session-local descriptors reject (RIR-CODEC-07). Wire status:
PROTOTYPE_INTERNAL_V1, no compatibility promise.
"""
function _encode_rif_descriptor(descriptor::_RangeIndependentFamilyDescriptor)
    _rif_session_local(descriptor) && throw(ArgumentError(
        "session-local range-independent family descriptors cannot be encoded"))
    io = IOBuffer()
    _wstr(io, _RIF_DESCRIPTOR_SCHEMA)
    _wbyte(io, _RIF_DESCRIPTOR_VERSION)
    _rif_wfield(io, 0x01, _rif_payload(buffer ->
        _rif_wdigest_raw(buffer, descriptor.parent_digest)))
    _rif_wfield(io, 0x02, _rif_payload(buffer ->
        _rif_wdigest_raw(buffer, descriptor.foundation_digest)))
    _rif_wfield(io, 0x03, _rif_payload(buffer -> begin
        _wstr(buffer, descriptor.index_carrier.semantic_id)
        _rif_wdigest_raw(buffer, descriptor.index_carrier.digest)
    end))
    _rif_wfield(io, 0x04, _rif_payload(buffer ->
        _wkind(buffer, descriptor.index_kind)))
    _rif_wfield(io, 0x05, _rif_payload(buffer ->
        _wformal(buffer, descriptor.body)))
    _rif_wfield(io, 0x06, _rif_payload(buffer -> begin
        _wu32(buffer, length(descriptor.membership_requirements))
        foreach(requirement -> _wformal(buffer, requirement),
            descriptor.membership_requirements)
    end))
    _rif_wfield(io, 0x07, _rif_payload(buffer -> begin
        _wu32(buffer, length(descriptor.respectfulness_requirements))
        foreach(id -> _wstr(buffer, id), descriptor.respectfulness_requirements)
    end))
    _rif_wfield(io, 0x08, _rif_payload(buffer ->
        _wstr(buffer, descriptor.equality_interpretation.id)))
    _rif_wfield(io, 0x09, _rif_payload(buffer -> begin
        _wu32(buffer, length(descriptor.dependencies))
        foreach(id -> _wstr(buffer, id), descriptor.dependencies)
    end))
    return take!(io)
end

"""Decode descriptor bytes into syntax. Reconstruction grants no authority.

The reader is closed: unknown magic or version, truncation, trailing bytes, and
out-of-order, duplicate, missing, or unknown field tags all reject. The decoded
dependency manifest is recomputed from the decoded syntax and must match exactly
(RIR-ID-11); all constructor checks rerun on the decoded syntax.
"""
function _parse_rif_descriptor(bytes::AbstractVector{UInt8};
        limits::ReplayLimits=ReplayLimits())
    reader = _reader(bytes, limits)
    magic = _rstr(reader)
    magic == _RIF_DESCRIPTOR_SCHEMA || throw(PortableArtifactParseError(
        "unknown range-independent family descriptor magic"))
    version = _rbyte(reader)
    version == _RIF_DESCRIPTOR_VERSION || throw(
        PortableArtifactVersionError(Int(version)))
    payloads = ntuple(9) do expected
        tag = _rbyte(reader)
        tag == expected || throw(PortableArtifactParseError(
            "out-of-order, duplicate, missing, or unknown descriptor field tag"))
        count = _ru32(reader)
        count <= length(reader.bytes) - reader.position + 1 || throw(
            PortableArtifactParseError("truncated descriptor field"))
        payload = reader.bytes[reader.position:reader.position + count - 1]
        reader.position += count
        payload
    end
    reader.position == length(reader.bytes) + 1 || throw(
        PortableArtifactParseError("trailing bytes after the descriptor"))

    parent_sub = _rif_subreader(payloads[1], limits)
    parent_digest = _rif_rdigest_raw(parent_sub)
    _rif_require_exhausted(parent_sub)

    foundation_sub = _rif_subreader(payloads[2], limits)
    foundation_digest = _rif_rdigest_raw(foundation_sub)
    _rif_require_exhausted(foundation_sub)

    carrier_sub = _rif_subreader(payloads[3], limits)
    carrier_id = _rstr(carrier_sub)
    carrier_digest = _rif_rdigest_raw(carrier_sub)
    _rif_require_exhausted(carrier_sub)
    index_carrier = DeclarationRef(carrier_id, carrier_digest)

    kind_sub = _rif_subreader(payloads[4], limits)
    index_kind = _rkind(kind_sub)
    _rif_require_exhausted(kind_sub)

    body_sub = _rif_subreader(payloads[5], limits)
    body = _rformal(body_sub, 0)
    body isa FormalTerm || throw(PortableArtifactParseError(
        "a descriptor body must be a formal term"))
    _rif_require_exhausted(body_sub)

    requirements_sub = _rif_subreader(payloads[6], limits)
    requirement_count = _rcollection(requirements_sub)
    membership_requirements = ntuple(requirement_count) do _
        node = _rformal(requirements_sub, 0)
        node isa MembershipFormula || throw(PortableArtifactParseError(
            "a descriptor membership requirement must be a membership formula"))
        node
    end
    _rif_require_exhausted(requirements_sub)

    respectfulness_sub = _rif_subreader(payloads[7], limits)
    respectfulness_requirements = ntuple(_ -> _rstr(respectfulness_sub),
        _rcollection(respectfulness_sub))
    _rif_require_exhausted(respectfulness_sub)

    equality_sub = _rif_subreader(payloads[8], limits)
    equality_interpretation = _RIFEqualityInterpretationID(_rstr(equality_sub))
    _rif_require_exhausted(equality_sub)

    dependencies_sub = _rif_subreader(payloads[9], limits)
    dependencies = ntuple(_ -> _rstr(dependencies_sub),
        _rcollection(dependencies_sub))
    _rif_require_exhausted(dependencies_sub)

    _rif_syntax_session_local(body, membership_requirements) && throw(
        PortableArtifactParseError(
            "decoded range-independent family descriptor syntax is session-local"))

    return _RangeIndependentFamilyDescriptor(parent_digest, foundation_digest,
        index_carrier, index_kind, body, membership_requirements,
        respectfulness_requirements, equality_interpretation;
        dependencies=dependencies)
end

"""Structural descriptor digest over the canonical wire bytes. Never extensional."""
function _rif_descriptor_digest(descriptor::_RangeIndependentFamilyDescriptor)
    _rif_session_local(descriptor) && throw(ArgumentError(
        "session-local range-independent family descriptors have no canonical digest"))
    return _digest_bytes(_RIF_DESCRIPTOR_DIGEST_DOMAIN,
        _encode_rif_descriptor(descriptor))
end

"""Evaluate a descriptor at a closed portable index term `p`.

The body is lowered by `substitute_bound` under the implicit binder and every
membership requirement is transported to `p` and rederived against the currently
supplied `FormationContext` (stale qualifications reject). All requirements met
returns the canonical SetKind term; otherwise the value defers to the existing
session-local `_ScopedFamilyValue` recipe retaining the full source descriptor.
No output carrier is required, constructed, or consulted (RIR-VAL-03).
"""
function _rif_family_value(descriptor::_RangeIndependentFamilyDescriptor,
        p::FormalTerm; context::FormationContext=FormationContext())
    _rif_session_local(descriptor) && throw(ArgumentError(
        "session-local range-independent family descriptors have no values"))
    isempty(_rif_open_bound_indices(p)) || throw(ArgumentError(
        "a range-independent family index must be closed"))
    is_portable(p) || throw(ArgumentError(
        "a range-independent family index must be portable"))
    formal_kind(p) === descriptor.index_kind || throw(ArgumentError(
        "a range-independent family index has the wrong formal kind"))
    lowered = substitute_bound(descriptor.body, p; index=0)
    facts = _formation_facts(context)
    for requirement in descriptor.membership_requirements
        transported = substitute_bound(requirement, p; index=0)::MembershipFormula
        _has_formation_fact(facts, transported) ||
            return _ScopedFamilyValue{_RangeIndependentFamilyDescriptor}(descriptor, p)
    end
    return lowered
end

"""Externally supplied current state for descriptor revalidation; never stored."""
struct _RIFValidationState
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    index_carrier::DeclarationRef
    known_equality_interpretations::Tuple{Vararg{String}}
    respectfulness_required::Tuple{Vararg{String}}
end

"""Revalidate a descriptor against externally supplied current state.

Pure and failure-atomic. Checks parent and foundation digest equality, exact
index-carrier reference equality, optional index-kind consistency, body and
requirement well-formedness under the implicit binder scope, equality
interpretation membership in the known-id fixture, exact dependency manifest
recomputation, and respectfulness declaration completeness (RIR-EQ-08(a)).
Session-local descriptors reject. Semantic equality-interpretation validation
is deferred to campaign 3B1-F.
"""
function _validate_rif_descriptor(descriptor::_RangeIndependentFamilyDescriptor,
        state::_RIFValidationState; index_kind::Union{Nothing,FormalKind}=nothing)
    _rif_session_local(descriptor) && throw(ArgumentError(
        "session-local range-independent family descriptors cannot be validated"))
    descriptor.parent_digest == state.parent_digest || throw(ArgumentError(
        "descriptor parent theory digest does not match the current state"))
    descriptor.foundation_digest == state.foundation_digest || throw(ArgumentError(
        "descriptor foundation digest does not match the current state"))
    descriptor.index_carrier == state.index_carrier || throw(ArgumentError(
        "descriptor index carrier reference does not match the current state"))
    if index_kind !== nothing
        descriptor.index_kind === index_kind || throw(ArgumentError(
            "descriptor index kind does not match the resolved declaration"))
    end
    formal_kind(descriptor.body) === SetKind || throw(ArgumentError(
        "a range-independent family descriptor body must have SetKind"))
    _check_bound_term_kinds(descriptor.body, (descriptor.index_kind,))
    for requirement in descriptor.membership_requirements
        _check_bound_kinds(requirement, (descriptor.index_kind,))
    end
    descriptor.equality_interpretation.id in state.known_equality_interpretations ||
        throw(ArgumentError("unknown equality interpretation"))
    _rif_derived_dependencies(descriptor.body, descriptor.membership_requirements,
        descriptor.respectfulness_requirements, descriptor.index_carrier) ==
        descriptor.dependencies || throw(ArgumentError(
            "dependency manifest does not match the descriptor syntax"))
    body_ids = declaration_ids(descriptor.body)
    for required in state.respectfulness_required
        if required in body_ids
            required in descriptor.respectfulness_requirements || throw(ArgumentError(
                "a body map flagged as respectfulness-required is not listed"))
        end
    end
    return true
end
