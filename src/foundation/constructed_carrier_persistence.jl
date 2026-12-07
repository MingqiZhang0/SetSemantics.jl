# JMC-ST1 (ST0-Q4): Isolated Tag 10 ConstructedCarrierEntry Persistence Candidate.
#
# NOT enabled in formal TheoryBundle v1 (tags 1..9); formal `encode_bundle` and
# `replay_bundle` remain untouched so legacy readers fail closed on Tag 10.
#
# Generic construction record supporting both:
#   - `settheory.bounded_separation.v1` (ST0)
#   - `settheory.cartesian_product.v1`  (ST1)
# and future foundation-constructed carriers without one-off ad-hoc schemas.
#
# Replay contract:
#   NEVER deserializes a pre-qualified carrier object.
#   Parses Tag 10 envelope -> verifies foundation capability & issuer registry ->
#   re-executes the mathematical construction from scratch in `parent_theory` ->
#   verifies exact `semantic_id` and `digest` match -> restores canonical maps
#   and defining extension axioms.

const _TAG10_CONSTRUCTED_CARRIER_ENTRY = 0x0A
const _TAG10_PROTOCOL_SCHEMA = "SetSemanticsTag10ConstructedCarrierEntry"
const _TAG10_PROTOCOL_VERSION = 0x01

"""Encode a constructed carrier result (ST0 Bounded Separation or ST1 Cartesian Product)
into a generic Tag 10 `ConstructedCarrierEntry` candidate record."""
function _encode_tag10_constructed_carrier_entry(res;
        display_name::AbstractString=res.carrier.display_name,
        canonical_map_keys::Tuple{Vararg{Tuple{String,String}}}=())
    cap_id = res.certificate.capability.capability_id
    desc_bytes = _encode_carrier_origin_descriptor(res.certificate.origin_descriptor)

    map_specs = if !isempty(canonical_map_keys)
        canonical_map_keys
    elseif cap_id == "settheory.bounded_separation.v1"
        ((res.inclusion_map.semantic_key, res.inclusion_map.display_name),)
    elseif cap_id == "settheory.cartesian_product.v1"
        ((res.proj1.semantic_key, res.proj1.display_name),
         (res.proj2.semantic_key, res.proj2.display_name))
    elseif cap_id == "settheory.quotient_carrier.v1"
        ((res.proj_map.semantic_key, res.proj_map.display_name),)
    else
        throw(ArgumentError("unsupported capability for Tag 10 encoding: $cap_id"))
    end

    io = IOBuffer()
    _wbyte(io, _TAG10_CONSTRUCTED_CARRIER_ENTRY)
    _wstr(io, _TAG10_PROTOCOL_SCHEMA)
    _wbyte(io, _TAG10_PROTOCOL_VERSION)
    _wstr(io, cap_id)
    _wstr(io, res.certificate.capability.foundation_digest.hex)
    _wstr(io, String(display_name))
    _wu32(io, length(map_specs))
    for (mk, mn) in map_specs
        _wstr(io, mk)
        _wstr(io, mn)
    end
    _wu32(io, length(desc_bytes))
    write(io, desc_bytes)
    _wstr(io, res.carrier.semantic_id)
    _wstr(io, res.carrier.digest.hex)
    return take!(io)
end

"""Replay a Tag 10 `ConstructedCarrierEntry` candidate record into `parent_theory`,
re-verifying the descriptor, foundation capability, issuer registry, and mathematical
construction from scratch."""
function _replay_tag10_constructed_carrier_entry(
        parent_theory::TheorySnapshot,
        encoded::AbstractVector{UInt8},
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        limits::ReplayLimits=ReplayLimits())
    reader = _reader(encoded, limits)
    tag = _rbyte(reader)
    tag == _TAG10_CONSTRUCTED_CARRIER_ENTRY || throw(PortableArtifactParseError(
        "expected Tag 10 (0x0A) ConstructedCarrierEntry; got $tag"))
    schema = _rstr(reader)
    schema == _TAG10_PROTOCOL_SCHEMA || throw(PortableArtifactParseError(
        "unexpected Tag 10 schema: $schema"))
    ver = _rbyte(reader)
    ver == _TAG10_PROTOCOL_VERSION || throw(PortableArtifactVersionError(
        "unsupported Tag 10 version: $ver"))

    cap_id = _rstr(reader)
    f_hex = _rstr(reader)
    f_hex == parent_theory.profile.digest.hex || throw(ReplayVerificationError(
        "Tag 10 foundation digest mismatch"))
    disp_name = _rstr(reader)
    n_maps = _ru32(reader)
    n_maps <= limits.max_collection || throw(PortableArtifactLimitError("too many canonical maps"))
    map_specs = Vector{Tuple{String,String}}(undef, n_maps)
    for i in 1:n_maps
        map_specs[i] = (_rstr(reader), _rstr(reader))
    end
    desc_len = _ru32(reader)
    length(reader.bytes) - reader.position + 1 >= desc_len || throw(
        PortableArtifactParseError("truncated descriptor bytes in Tag 10 entry"))
    desc_bytes = reader.bytes[reader.position:(reader.position + desc_len - 1)]
    reader.position += desc_len
    expected_sem_id = _rstr(reader)
    expected_digest_hex = _rstr(reader)
    _rif_require_exhausted(reader)

    desc = _parse_carrier_origin_descriptor(desc_bytes; limits=limits)
    payload = _parameter_payload(desc.parameter)
    core_map = Dict(ref.semantic_id => ref for ref in desc.parameter.core_refs)

    replayed = if cap_id == "settheory.bounded_separation.v1"
        length(map_specs) == 1 || throw(PortableArtifactParseError(
            "bounded separation Tag 10 entry requires exactly 1 canonical inclusion map"))
        preader = _reader(payload, limits)
        _rstr(preader) == _BOUNDED_SEP_PARAM_SCHEMA || throw(PortableArtifactParseError("bad param schema"))
        _rbyte(preader) == _BOUNDED_SEP_PARAM_VERSION || throw(PortableArtifactParseError("bad param version"))
        sup_id = _rstr(preader)
        sup_hex = _rstr(preader)
        el_kind = _rkind(preader)
        pred_len = _ru32(preader)
        pred_bytes = preader.bytes[preader.position:(preader.position + pred_len - 1)]
        preader.position += pred_len
        eq_id = _rstr(preader)
        compat_id = _rstr(preader)
        compat_hex = _rstr(preader)
        _rif_require_exhausted(preader)

        pred = _parse_canonical_guard(pred_bytes; limits=limits)
        haskey(core_map, sup_id) && core_map[sup_id].digest.hex == sup_hex ||
            throw(ReplayVerificationError("support carrier ref missing or mismatched"))
        haskey(core_map, compat_id) && core_map[compat_id].digest.hex == compat_hex ||
            throw(ReplayVerificationError("compatibility evidence ref missing or mismatched"))

        spec = _BoundedSeparationSpec(
            parent_theory.digest, parent_theory.profile.digest,
            core_map[sup_id], el_kind, pred,
            _RIFEqualityInterpretationID(eq_id),
            core_map[compat_id], desc.parameter.core_refs)
        _admit_bounded_separation(
            parent_theory, spec, cap_registry, issuer_registry, cap_id, desc.declaration_key;
            display_name=disp_name,
            inclusion_key=map_specs[1][1], inclusion_name=map_specs[1][2])
    elseif cap_id == "settheory.cartesian_product.v1"
        length(map_specs) == 2 || throw(PortableArtifactParseError(
            "cartesian product Tag 10 entry requires exactly 2 canonical projection maps"))
        preader = _reader(payload, limits)
        _rstr(preader) == _CARTESIAN_PROD_PARAM_SCHEMA || throw(PortableArtifactParseError("bad param schema"))
        _rbyte(preader) == _CARTESIAN_PROD_PARAM_VERSION || throw(PortableArtifactParseError("bad param version"))
        left_id = _rstr(preader)
        left_hex = _rstr(preader)
        right_id = _rstr(preader)
        right_hex = _rstr(preader)
        el_kind = _rkind(preader)
        eq_id = _rstr(preader)
        _rif_require_exhausted(preader)

        haskey(core_map, left_id) && core_map[left_id].digest.hex == left_hex ||
            throw(ReplayVerificationError("left carrier ref missing or mismatched"))
        haskey(core_map, right_id) && core_map[right_id].digest.hex == right_hex ||
            throw(ReplayVerificationError("right carrier ref missing or mismatched"))

        spec = _CartesianProductSpec(
            parent_theory.digest, parent_theory.profile.digest,
            core_map[left_id], core_map[right_id], el_kind,
            _RIFEqualityInterpretationID(eq_id), desc.parameter.core_refs)
        _admit_cartesian_product(
            parent_theory, spec, cap_registry, issuer_registry, cap_id, desc.declaration_key;
            display_name=disp_name,
            proj1_key=map_specs[1][1], proj1_name=map_specs[1][2],
            proj2_key=map_specs[2][1], proj2_name=map_specs[2][2])
    elseif cap_id == "settheory.quotient_carrier.v1"
        length(map_specs) == 1 || throw(PortableArtifactParseError(
            "quotient carrier Tag 10 entry requires exactly 1 canonical projection map"))
        preader = _reader(payload, limits)
        _rstr(preader) == _QUOTIENT_CARRIER_PARAM_SCHEMA || throw(PortableArtifactParseError("bad param schema"))
        _rbyte(preader) == _QUOTIENT_CARRIER_PARAM_VERSION || throw(PortableArtifactParseError("bad param version"))
        sup_id = _rstr(preader)
        sup_hex = _rstr(preader)
        el_kind = _rkind(preader)
        rel_len = _ru32(preader)
        length(preader.bytes) - preader.position + 1 >= rel_len || throw(
            PortableArtifactParseError("truncated relation schema in quotient Tag 10 entry"))
        rel_bytes = preader.bytes[preader.position:(preader.position + rel_len - 1)]
        preader.position += rel_len
        refl_id = _rstr(preader); refl_hex = _rstr(preader)
        sym_id = _rstr(preader); sym_hex = _rstr(preader)
        trans_id = _rstr(preader); trans_hex = _rstr(preader)
        compat_id = _rstr(preader); compat_hex = _rstr(preader)
        eq_id = _rstr(preader)
        _rif_require_exhausted(preader)

        rel_schema = _parse_canonical_guard(rel_bytes; limits=limits)
        for (lbl, id, hex) in (("support carrier", sup_id, sup_hex),
                               ("reflexivity evidence", refl_id, refl_hex),
                               ("symmetry evidence", sym_id, sym_hex),
                               ("transitivity evidence", trans_id, trans_hex),
                               ("eq_compat evidence", compat_id, compat_hex))
            haskey(core_map, id) && core_map[id].digest.hex == hex ||
                throw(ReplayVerificationError("$lbl ref missing or mismatched"))
        end

        spec = _QuotientCarrierSpec(
            parent_theory.digest, parent_theory.profile.digest,
            core_map[sup_id], el_kind, rel_schema,
            core_map[refl_id], core_map[sym_id], core_map[trans_id], core_map[compat_id],
            _RIFEqualityInterpretationID(eq_id), desc.parameter.core_refs)
        _admit_quotient_carrier(
            parent_theory, spec, cap_registry, issuer_registry, cap_id, desc.declaration_key;
            display_name=disp_name,
            proj_key=map_specs[1][1], proj_name=map_specs[1][2])
    else
        throw(ReplayVerificationError("unsupported capability in Tag 10 replay: $cap_id"))
    end

    replayed.carrier.semantic_id == expected_sem_id || throw(ReplayVerificationError(
        "Tag 10 replayed carrier semantic_id mismatch"))
    replayed.carrier.digest.hex == expected_digest_hex || throw(ReplayVerificationError(
        "Tag 10 replayed carrier digest mismatch"))
    return replayed
end

# ---------------------------------------------------------------------------
# JMC-ST2 (ST2-G): Isolated Tag 11 ConstructedMapEntry Persistence Candidate
# ---------------------------------------------------------------------------
# NOT enabled in formal TheoryBundle v1 (tags 1..9); legacy readers fail closed.
# Replay NEVER deserializes a pre-qualified map; it parses the envelope,
# verifies foundation capability & issuer registry, re-executes
# `_admit_functional_relation_map` from scratch in `parent_theory`, and verifies
# exact `semantic_id` and `digest` match for the map, graph carrier, and product.

const _TAG11_CONSTRUCTED_MAP_ENTRY = 0x0B
const _TAG11_PROTOCOL_SCHEMA = "SetSemanticsTag11ConstructedMapEntry"
const _TAG11_PROTOCOL_VERSION = 0x01

function _encode_tag11_constructed_map_entry(res;
        map_key::AbstractString=res.map_decl.semantic_key,
        display_name::AbstractString=res.map_decl.display_name,
        product_key::AbstractString=res.product_result.carrier.semantic_key,
        product_name::AbstractString=res.product_result.carrier.display_name,
        graph_key::AbstractString=res.graph_result.carrier.semantic_key,
        graph_name::AbstractString=res.graph_result.carrier.display_name)
    cap_id = res.certificate.capability.capability_id
    cap_id == "settheory.functional_relation_map.v1" || throw(ArgumentError(
        "unsupported capability for Tag 11 encoding: $cap_id"))
    spec = res.spec
    rel_bytes = _encode_canonical_guard(spec.relation_schema)

    io = IOBuffer()
    _wbyte(io, _TAG11_CONSTRUCTED_MAP_ENTRY)
    _wstr(io, _TAG11_PROTOCOL_SCHEMA)
    _wbyte(io, _TAG11_PROTOCOL_VERSION)
    _wstr(io, cap_id)
    _wstr(io, spec.foundation_digest.hex)
    _wstr(io, String(map_key))
    _wstr(io, String(display_name))
    _wstr(io, String(product_key))
    _wstr(io, String(product_name))
    _wstr(io, String(graph_key))
    _wstr(io, String(graph_name))
    _wstr(io, spec.domain_carrier_ref.semantic_id)
    _wstr(io, spec.domain_carrier_ref.digest.hex)
    _wstr(io, spec.codomain_carrier_ref.semantic_id)
    _wstr(io, spec.codomain_carrier_ref.digest.hex)
    _wstr(io, spec.totality_evidence_ref.semantic_id)
    _wstr(io, spec.totality_evidence_ref.digest.hex)
    _wstr(io, spec.functionality_evidence_ref.semantic_id)
    _wstr(io, spec.functionality_evidence_ref.digest.hex)
    _wstr(io, spec.respectfulness_evidence_ref.semantic_id)
    _wstr(io, spec.respectfulness_evidence_ref.digest.hex)
    _wu32(io, length(rel_bytes))
    write(io, rel_bytes)
    _wstr(io, res.map_decl.semantic_id)
    _wstr(io, res.map_decl.digest.hex)
    _wstr(io, res.graph_result.carrier.semantic_id)
    _wstr(io, res.graph_result.carrier.digest.hex)
    return take!(io)
end

function _replay_tag11_constructed_map_entry(
        parent_theory::TheorySnapshot,
        encoded::AbstractVector{UInt8},
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        limits::ReplayLimits=ReplayLimits())
    reader = _reader(encoded, limits)
    tag = _rbyte(reader)
    tag == _TAG11_CONSTRUCTED_MAP_ENTRY || throw(PortableArtifactParseError(
        "expected Tag 11 (0x0B) ConstructedMapEntry; got $tag"))
    schema = _rstr(reader)
    schema == _TAG11_PROTOCOL_SCHEMA || throw(PortableArtifactParseError(
        "unexpected Tag 11 schema: $schema"))
    ver = _rbyte(reader)
    ver == _TAG11_PROTOCOL_VERSION || throw(PortableArtifactVersionError(
        "unsupported Tag 11 version: $ver"))

    cap_id = _rstr(reader)
    cap_id == "settheory.functional_relation_map.v1" || throw(ReplayVerificationError(
        "unsupported capability in Tag 11 replay: $cap_id"))
    f_hex = _rstr(reader)
    f_hex == parent_theory.profile.digest.hex || throw(ReplayVerificationError(
        "Tag 11 foundation digest mismatch"))

    map_key = _rstr(reader)
    disp_name = _rstr(reader)
    prod_key = _rstr(reader)
    prod_name = _rstr(reader)
    graph_key = _rstr(reader)
    graph_name = _rstr(reader)

    dom_ref = DeclarationRef(_rstr(reader), SemanticDigest(_rstr(reader)))
    cod_ref = DeclarationRef(_rstr(reader), SemanticDigest(_rstr(reader)))
    tot_ref = DeclarationRef(_rstr(reader), SemanticDigest(_rstr(reader)))
    fn_ref  = DeclarationRef(_rstr(reader), SemanticDigest(_rstr(reader)))
    rsp_ref = DeclarationRef(_rstr(reader), SemanticDigest(_rstr(reader)))

    rel_len = _ru32(reader)
    length(reader.bytes) - reader.position + 1 >= rel_len || throw(
        PortableArtifactParseError("truncated relation schema bytes in Tag 11 entry"))
    rel_bytes = reader.bytes[reader.position:(reader.position + rel_len - 1)]
    reader.position += rel_len

    expected_map_id = _rstr(reader)
    expected_map_hex = _rstr(reader)
    expected_graph_id = _rstr(reader)
    expected_graph_hex = _rstr(reader)
    _rif_require_exhausted(reader)

    rel_schema = _parse_canonical_guard(rel_bytes; limits=limits)
    dom_decl = lookup(parent_theory, dom_ref)
    cod_decl = lookup(parent_theory, cod_ref)
    spec = _build_functional_relation_map_spec(
        parent_theory, dom_decl, cod_decl, rel_schema, tot_ref, fn_ref, rsp_ref)

    replayed = _admit_functional_relation_map(
        parent_theory, spec, cap_registry, issuer_registry, cap_id, map_key;
        display_name=disp_name,
        product_key=prod_key, product_name=prod_name,
        graph_key=graph_key, graph_name=graph_name)

    replayed.map_decl.semantic_id == expected_map_id || throw(ReplayVerificationError(
        "Tag 11 replayed map semantic_id mismatch"))
    replayed.map_decl.digest.hex == expected_map_hex || throw(ReplayVerificationError(
        "Tag 11 replayed map digest mismatch"))
    replayed.graph_result.carrier.semantic_id == expected_graph_id || throw(ReplayVerificationError(
        "Tag 11 replayed graph carrier semantic_id mismatch"))
    replayed.graph_result.carrier.digest.hex == expected_graph_hex || throw(ReplayVerificationError(
        "Tag 11 replayed graph carrier digest mismatch"))
    return replayed
end
