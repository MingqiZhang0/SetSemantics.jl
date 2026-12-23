struct ReplayVerificationError <: Exception
    message::String
end
Base.showerror(io::IO, error::ReplayVerificationError) = print(io, error.message)

"""A validated exact persistent theory ready for canonical portable encoding."""
struct TheoryBundle
    version::Int
    theory::TheorySnapshot

    function TheoryBundle(theory::TheorySnapshot)
        _validate_snapshot(theory) || throw(ArgumentError("invalid theory snapshot"))
        return new(PORTABLE_FORMAT_VERSION, theory)
    end
end

function _wobligation(io::IO, evidence::AbstractObligationEvidence)
    if evidence isa AssumedObligation
        _wbyte(io, 1)
        _wref(io, evidence.candidate)
        _wstr(io, evidence.label)
        _wformal(io, evidence.formula)
        _wdigest(io, evidence.foundation_digest)
        _wdigest(io, evidence.digest)
    elseif evidence isa ProvenObligation
        _wbyte(io, 2)
        _wref(io, evidence.candidate)
        _wstr(io, evidence.label)
        _wformal(io, evidence.formula)
        _wproof(io, evidence.proof)
        _wdigest(io, evidence.digest)
    else
        throw(ArgumentError("foreign obligation evidence"))
    end
    return nothing
end
function _robligation(reader::_PortableReader)
    _rtick(reader, 0)
    tag = _rbyte(reader)
    tag in (1, 2) || throw(PortableArtifactParseError("unknown obligation tag"))
    candidate = _rref(reader)
    label = _rstr(reader)
    formula = _rformula(reader, 0)
    if tag == 1
        return (tag=tag, candidate=candidate, label=label, formula=formula,
            foundation=_rdigest(reader), proof=nothing, digest=_rdigest(reader))
    end
    return (tag=tag, candidate=candidate, label=label, formula=formula,
        foundation=nothing, proof=_rproof(reader), digest=_rdigest(reader))
end

function _wdeclaration(io::IO, declaration::AbstractDeclaration)
    if declaration isa ObjectDeclaration
        _wbyte(io, 1)
    elseif declaration isa Definition
        _wbyte(io, 2)
    elseif declaration isa Axiom
        _wbyte(io, 3)
    elseif declaration isa Conjecture
        _wbyte(io, 4)
    elseif declaration isa SetDeclaration
        _wbyte(io, 5)
    elseif declaration isa MapDeclaration
        _wbyte(io, 6)
    elseif declaration isa RelationDeclaration
        _wbyte(io, 7)
    elseif declaration isa Theorem
        _wbyte(io, 8)
    elseif declaration isa TheoremSchema
        _wbyte(io, 9)
    else
        throw(ArgumentError("foreign declaration cannot be encoded"))
    end
    _wstr(io, semantic_key(declaration))
    _wstr(io, display_name(declaration))
    if declaration isa Definition
        _wformal(io, definition_body(declaration))
    elseif declaration isa Union{Axiom,Conjecture,Theorem}
        _wformal(io, statement(declaration))
    elseif declaration isa SetDeclaration
        _wkind(io, declaration.element_kind)
    elseif declaration isa MapDeclaration
        _wref(io, declaration.source_ref)
        _wref(io, declaration.domain_ref)
        _wref(io, declaration.target_ref)
        _wkind(io, declaration.argument_kind)
        _wkind(io, declaration.result_kind)
    elseif declaration isa RelationDeclaration
        _wref(io, declaration.left_ref)
        _wref(io, declaration.right_ref)
        _wkind(io, declaration.left_kind)
        _wkind(io, declaration.right_kind)
    elseif declaration isa TheoremSchema
        _wu32(io, length(declaration.parameters))
        for parameter in declaration.parameters
            _wstr(io, parameter.semantic_key)
            _wkind(io, parameter.kind)
        end
        _wformal(io, statement(declaration))
    end
    _wstr(io, semantic_id(declaration))
    _wdigest(io, semantic_digest(declaration))
    _wdigest(io, _declaration_foundation(declaration))
    _wu32(io, length(dependencies(declaration)))
    for ref in dependencies(declaration)
        _wref(io, ref)
    end
    return nothing
end

function _rdeclaration(reader::_PortableReader)
    _rtick(reader, 0)
    tag = _rbyte(reader)
    tag in 1:9 || throw(PortableArtifactParseError("unknown declaration tag"))
    key = _rstr(reader)
    name = _rstr(reader)
    content = if tag == 2
        _rterm(reader, 0)
    elseif tag in (3, 4, 8)
        _rformula(reader, 0)
    elseif tag == 5
        _rkind(reader)
    elseif tag == 6
        (_rref(reader), _rref(reader), _rref(reader),
            _rkind(reader), _rkind(reader))
    elseif tag == 7
        (_rref(reader), _rref(reader), _rkind(reader), _rkind(reader))
    elseif tag == 9
        count = _rcollection(reader)
        params = Tuple(SchemaParameter(_rstr(reader), _rkind(reader))
            for _ in 1:count)
        (params, _rformula(reader, 0))
    else
        nothing
    end
    id = _rstr(reader)
    digest = _rdigest(reader)
    foundation = _rdigest(reader)
    count = _rcollection(reader)
    refs = Tuple(_rref(reader) for _ in 1:count)
    return (tag=tag, key=key, name=name, content=content, id=id,
        digest=digest, foundation=foundation, refs=refs)
end

function _wentry(io::IO, snapshot::TheorySnapshot)
    entry = snapshot.added::TheoryEntry
    declaration = entry.declaration
    _wdeclaration(io, declaration)
    evidence = entry.admission.evidence
    if declaration isa _MathematicalDeclaration
        evidence isa Tuple || throw(ArgumentError("mathematical admission lacks evidence"))
        _wu32(io, length(evidence))
        for item in evidence
            _wobligation(io, item)
        end
    elseif declaration isa Theorem || declaration isa TheoremSchema
        evidence isa Union{CheckedProofArtifact,CheckedSchemaProof} ||
            throw(ArgumentError("theorem lacks checked proof"))
        _wproof(io, evidence)
    end
    admission = entry.admission
    _wdigest(io, admission.parent_theory_digest)
    _wstr(io, string(admission.verification))
    _wdigest(io, admission.evidence_digest)
    _wdigest(io, admission.digest)
    _wdigest(io, entry.digest)
    _wdigest(io, snapshot.digest)
    return nothing
end

function _rentry(reader::_PortableReader)
    _rtick(reader, 0)
    declaration = _rdeclaration(reader)
    evidence = if declaration.tag in (5, 6, 7)
        count = _rcollection(reader)
        Tuple(_robligation(reader) for _ in 1:count)
    elseif declaration.tag in (8, 9)
        _rproof(reader)
    else
        nothing
    end
    return (declaration=declaration, evidence=evidence,
        parent=_rdigest(reader), verification=_rstr(reader),
        evidence_digest=_rdigest(reader), admission_digest=_rdigest(reader),
        entry_digest=_rdigest(reader), theory_digest=_rdigest(reader))
end

"""Produce deterministic non-executable bytes for a validated theory."""
function encode_bundle(bundle::TheoryBundle)
    io = IOBuffer()
    write(io, _PORTABLE_MAGIC)
    _wbyte(io, bundle.version)
    _wstr(io, foundation_id(bundle.theory.profile))
    _wdigest(io, semantic_digest(bundle.theory.profile))
    _wdigest(io, _theory_digest(bundle.theory.profile, nothing, nothing))
    snapshots = TheorySnapshot[]
    cursor = bundle.theory
    while cursor.parent !== nothing
        push!(snapshots, cursor)
        cursor = cursor.parent::TheorySnapshot
    end
    reverse!(snapshots)
    _wu32(io, length(snapshots))
    for snapshot in snapshots
        _wentry(io, snapshot)
    end
    _wdigest(io, bundle.theory.digest)
    return take!(io)
end

function _parse_bundle(bytes::AbstractVector{UInt8}, limits::ReplayLimits)
    reader = _reader(bytes, limits)
    for expected in _PORTABLE_MAGIC
        _rbyte(reader) == expected || throw(PortableArtifactParseError(
            "invalid portable artifact header"))
    end
    version = Int(_rbyte(reader))
    version == PORTABLE_FORMAT_VERSION || throw(PortableArtifactVersionError(version))
    foundation = _rstr(reader)
    foundation_digest = _rdigest(reader)
    root_digest = _rdigest(reader)
    count = _rcollection(reader; maximum=limits.max_declarations)
    entries = Tuple(_rentry(reader) for _ in 1:count)
    final_digest = _rdigest(reader)
    reader.position == length(reader.bytes) + 1 || throw(PortableArtifactParseError(
        "trailing artifact bytes"))
    return (version=version, foundation=foundation,
        foundation_digest=foundation_digest, root_digest=root_digest,
        entries=entries, final_digest=final_digest)
end

function _assert_digest(actual, expected, field::String)
    actual == expected || throw(DigestMismatchError(field))
    return nothing
end

function _replay_proof(theory::TheorySnapshot, raw::Tuple;
        schema::Bool=false, candidate=nothing, parameters::Tuple=())
    target, checking, premises, certificate, claimed = raw
    _assert_digest(theory.digest, checking, "proof checking theory")
    proof = if schema
        CheckedSchemaProof(target, theory, parameters, premises, certificate,
            _checked_proof_digest(target, theory.digest, theory.profile.digest,
                premises, certificate), _SCHEMA_SEAL)
    else
        checked_proof(theory, target, premises, certificate; candidate=candidate)
    end
    _assert_digest(proof_artifact_digest(proof), claimed, "proof artifact")
    return proof
end

function _replay_obligation(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, raw)
    _assert_digest(declaration_ref(candidate).digest, raw.candidate.digest,
        "obligation candidate")
    declaration_ref(candidate).semantic_id == raw.candidate.semantic_id ||
        throw(ReplayVerificationError("obligation candidate id mismatch"))
    item = if raw.tag == 1
        raw.foundation == theory.profile.digest ||
            throw(ReplayVerificationError("obligation foundation mismatch"))
        assume_obligation(theory, candidate, raw.label)
    else
        proof = _replay_proof(theory, raw.proof; candidate=candidate)
        prove_obligation(theory, candidate, raw.label, proof)
    end
    _assert_digest(semantic_digest(item.formula), semantic_digest(raw.formula),
        "obligation formula")
    _assert_digest(item.digest, raw.digest, "obligation evidence")
    return item
end

function _replay_declaration(theory::TheorySnapshot, raw)
    d = raw.declaration
    if d.tag == 1
        return declare_object(theory, d.key, d.name)
    elseif d.tag == 2
        return define_object(theory, d.key, d.name, d.content)
    elseif d.tag == 3
        return declare_axiom(theory, d.key, d.name, d.content)
    elseif d.tag == 4
        return declare_conjecture(theory, d.key, d.name, d.content)
    elseif d.tag == 5
        candidate = set_candidate(theory, d.key, d.name, d.content)
        evidence = Tuple(_replay_obligation(theory, candidate, item)
            for item in raw.evidence)
        return admit_mathematical(theory, candidate, evidence)
    elseif d.tag == 6
        source_ref, domain_ref, target_ref, argument, result = d.content
        source = _require_admitted_set(theory, source_ref)
        domain = _require_admitted_set(theory, domain_ref)
        target = _require_admitted_set(theory, target_ref)
        candidate = map_candidate(theory, d.key, d.name, source, domain, target)
        candidate.argument_kind === argument && candidate.result_kind === result ||
            throw(ReplayVerificationError("map kind mismatch"))
        evidence = Tuple(_replay_obligation(theory, candidate, item)
            for item in raw.evidence)
        return admit_mathematical(theory, candidate, evidence)
    elseif d.tag == 7
        left_ref, right_ref, left_kind, right_kind = d.content
        left = _require_admitted_set(theory, left_ref)
        right = _require_admitted_set(theory, right_ref)
        candidate = relation_candidate(theory, d.key, d.name, left, right)
        candidate.left_kind === left_kind && candidate.right_kind === right_kind ||
            throw(ReplayVerificationError("relation kind mismatch"))
        evidence = Tuple(_replay_obligation(theory, candidate, item)
            for item in raw.evidence)
        return admit_mathematical(theory, candidate, evidence)
    elseif d.tag == 8
        proof = _replay_proof(theory, raw.evidence)
        return declare_theorem(theory, d.key, d.name, d.content, proof)
    elseif d.tag == 9
        parameters, proposition = d.content
        proof = _replay_proof(theory, raw.evidence; schema=true,
            parameters=parameters)
        return declare_theorem_schema(theory, d.key, d.name, parameters,
            proposition, proof.premises, proof.certificate)
    end
    throw(PortableArtifactParseError("unknown declaration tag"))
end

"""Reconstruct every admission and rerun the kernel from hostile bytes."""
function replay_bundle(bytes::AbstractVector{UInt8}; limits::ReplayLimits=ReplayLimits())
    parsed = try
        _parse_bundle(bytes, limits)
    catch error
        error isa Union{PortableArtifactParseError,PortableArtifactLimitError,
            PortableArtifactVersionError} && rethrow()
        throw(PortableArtifactParseError("malformed portable artifact: " *
            sprint(showerror, error)))
    end
    theory = TheorySnapshot()
    parsed.foundation == foundation_id(theory.profile) ||
        throw(ReplayVerificationError("unknown foundation profile"))
    _assert_digest(semantic_digest(theory.profile), parsed.foundation_digest,
        "foundation profile")
    _assert_digest(theory.digest, parsed.root_digest, "root theory")
    for raw in parsed.entries
        _assert_digest(theory.digest, raw.parent, "admission parent")
        next, declaration = try
            _replay_declaration(theory, raw)
        catch error
            error isa Union{DigestMismatchError,ReplayVerificationError} && rethrow()
            throw(ReplayVerificationError("declaration replay rejected: " *
                sprint(showerror, error)))
        end
        entry = next.added::TheoryEntry
        d = raw.declaration
        declaration.semantic_id == d.id || throw(ReplayVerificationError(
            "declaration semantic id mismatch"))
        _assert_digest(semantic_digest(declaration), d.digest, "declaration")
        _assert_digest(_declaration_foundation(declaration), d.foundation,
            "declaration foundation")
        dependencies(declaration) == d.refs || throw(ReplayVerificationError(
            "declaration dependency mismatch"))
        string(entry.admission.verification) == raw.verification ||
            throw(ReplayVerificationError("verification class mismatch"))
        _assert_digest(entry.admission.evidence_digest, raw.evidence_digest,
            "admission evidence")
        _assert_digest(entry.admission.digest, raw.admission_digest,
            "admission artifact")
        _assert_digest(entry.digest, raw.entry_digest, "theory entry")
        _assert_digest(next.digest, raw.theory_digest, "theory snapshot")
        theory = next
    end
    _assert_digest(theory.digest, parsed.final_digest, "final theory")
    bundle = TheoryBundle(theory)
    encode_bundle(bundle) == bytes || throw(ReplayVerificationError(
        "noncanonical portable artifact encoding"))
    return bundle
end
