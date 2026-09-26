"""A rigid, explicitly declared meta-level term parameter."""
struct SchemaParameter
    semantic_key::String
    kind::FormalKind

    function SchemaParameter(key::AbstractString, kind::FormalKind)
        value = String(key)
        !isempty(value) && isvalid(value) || throw(ArgumentError("invalid schema parameter"))
        _require_term_kind(kind)
        return new(value, kind)
    end
end

formal_symbol(parameter::SchemaParameter) =
    ParameterTerm(parameter.semantic_key, parameter.kind)

struct _SchemaSeal end
const _SCHEMA_SEAL = _SchemaSeal()

struct CheckedSchemaProof
    target::FormalFormula
    checking_theory::TheorySnapshot
    premises::Tuple
    certificate::ProofCertificate
    digest::SemanticDigest

    function CheckedSchemaProof(target::FormalFormula, theory::TheorySnapshot,
            premises::Tuple, certificate::ProofCertificate, digest::SemanticDigest,
            seal::_SchemaSeal)
        seal === _SCHEMA_SEAL || throw(ArgumentError("invalid schema proof seal"))
        all(_builtin_proof_premise, premises) || throw(ArgumentError("foreign schema premise"))
        formulas = Tuple(_resolve_proof_premise(theory, premise) for premise in premises)
        proof_accepted(check_certificate(certificate;
            context=ProofContext(formulas), goal=target)) ||
            throw(ArgumentError("schema proof rejected by kernel"))
        digest == _checked_proof_digest(target, theory.digest,
            theory.profile.digest, premises, certificate) ||
            throw(ArgumentError("invalid schema proof digest"))
        return new(target, theory, premises, certificate, digest)
    end
end

struct TheoremSchema <: AbstractDeclaration
    semantic_key::String
    display_name::String
    parameters::Tuple
    statement::FormalFormula
    refs::Tuple
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function TheoremSchema(key::String, name::String, parameters::Tuple,
            proposition::FormalFormula, refs::Tuple, id::String,
            foundation::SemanticDigest, digest::SemanticDigest, seal::_SchemaSeal)
        seal === _SCHEMA_SEAL || throw(ArgumentError("invalid theorem schema seal"))
        _research_text(key, name)
        _validate_schema_parameters(parameters, proposition)
        _research_refs_match(proposition, refs)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _schema_identity(key, parameters, proposition, refs)
        (id, digest) == expected || throw(ArgumentError("invalid schema identity"))
        return new(key, name, parameters, proposition, refs, id, foundation, digest)
    end
end

function _validate_schema_parameters(parameters::Tuple, proposition::FormalFormula)
    all(parameter -> parameter isa SchemaParameter, parameters) ||
        throw(ArgumentError("foreign schema parameter"))
    keys = Tuple(parameter.semantic_key for parameter in parameters)
    length(keys) == length(unique(keys)) || throw(ArgumentError("duplicate schema parameter"))
    is_portable(proposition) || throw(ArgumentError("session-local schema statement"))
    semantic_digest(proposition)
    is_closed(proposition; parameters=Tuple(formal_symbol(parameter)
        for parameter in parameters)) ||
        throw(ArgumentError("undeclared schema parameter or free bound variable"))
    return nothing
end

function _schema_identity(key::String, parameters::Tuple,
        proposition::FormalFormula, refs::Tuple)
    io = IOBuffer()
    _write_string!(io, semantic_digest(proposition).hex)
    _write_string!(io, string(length(parameters)))
    for parameter in parameters
        _write_string!(io, parameter.semantic_key)
        _write_kind!(io, parameter.kind)
    end
    content = bytes2hex(take!(io))
    values = DeclarationRef[ref for ref in refs]
    return (_declaration_identity(_SEMANTIC_SET_CORE, "TheoremSchema/v1", key,
        content, values),
        _declaration_semantic_digest(_SEMANTIC_SET_CORE, "TheoremSchema/v1",
            key, content, values))
end

function _check_schema_symbols!(theory::TheorySnapshot, node::_FormalIRNode,
        parameters::Tuple)
    if node isa ParameterTerm
        any(parameter -> parameter.semantic_key == node.semantic_id &&
            parameter.kind === node.kind, parameters) ||
            throw(ArgumentError("undeclared or kind-mismatched schema parameter"))
    elseif node isa DeclaredConstantTerm || node isa FormalMapSymbol ||
            node isa FormalRelationSymbol
        found = lookup(theory, node.semantic_id)
        found === nothing && throw(ArgumentError("unknown schema symbol"))
        if node isa DeclaredConstantTerm
            found isa Union{ObjectDeclaration,Definition,SetDeclaration} ||
                throw(ArgumentError("invalid schema constant"))
            formal_kind(node) === (found isa SetDeclaration ? SetKind : ObjectKind) ||
                throw(ArgumentError("schema constant kind mismatch"))
        elseif node isa FormalMapSymbol
            found isa MapDeclaration &&
                semantic_digest(node) == semantic_digest(formal_symbol(found)) ||
                throw(ArgumentError("schema map symbol mismatch"))
        else
            found isa RelationDeclaration &&
                semantic_digest(node) == semantic_digest(formal_symbol(found)) ||
                throw(ArgumentError("schema relation symbol mismatch"))
        end
    end
    for index in 1:fieldcount(typeof(node))
        child = getfield(node, index)
        child isa _FormalIRNode && _check_schema_symbols!(theory, child, parameters)
    end
    return nothing
end

function _schema_refs(theory::TheorySnapshot, proposition::FormalFormula,
        parameters::Tuple)
    _validate_schema_parameters(parameters, proposition)
    _check_schema_symbols!(theory, proposition, parameters)
    return Tuple(declaration_ref(lookup(theory, id)) for id in
        declaration_ids(proposition))
end

semantic_key(schema::TheoremSchema) = schema.semantic_key
display_name(schema::TheoremSchema) = schema.display_name
semantic_id(schema::TheoremSchema) = schema.semantic_id
statement(schema::TheoremSchema) = schema.statement
dependencies(schema::TheoremSchema) = schema.refs
_declaration_foundation(schema::TheoremSchema) = schema.foundation_digest
function _declaration_digest(schema::TheoremSchema)
    _validate_schema_parameters(schema.parameters, schema.statement)
    _research_refs_match(schema.statement, schema.refs)
    id, digest = _schema_identity(schema.semantic_key, schema.parameters,
        schema.statement, schema.refs)
    (id, digest) == (schema.semantic_id, schema.digest) ||
        throw(ArgumentError("invalid schema identity"))
    return digest
end
semantic_digest(schema::TheoremSchema) = _declaration_digest(schema)
declaration_ref(schema::TheoremSchema) =
    DeclarationRef(schema.semantic_id, semantic_digest(schema))
portability(::TheoremSchema) = Portable
is_portable(::TheoremSchema) = true
verification_class(::TheoremSchema) = KernelChecked
proof_artifact_digest(proof::CheckedSchemaProof) = proof.digest
_kernel_admission_evidence(proof::CheckedSchemaProof, parent::SemanticDigest,
    evidence::SemanticDigest) = proof.checking_theory.digest == parent &&
    proof.digest == evidence

function _schema_admission(schema::TheoremSchema, parent::SemanticDigest,
        proof::CheckedSchemaProof)
    proof.checking_theory.digest == parent || throw(ArgumentError("schema proof parent mismatch"))
    semantic_digest(proof.target) == semantic_digest(schema.statement) ||
        throw(ArgumentError("schema proof target mismatch"))
    ref = declaration_ref(schema)
    return AdmissionArtifact(ref, parent, KernelChecked, proof.digest,
        _admission_digest(ref, parent, KernelChecked, proof.digest),
        _ADMISSION_ARTIFACT_SEAL, proof)
end

function _admission_matches(schema::TheoremSchema, admission::AdmissionArtifact)
    admission.evidence isa CheckedSchemaProof || return false
    try
        return semantic_digest(admission) == semantic_digest(_schema_admission(
            schema, admission.parent_theory_digest, admission.evidence))
    catch
        return false
    end
end

function _validate_declaration_parent(theory::TheorySnapshot,
        schema::TheoremSchema)
    _schema_refs(theory, schema.statement, schema.parameters) == schema.refs ||
        throw(ArgumentError("schema dependencies mismatch"))
    return nothing
end

function _validate_admission_parent(theory::TheorySnapshot,
        schema::TheoremSchema, admission::AdmissionArtifact)
    proof = admission.evidence
    proof isa CheckedSchemaProof || throw(ArgumentError("schema lacks checked proof"))
    proof.checking_theory.digest == theory.digest ||
        throw(ArgumentError("schema proof checking theory mismatch"))
    _schema_admission(schema, theory.digest, proof)
    return nothing
end

function declare_theorem_schema(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, parameters::Tuple, proposition::FormalFormula,
        premises::Tuple, certificate::ProofCertificate)
    k, n = String(key), String(name)
    _research_text(k, n)
    _contains_semantic_key(theory, k) && throw(DuplicateSemanticKeyError(k))
    refs = _schema_refs(theory, proposition, parameters)
    id, digest = _schema_identity(k, parameters, proposition, refs)
    schema = TheoremSchema(k, n, parameters, proposition, refs, id,
        theory.profile.digest, digest, _SCHEMA_SEAL)
    proof_digest = _checked_proof_digest(proposition, theory.digest,
        theory.profile.digest, premises, certificate)
    proof = CheckedSchemaProof(proposition, theory, premises, certificate,
        proof_digest, _SCHEMA_SEAL)
    admission = _schema_admission(schema, theory.digest, proof)
    return _extend_checked_entry(theory, schema, admission), schema
end

function _substitute_schema_node(node, replacements::Tuple)
    replace(value) = begin
        result = value
        for (key, term) in replacements
            result = substitute_parameter(result, key, term)
        end
        result
    end
    node isa HypothesisNode && return node
    node isa AndIntroNode && return node
    node isa AndElimLeftNode && return node
    node isa AndElimRightNode && return node
    node isa OrIntroLeftNode && return OrIntroLeftNode(node.child, replace(node.right))
    node isa OrIntroRightNode && return OrIntroRightNode(replace(node.left), node.child)
    node isa OrElimNode && return node
    node isa ImplicationIntroNode && return ImplicationIntroNode(
        replace(node.antecedent), node.child)
    node isa ImplicationElimNode && return node
    node isa FalseElimNode && return FalseElimNode(node.child, replace(node.target))
    node isa ForAllIntroNode && return ForAllIntroNode(replace(node.target),
        node.eigenvariable, node.child)
    node isa ForAllElimNode && return ForAllElimNode(node.child, replace(node.argument))
    node isa ExistsIntroNode && return ExistsIntroNode(replace(node.target),
        replace(node.witness), node.child)
    node isa ExistsElimNode && return node
    throw(ArgumentError("unknown schema proof node"))
end

"""Instantiate rigid parameters, then replay the specialized proof in a theory."""
function instantiate_schema(theory::TheorySnapshot, schema::TheoremSchema,
        replacements::Tuple, key::AbstractString, name::AbstractString)
    entry = _entry_for(theory, declaration_ref(schema))
    proof = entry.admission.evidence
    proof isa CheckedSchemaProof || throw(ArgumentError("schema has no proof"))
    length(replacements) == length(schema.parameters) ||
        throw(ArgumentError("missing or extra schema replacements"))
    for (parameter, pair) in zip(schema.parameters, replacements)
        pair isa Pair || throw(ArgumentError("schema replacement must be keyed"))
        String(pair.first) == parameter.semantic_key ||
            throw(ArgumentError("schema replacement key mismatch"))
        term = pair.second
        term isa FormalTerm && formal_kind(term) === parameter.kind ||
            throw(ArgumentError("schema replacement kind mismatch"))
        is_portable(term) && isempty(free_variables(term)) ||
            throw(ArgumentError("schema replacement must be closed and portable"))
        semantic_digest(term)
        _check_research_symbols!(theory, term)
    end
    values = Tuple((String(pair.first), pair.second) for pair in replacements)
    target = schema.statement
    for (parameter, term) in values
        target = substitute_parameter(target, parameter, term)
    end
    specialized = ProofCertificate(Tuple(_substitute_schema_node(node, values)
        for node in proof.certificate.nodes), proof.certificate.root)
    checked = checked_proof(theory, target, proof.premises, specialized)
    return declare_theorem(theory, key, name, target, checked)
end
