"""Finite limits applied before allocating or recursively decoding hostile bytes."""
Base.@kwdef struct ReplayLimits
    max_bytes::Int = 64_000_000
    max_string_bytes::Int = 1_000_000
    max_depth::Int = 512
    max_nodes::Int = 1_000_000
    max_proof_nodes::Int = 100_000
    max_declarations::Int = 1_000
    max_collection::Int = 100_000
end

struct PortableArtifactParseError <: Exception
    message::String
end
Base.showerror(io::IO, error::PortableArtifactParseError) = print(io, error.message)
struct PortableArtifactLimitError <: Exception
    message::String
end
Base.showerror(io::IO, error::PortableArtifactLimitError) = print(io, error.message)
struct PortableArtifactVersionError <: Exception
    version::Int
end
Base.showerror(io::IO, error::PortableArtifactVersionError) =
    print(io, "unsupported portable artifact version ", error.version)
struct DigestMismatchError <: Exception
    field::String
end
Base.showerror(io::IO, error::DigestMismatchError) =
    print(io, "portable artifact digest mismatch: ", error.field)

const PORTABLE_FORMAT_VERSION = 1
const _PORTABLE_MAGIC = collect(codeunits("SetSemanticsPortableArtifact"))

_wbyte(io::IO, value::Integer) = write(io, UInt8(value))
function _wu32(io::IO, value::Integer)
    0 <= value <= typemax(UInt32) || throw(ArgumentError("portable integer out of range"))
    number = UInt32(value)
    for shift in (24, 16, 8, 0)
        _wbyte(io, (number >> shift) & 0xff)
    end
    return nothing
end
function _wstr(io::IO, value::AbstractString)
    data = collect(codeunits(String(value)))
    isvalid(String(value)) || throw(ArgumentError("invalid UTF-8 string"))
    _wu32(io, length(data))
    write(io, data)
    return nothing
end
_wdigest(io::IO, digest::SemanticDigest) = _wstr(io, digest.hex)
function _wref(io::IO, ref::DeclarationRef)
    _wstr(io, ref.semantic_id)
    _wdigest(io, ref.digest)
    return nothing
end

mutable struct _PortableReader
    bytes::Vector{UInt8}
    position::Int
    nodes::Int
    limits::ReplayLimits
end
function _reader(bytes::AbstractVector{UInt8}, limits::ReplayLimits)
    length(bytes) <= limits.max_bytes || throw(PortableArtifactLimitError(
        "artifact exceeds byte limit"))
    return _PortableReader(collect(bytes), 1, 0, limits)
end
function _rbyte(reader::_PortableReader)
    reader.position <= length(reader.bytes) || throw(PortableArtifactParseError(
        "truncated artifact"))
    value = reader.bytes[reader.position]
    reader.position += 1
    return value
end
function _ru32(reader::_PortableReader)
    value = UInt32(0)
    for _ in 1:4
        value = (value << 8) | UInt32(_rbyte(reader))
    end
    return Int(value)
end
function _rstr(reader::_PortableReader)
    count = _ru32(reader)
    count <= reader.limits.max_string_bytes || throw(PortableArtifactLimitError(
        "string exceeds byte limit"))
    count <= length(reader.bytes) - reader.position + 1 ||
        throw(PortableArtifactParseError("truncated string"))
    result = String(copy(reader.bytes[reader.position:reader.position + count - 1]))
    reader.position += count
    isvalid(result) || throw(PortableArtifactParseError("invalid UTF-8 string"))
    return result
end
_rdigest(reader::_PortableReader) = SemanticDigest(_rstr(reader))
_rref(reader::_PortableReader) = DeclarationRef(_rstr(reader), _rdigest(reader))
function _rcollection(reader::_PortableReader; maximum::Int=reader.limits.max_collection)
    count = _ru32(reader)
    count <= maximum || throw(PortableArtifactLimitError("collection exceeds limit"))
    return count
end
function _rtick(reader::_PortableReader, depth::Int)
    depth <= reader.limits.max_depth || throw(PortableArtifactLimitError(
        "artifact nesting exceeds limit"))
    reader.nodes += 1
    reader.nodes <= reader.limits.max_nodes || throw(PortableArtifactLimitError(
        "artifact node count exceeds limit"))
    return nothing
end

function _wkind(io::IO, kind::FormalKind)
    kind === ObjectKind && return _wbyte(io, 1)
    kind === SetKind && return _wbyte(io, 2)
    kind === MapKind && return _wbyte(io, 3)
    kind === RelationKind && return _wbyte(io, 4)
    throw(ArgumentError("unsupported formal kind"))
end
function _rkind(reader::_PortableReader)
    tag = _rbyte(reader)
    tag == 1 && return ObjectKind
    tag == 2 && return SetKind
    tag == 3 && return MapKind
    tag == 4 && return RelationKind
    throw(PortableArtifactParseError("unknown formal kind"))
end

"""Explicit stable tags for every portable formal IR node."""
function _wformal(io::IO, node::_FormalIRNode, depth::Int=0)
    depth <= _FORMAL_DIGEST_MAX_DEPTH || throw(ArgumentError(
        "formal encoding exceeds depth limit"))
    is_portable(node) || throw(ArgumentError("session-local formal syntax"))
    child(value) = _wformal(io, value, depth + 1)
    if node isa BoundVariableTerm
        _wbyte(io, 1); _wu32(io, node.index); _wkind(io, node.kind)
    elseif node isa ParameterTerm
        _wbyte(io, 2); _wstr(io, node.semantic_id); _wkind(io, node.kind)
    elseif node isa DeclaredConstantTerm
        _wbyte(io, 3); _wstr(io, node.semantic_id); _wkind(io, node.kind)
    elseif node isa FormalMapSymbol
        _wbyte(io, 4); _wstr(io, node.semantic_id)
        child(node.source_set); child(node.actual_domain); child(node.target_set)
        _wkind(io, node.argument_kind); _wkind(io, node.result_kind)
    elseif node isa FormalRelationSymbol
        _wbyte(io, 5); _wstr(io, node.semantic_id)
        child(node.left_set); child(node.right_set)
        _wkind(io, node.left_kind); _wkind(io, node.right_kind)
    elseif node isa MapApplicationTerm
        _wbyte(io, 6); child(node.map); child(node.argument); child(node.qualification)
    elseif node isa PairTerm
        _wbyte(io, 7); child(node.product); child(node.first); child(node.second)
        child(node.first_qualification); child(node.second_qualification)
    elseif node isa ProductSetTerm
        _wbyte(io, 8); child(node.left_set); child(node.right_set)
    elseif node isa _PhaseFSetTerm
        _phase_f_wformal(io, node, depth)
    elseif node isa IdentityMapTerm
        _wbyte(io, 31); child(node.carrier); _wkind(io, node.element_kind)
    elseif node isa CompositeMapTerm
        _wbyte(io, 32); child(node.after); child(node.before)
    elseif node isa IdentityRelationTerm
        _wbyte(io, 33); child(node.carrier); _wkind(io, node.element_kind)
    elseif node isa ConverseRelationTerm
        _wbyte(io, 34); child(node.relation)
    elseif node isa CompositeRelationTerm
        _wbyte(io, 35); child(node.after); child(node.before)
    elseif node isa RestrictedRelationTerm
        _wbyte(io, 36); child(node.relation); child(node.left_subset)
        child(node.right_subset)
    elseif node isa MapGraphRelationTerm
        _wbyte(io, 37); child(node.map)
    elseif node isa BottomFormula
        _wbyte(io, 9)
    elseif node isa MembershipFormula
        _wbyte(io, 10); child(node.element); child(node.set)
    elseif node isa SubsetFormula
        _wbyte(io, 11); child(node.subset); child(node.ambient)
    elseif node isa ElementEqualityFormula
        _wbyte(io, 12); child(node.context); child(node.left); child(node.right)
        child(node.left_qualification); child(node.right_qualification)
    elseif node isa RelationFormula
        _wbyte(io, 13); child(node.relation); child(node.left); child(node.right)
        child(node.left_qualification); child(node.right_qualification)
    elseif node isa AndFormula
        _wbyte(io, 14); child(node.left); child(node.right)
    elseif node isa OrFormula
        _wbyte(io, 15); child(node.left); child(node.right)
    elseif node isa ImpliesFormula
        _wbyte(io, 16); child(node.antecedent); child(node.consequent)
    elseif node isa ForAllInFormula
        _wbyte(io, 17); child(node.domain); _wkind(io, node.binder_kind); child(node.body)
    elseif node isa ExistsInFormula
        _wbyte(io, 18); child(node.domain); _wkind(io, node.binder_kind); child(node.body)
    else
        throw(ArgumentError("unknown portable formal IR node"))
    end
    return nothing
end

_rterm(reader, depth) = begin
    node = _rformal(reader, depth)
    node isa FormalTerm || throw(PortableArtifactParseError("expected formal term"))
    node
end
_rformula(reader, depth) = begin
    node = _rformal(reader, depth)
    node isa FormalFormula || throw(PortableArtifactParseError("expected formal formula"))
    node
end

function _rformal(reader::_PortableReader, depth::Int=0)
    _rtick(reader, depth)
    tag = _rbyte(reader)
    term() = _rterm(reader, depth + 1)
    formula() = _rformula(reader, depth + 1)
    tag == 1 && return BoundVariableTerm(_ru32(reader), _rkind(reader))
    tag == 2 && return ParameterTerm(_rstr(reader), _rkind(reader))
    tag == 3 && return DeclaredConstantTerm(_rstr(reader), _rkind(reader))
    tag == 4 && return FormalMapSymbol(_rstr(reader), term(), term(), term(),
        _rkind(reader), _rkind(reader))
    tag == 5 && return FormalRelationSymbol(_rstr(reader), term(), term(),
        _rkind(reader), _rkind(reader))
    tag == 6 && return _make_map_application(term(), term(), formula())
    tag == 7 && return _make_pair(term(), term(), term(), formula(), formula())
    tag == 8 && return ProductSetTerm(term(), term())
    tag == 31 && return identity_map(term(); element_kind=_rkind(reader))
    tag == 32 && return compose_maps(term(), term())
    tag == 33 && return identity_relation(term(); element_kind=_rkind(reader))
    tag == 34 && return converse_relation(term())
    tag == 35 && return compose_relations(term(), term())
    tag == 36 && return restrict_relation(term(), term(), term())
    tag == 37 && return map_graph_relation(term())
    tag == 9 && return BottomFormula()
    tag == 10 && return MembershipFormula(term(), term())
    tag == 11 && return SubsetFormula(term(), term())
    tag == 12 && return _make_element_equality(term(), term(), term(),
        formula(), formula())
    tag == 13 && return _make_relation_formula(term(), term(), term(),
        formula(), formula())
    tag == 14 && return AndFormula(formula(), formula())
    tag == 15 && return OrFormula(formula(), formula())
    tag == 16 && return ImpliesFormula(formula(), formula())
    tag == 17 && return _make_forall_in(term(), _rkind(reader), formula())
    tag == 18 && return _make_exists_in(term(), _rkind(reader), formula())
    19 <= tag <= 30 && return _phase_f_rformal(reader, tag, depth)
    throw(PortableArtifactParseError("unknown formal IR tag"))
end

function _wpremise(io::IO, premise::AbstractProofPremise)
    if premise isa TopLevelAxiomPremise
        _wbyte(io, 1); _wref(io, premise.reference)
    elseif premise isa TheoremPremise
        _wbyte(io, 2); _wref(io, premise.reference)
    elseif premise isa AdmissionAssumptionPremise
        _wbyte(io, 3); _wdigest(io, premise.reference.entry_digest)
        _wstr(io, premise.reference.label); _wdigest(io, premise.reference.digest)
    else
        throw(ArgumentError("foreign proof premise"))
    end
    return nothing
end
function _rpremise(reader::_PortableReader)
    _rtick(reader, 0)
    tag = _rbyte(reader)
    tag == 1 && return TopLevelAxiomPremise(_rref(reader))
    tag == 2 && return TheoremPremise(_rref(reader))
    tag == 3 && return AdmissionAssumptionPremise(AdmissionAssumptionRef(
        _rdigest(reader), _rstr(reader), _rdigest(reader)))
    throw(PortableArtifactParseError("unknown proof premise tag"))
end

function _wproofnode(io::IO, node)
    if node isa HypothesisNode
        _wbyte(io, 1); _wu32(io, node.index)
    elseif node isa AndIntroNode
        _wbyte(io, 2); _wu32(io, node.left); _wu32(io, node.right)
    elseif node isa AndElimLeftNode
        _wbyte(io, 3); _wu32(io, node.child)
    elseif node isa AndElimRightNode
        _wbyte(io, 4); _wu32(io, node.child)
    elseif node isa OrIntroLeftNode
        _wbyte(io, 5); _wu32(io, node.child); _wformal(io, node.right)
    elseif node isa OrIntroRightNode
        _wbyte(io, 6); _wformal(io, node.left); _wu32(io, node.child)
    elseif node isa OrElimNode
        _wbyte(io, 7); _wu32(io, node.disjunction)
        _wu32(io, node.left_case); _wu32(io, node.right_case)
    elseif node isa ImplicationIntroNode
        _wbyte(io, 8); _wformal(io, node.antecedent); _wu32(io, node.child)
    elseif node isa ImplicationElimNode
        _wbyte(io, 9); _wu32(io, node.implication); _wu32(io, node.argument)
    elseif node isa FalseElimNode
        _wbyte(io, 10); _wu32(io, node.child); _wformal(io, node.target)
    elseif node isa ForAllIntroNode
        _wbyte(io, 11); _wformal(io, node.target)
        _wformal(io, node.eigenvariable); _wu32(io, node.child)
    elseif node isa ForAllElimNode
        _wbyte(io, 12); _wu32(io, node.child); _wformal(io, node.argument)
    elseif node isa ExistsIntroNode
        _wbyte(io, 13); _wformal(io, node.target)
        _wformal(io, node.witness); _wu32(io, node.child)
    elseif node isa ExistsElimNode
        _wbyte(io, 14); _wu32(io, node.existential)
        _wformal(io, node.eigenvariable); _wu32(io, node.branch)
    else
        throw(ArgumentError("unknown proof node"))
    end
    return nothing
end

function _rproofnode(reader::_PortableReader)
    _rtick(reader, 0)
    tag = _rbyte(reader)
    tag == 1 && return HypothesisNode(_ru32(reader))
    tag == 2 && return AndIntroNode(_ru32(reader), _ru32(reader))
    tag == 3 && return AndElimLeftNode(_ru32(reader))
    tag == 4 && return AndElimRightNode(_ru32(reader))
    tag == 5 && return OrIntroLeftNode(_ru32(reader), _rformula(reader, 0))
    tag == 6 && return OrIntroRightNode(_rformula(reader, 0), _ru32(reader))
    tag == 7 && return OrElimNode(_ru32(reader), _ru32(reader), _ru32(reader))
    tag == 8 && return ImplicationIntroNode(_rformula(reader, 0), _ru32(reader))
    tag == 9 && return ImplicationElimNode(_ru32(reader), _ru32(reader))
    tag == 10 && return FalseElimNode(_ru32(reader), _rformula(reader, 0))
    if tag == 11
        target = _rformula(reader, 0)
        eigen = _rterm(reader, 0)
        eigen isa ParameterTerm || throw(PortableArtifactParseError("invalid eigenvariable"))
        return ForAllIntroNode(target, eigen, _ru32(reader))
    end
    tag == 12 && return ForAllElimNode(_ru32(reader), _rterm(reader, 0))
    tag == 13 && return ExistsIntroNode(_rformula(reader, 0),
        _rterm(reader, 0), _ru32(reader))
    if tag == 14
        existential = _ru32(reader)
        eigen = _rterm(reader, 0)
        eigen isa ParameterTerm || throw(PortableArtifactParseError("invalid eigenvariable"))
        return ExistsElimNode(existential, eigen, _ru32(reader))
    end
    throw(PortableArtifactParseError("unknown proof rule tag"))
end

function _wproof(io::IO, proof::Union{CheckedProofArtifact,CheckedSchemaProof})
    _wformal(io, proof.target)
    _wdigest(io, proof.checking_theory.digest)
    _wu32(io, length(proof.premises))
    for premise in proof.premises
        _wpremise(io, premise)
    end
    _wu32(io, length(proof.certificate.nodes))
    _wu32(io, proof.certificate.root)
    for node in proof.certificate.nodes
        _wproofnode(io, node)
    end
    _wdigest(io, proof.digest)
    return nothing
end
function _rproof(reader::_PortableReader)
    target = _rformula(reader, 0)
    checking = _rdigest(reader)
    count = _rcollection(reader)
    premises = Tuple(_rpremise(reader) for _ in 1:count)
    node_count = _rcollection(reader; maximum=reader.limits.max_proof_nodes)
    root = _ru32(reader)
    nodes = Tuple(_rproofnode(reader) for _ in 1:node_count)
    certificate = ProofCertificate(nodes, root)
    return (target, checking, premises, certificate, _rdigest(reader))
end
