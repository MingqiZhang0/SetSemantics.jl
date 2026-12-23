"""Verification status, independent of runtime judgment evidence and portability."""
@enum VerificationClass::UInt8 begin
    AdmissionChecked
    KernelChecked
    DefinitionChecked
    Assumed
    Unverified
end

"""An immutable SHA-256 digest represented by canonical lowercase hexadecimal."""
struct SemanticDigest
    hex::String

    function SemanticDigest(hex::AbstractString)
        value = String(hex)
        ncodeunits(value) == 64 || throw(ArgumentError(
            "a semantic digest must contain 64 lowercase hexadecimal digits"))
        all(character -> ('0' <= character <= '9') || ('a' <= character <= 'f'), value) ||
            throw(ArgumentError("a semantic digest must be lowercase hexadecimal"))
        return new(value)
    end
end

Base.:(==)(left::SemanticDigest, right::SemanticDigest) = left.hex == right.hex
Base.isequal(left::SemanticDigest, right::SemanticDigest) = isequal(left.hex, right.hex)
Base.hash(digest::SemanticDigest, seed::UInt) = hash(digest.hex, seed)
Base.show(io::IO, digest::SemanticDigest) = print(io, digest.hex)
Base.String(digest::SemanticDigest) = digest.hex

"""The package-owned foundation profile available in Phase D."""
struct FoundationProfile
    semantic_id::String
    display_label::String
    digest::SemanticDigest

    function FoundationProfile(semantic_id::AbstractString,
            display_label::AbstractString, digest::SemanticDigest, ::Val{:builtin})
        isempty(semantic_id) && throw(ArgumentError("foundation id cannot be empty"))
        isempty(display_label) && throw(ArgumentError("foundation label cannot be empty"))
        isvalid(semantic_id) && isvalid(display_label) || throw(ArgumentError(
            "foundation text must be valid UTF-8"))
        return new(String(semantic_id), String(display_label), digest)
    end
end

function _digest_bytes(domain::AbstractString, payload::AbstractVector{UInt8})
    io = IOBuffer()
    _write_string!(io, domain)
    _write_bytes!(io, payload)
    return SemanticDigest(bytes2hex(SHA.sha256(take!(io))))
end

"""A stable reference to a declaration, verified against a TheorySnapshot on use."""
struct DeclarationRef
    semantic_id::String
    digest::SemanticDigest

    function DeclarationRef(semantic_id::AbstractString, digest::SemanticDigest)
        isempty(semantic_id) && throw(ArgumentError(
            "a declaration reference needs a nonempty semantic id"))
        isvalid(semantic_id) || throw(ArgumentError(
            "a declaration reference id must be valid UTF-8"))
        return new(String(semantic_id), digest)
    end
end

Base.:(==)(left::DeclarationRef, right::DeclarationRef) =
    left.semantic_id == right.semantic_id && left.digest == right.digest
Base.isequal(left::DeclarationRef, right::DeclarationRef) =
    isequal(left.semantic_id, right.semantic_id) && isequal(left.digest, right.digest)
Base.hash(reference::DeclarationRef, seed::UInt) =
    hash(reference.digest, hash(reference.semantic_id, seed))

semantic_digest(reference::DeclarationRef) = reference.digest

"""Return the stable digest of canonical package-owned portable formal syntax."""
function semantic_digest(node::Union{FormalTerm,FormalFormula})
    io = IOBuffer()
    _write_formal_node!(io, node, 0, Ref(0))
    return _digest_bytes(node isa FormalTerm ?
        "SetSemantics/FormalTerm/v1" : "SetSemantics/FormalFormula/v1", take!(io))
end

function semantic_digest(family::FormalSetFamily)
    io = IOBuffer()
    count = Ref(0)
    _write_formal_node!(io, family.index_set, 0, count)
    _write_kind!(io, family.index_kind)
    _write_formal_node!(io, family.ambient, 0, count)
    _write_kind!(io, family.element_kind)
    _write_formal_node!(io, family.body, 0, count)
    return _digest_bytes("SetSemantics/FormalSetFamily/v1", take!(io))
end

function declaration_ids(family::FormalSetFamily)
    ids = Set{String}()
    counter = Ref(0)
    _collect_declaration_ids!(ids, family.index_set, 0, counter)
    _collect_declaration_ids!(ids, family.ambient, 0, counter)
    _collect_declaration_ids!(ids, family.body, 0, counter)
    return Tuple(sort!(collect(ids)))
end

const _FORMAL_DIGEST_MAX_DEPTH = 512
const _FORMAL_DIGEST_MAX_NODES = 1_000_000

function _write_bytes!(io::IO, bytes::AbstractVector{UInt8})
    n = UInt64(length(bytes))
    for shift in 56:-8:0
        write(io, UInt8((n >> shift) & 0xff))
    end
    write(io, bytes)
    return nothing
end

function _write_string!(io::IO, value::AbstractString)
    text = String(value)
    isvalid(text) || throw(ArgumentError("portable semantic strings must be valid UTF-8"))
    return _write_bytes!(io, collect(codeunits(text)))
end

function _write_tag!(io::IO, tag::AbstractString)
    _write_string!(io, tag)
    return nothing
end

const _SEMANTIC_SET_CORE_ID = "setsemantics.foundation.semantic-set-core.v1"
const _SEMANTIC_SET_CORE_DIGEST = _digest_bytes(
    "SetSemantics/FoundationProfile/v1", collect(codeunits(_SEMANTIC_SET_CORE_ID)))
const _SEMANTIC_SET_CORE = FoundationProfile(_SEMANTIC_SET_CORE_ID,
    "Semantic Set Core", _SEMANTIC_SET_CORE_DIGEST, Val(:builtin))

"""Return the stable intuitionistic SemanticSetCore foundation profile."""
SemanticSetCore() = _SEMANTIC_SET_CORE

foundation_id(profile::FoundationProfile) = profile.semantic_id
foundation_label(profile::FoundationProfile) = profile.display_label
semantic_digest(profile::FoundationProfile) = profile.digest

"""A stable logical symbol key paired with presentation-only display metadata."""
struct SymbolDescriptor
    semantic_key::String
    display_name::String

    function SymbolDescriptor(semantic_key::AbstractString, display_name::AbstractString)
        isempty(semantic_key) && throw(ArgumentError("symbol semantic key cannot be empty"))
        isempty(display_name) && throw(ArgumentError("symbol display name cannot be empty"))
        isvalid(semantic_key) && isvalid(display_name) || throw(ArgumentError(
            "symbol text must be valid UTF-8"))
        return new(String(semantic_key), String(display_name))
    end
end

semantic_digest(symbol::SymbolDescriptor) = _digest_bytes(
    "SetSemantics/SymbolKey/v1", collect(codeunits(symbol.semantic_key)))

abstract type AbstractDeclaration end

struct _ObjectDeclarationSeal end
const _OBJECT_DECLARATION_SEAL = _ObjectDeclarationSeal()

"""An admitted uninterpreted object symbol; it makes no set/map/relation claim."""
struct ObjectDeclaration <: AbstractDeclaration
    semantic_key::String
    display_name::String
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function ObjectDeclaration(semantic_key::String, display_name::String,
            semantic_id::String, foundation_digest::SemanticDigest,
            digest::SemanticDigest,
            seal::_ObjectDeclarationSeal)
        seal === _OBJECT_DECLARATION_SEAL || throw(ArgumentError("invalid declaration seal"))
        !isempty(semantic_key) && !isempty(display_name) &&
            isvalid(semantic_key) && isvalid(display_name) ||
            throw(ArgumentError("invalid object declaration text"))
        foundation_digest == _SEMANTIC_SET_CORE_DIGEST ||
            throw(ArgumentError("invalid object foundation"))
        semantic_id == _object_semantic_id(_SEMANTIC_SET_CORE, semantic_key) ||
            throw(ArgumentError("invalid object semantic id"))
        digest == _object_declaration_digest(_SEMANTIC_SET_CORE, semantic_key) ||
            throw(ArgumentError("invalid object declaration digest"))
        return new(semantic_key, display_name, semantic_id, foundation_digest, digest)
    end
end

struct _TheorySnapshotSeal end
const _THEORY_SNAPSHOT_SEAL = _TheorySnapshotSeal()

struct _AdmissionArtifactSeal end
const _ADMISSION_ARTIFACT_SEAL = _AdmissionArtifactSeal()

"""Package-checked admission evidence, separate from intrinsic declaration identity."""
struct AdmissionArtifact
    declaration::DeclarationRef
    parent_theory_digest::SemanticDigest
    verification::VerificationClass
    evidence_digest::SemanticDigest
    digest::SemanticDigest
    evidence::Any

    function AdmissionArtifact(declaration::DeclarationRef,
            parent_theory_digest::SemanticDigest, verification::VerificationClass,
            evidence_digest::SemanticDigest, digest::SemanticDigest,
            seal::_AdmissionArtifactSeal, evidence=nothing)
        seal === _ADMISSION_ARTIFACT_SEAL || throw(ArgumentError("invalid admission seal"))
        verification in (AdmissionChecked, KernelChecked, DefinitionChecked, Assumed, Unverified) ||
            throw(ArgumentError("unsupported admission class"))
        verification === KernelChecked && !_kernel_admission_evidence(evidence,
            parent_theory_digest, evidence_digest) &&
            throw(ArgumentError("KernelChecked admission requires checked proof evidence"))
        digest == _admission_digest(declaration, parent_theory_digest,
            verification, evidence_digest) ||
            throw(ArgumentError("invalid admission digest"))
        return new(declaration, parent_theory_digest, verification, evidence_digest, digest,
            evidence)
    end
end

_kernel_admission_evidence(::Any, ::SemanticDigest, ::SemanticDigest) = false

_admission_digest(declaration::DeclarationRef, parent::SemanticDigest,
        verification::VerificationClass, evidence::SemanticDigest) =
    _hash_fields("SetSemantics/AdmissionArtifact/v1", declaration.semantic_id,
        declaration.digest.hex, parent.hex, string(verification), evidence.hex)

_object_admission(declaration::ObjectDeclaration, parent::SemanticDigest) = begin
    evidence = _hash_fields("SetSemantics/ObjectAdmission/v1", "no obligations")
    reference = declaration_ref(declaration)
    AdmissionArtifact(reference, parent, AdmissionChecked, evidence,
        _admission_digest(reference, parent, AdmissionChecked, evidence),
        _ADMISSION_ARTIFACT_SEAL)
end

semantic_digest(artifact::AdmissionArtifact) = artifact.digest
verification_class(artifact::AdmissionArtifact) = artifact.verification

struct _TheoryEntrySeal end
const _THEORY_ENTRY_SEAL = _TheoryEntrySeal()

"""One intrinsic declaration with the evidence used to admit it."""
struct TheoryEntry
    declaration::AbstractDeclaration
    admission::AdmissionArtifact
    digest::SemanticDigest

    function TheoryEntry(declaration::AbstractDeclaration, admission::AdmissionArtifact,
            digest::SemanticDigest, seal::_TheoryEntrySeal)
        seal === _THEORY_ENTRY_SEAL || throw(ArgumentError("invalid entry seal"))
        _admission_matches(declaration, admission) ||
            throw(ArgumentError("invalid declaration admission"))
        digest == _entry_digest(declaration, admission) ||
            throw(ArgumentError("invalid entry digest"))
        return new(declaration, admission, digest)
    end
end

_admission_matches(::AbstractDeclaration, ::AdmissionArtifact) = false
_admission_matches(declaration::ObjectDeclaration, admission::AdmissionArtifact) =
    semantic_digest(admission) == semantic_digest(_object_admission(declaration,
        admission.parent_theory_digest))

_entry_digest(declaration::AbstractDeclaration, admission::AdmissionArtifact) =
    _hash_digests("SetSemantics/TheoryEntry/v1", semantic_digest(declaration),
        semantic_digest(admission))

semantic_digest(entry::TheoryEntry) = entry.digest
verification_class(entry::TheoryEntry) = verification_class(entry.admission)

_object_entry(declaration::ObjectDeclaration, parent::SemanticDigest) = begin
    admission = _object_admission(declaration, parent)
    TheoryEntry(declaration, admission, _entry_digest(declaration, admission),
        _THEORY_ENTRY_SEAL)
end

"""An immutable theory root or persistent one-declaration extension."""
struct TheorySnapshot
    profile::FoundationProfile
    parent::Union{Nothing,TheorySnapshot}
    added::Union{Nothing,TheoryEntry}
    digest::SemanticDigest

    function TheorySnapshot(profile::FoundationProfile,
            parent::Union{Nothing,TheorySnapshot},
            added::Union{Nothing,TheoryEntry}, digest::SemanticDigest,
            seal::_TheorySnapshotSeal)
        seal === _THEORY_SNAPSHOT_SEAL || throw(ArgumentError("invalid theory seal"))
        profile === _SEMANTIC_SET_CORE || throw(ArgumentError("unknown foundation"))
        if parent === nothing
            added === nothing && digest == _theory_digest(profile, nothing, nothing) ||
                throw(ArgumentError("invalid root theory digest"))
        else
            parent.profile === profile || throw(ArgumentError("foundation mismatch"))
            added isa TheoryEntry || throw(ArgumentError("unknown theory entry"))
            entry = added::TheoryEntry
            declaration = entry.declaration
            is_portable(declaration) || throw(ArgumentError("session-local declaration"))
            _contains_semantic_key(parent, semantic_key(declaration)) &&
                throw(DuplicateSemanticKeyError(semantic_key(declaration)))
            entry.admission.parent_theory_digest == parent.digest ||
                throw(ArgumentError("admission parent mismatch"))
            _declaration_foundation(declaration) == profile.digest ||
                throw(ArgumentError("declaration foundation mismatch"))
            _declaration_digest(declaration) == semantic_digest(declaration) ||
                throw(ArgumentError("invalid declaration digest"))
            _validate_entry_parent(parent, entry)
            _admission_matches(declaration, entry.admission) ||
                throw(ArgumentError("invalid admission evidence"))
            entry.digest == _entry_digest(declaration, entry.admission) ||
                throw(ArgumentError("invalid entry digest"))
            digest == _theory_digest(profile, parent.digest, entry.digest) ||
                throw(ArgumentError("invalid theory digest"))
        end
        return new(profile, parent, added, digest)
    end
end

_validate_declaration_parent(::TheorySnapshot, ::ObjectDeclaration) = nothing
function _validate_entry_parent(parent::TheorySnapshot, entry::TheoryEntry)
    _validate_declaration_parent(parent, entry.declaration)
    _validate_admission_parent(parent, entry.declaration, entry.admission)
    return nothing
end
_validate_admission_parent(::TheorySnapshot, ::AbstractDeclaration,
    ::AdmissionArtifact) = nothing

"""Raised when a semantic key is already present in a theory lineage."""
struct DuplicateSemanticKeyError <: Exception
    semantic_key::String
end
Base.showerror(io::IO, error::DuplicateSemanticKeyError) = print(io,
    "semantic key is already declared in this theory: ", error.semantic_key)

"""Raised when a declaration reference cannot be resolved by exact identity."""
struct UnknownDeclarationReferenceError <: Exception
    reference::DeclarationRef
end
Base.showerror(io::IO, error::UnknownDeclarationReferenceError) = print(io,
    "unknown declaration reference ", error.reference.semantic_id)

_hash_fields(domain::AbstractString, fields::AbstractString...) = begin
    io = IOBuffer()
    for field in fields
        _write_string!(io, field)
    end
    _digest_bytes(domain, take!(io))
end

function _hash_digests(domain::AbstractString, fields::SemanticDigest...)
    io = IOBuffer()
    for field in fields
        _write_string!(io, field.hex)
    end
    return _digest_bytes(domain, take!(io))
end

function _declaration_identity(profile::FoundationProfile, category::String,
        semantic_key::String, intrinsic_content::String,
        dependency_refs::AbstractVector{DeclarationRef})
    io = IOBuffer()
    for field in (profile.digest.hex, category, semantic_key, intrinsic_content)
        _write_string!(io, field)
    end
    ordered = sort!(unique(collect(dependency_refs)); by=ref ->
        (ref.semantic_id, ref.digest.hex))
    _write_string!(io, string(length(ordered)))
    for ref in ordered
        _write_string!(io, ref.semantic_id)
        _write_string!(io, ref.digest.hex)
    end
    identity = _digest_bytes("SetSemantics/DeclarationIdentity/v2", take!(io))
    return "ss2:" * identity.hex
end

function _declaration_semantic_digest(profile::FoundationProfile, category::String,
        semantic_key::String, intrinsic_content::String,
        dependency_refs::AbstractVector{DeclarationRef})
    id = _declaration_identity(profile, category, semantic_key, intrinsic_content,
        dependency_refs)
    return _hash_fields("SetSemantics/DeclarationDigest/v2", id)
end

_object_semantic_id(profile::FoundationProfile, semantic_key::String) =
    _declaration_identity(profile, "ObjectDeclaration/v1", semantic_key,
        "ObjectKind", DeclarationRef[])

_object_declaration_digest(profile::FoundationProfile, semantic_key::String) =
    _declaration_semantic_digest(profile, "ObjectDeclaration/v1", semantic_key,
        "ObjectKind", DeclarationRef[])

function _theory_digest(profile::FoundationProfile, parent_digest::Union{Nothing,SemanticDigest},
        declaration_digest::Union{Nothing,SemanticDigest})
    if parent_digest === nothing
        return _hash_digests("SetSemantics/TheorySnapshot/v1", profile.digest)
    end
    declaration_digest === nothing && throw(ArgumentError(
        "a non-root theory snapshot needs an admitted declaration"))
    return _hash_digests("SetSemantics/TheorySnapshot/v2", parent_digest,
        declaration_digest)
end

"""Create an empty immutable theory under a package-owned foundation profile."""
function TheorySnapshot(profile::FoundationProfile=SemanticSetCore())
    profile === _SEMANTIC_SET_CORE || throw(ArgumentError(
        "only package-owned foundation profiles can be used in Phase D"))
    digest = _theory_digest(profile, nothing, nothing)
    return TheorySnapshot(profile, nothing, nothing, digest, _THEORY_SNAPSHOT_SEAL)
end

theory_digest(theory::TheorySnapshot) = theory.digest
semantic_digest(theory::TheorySnapshot) = theory.digest
foundation(theory::TheorySnapshot) = theory.profile
portability(::TheorySnapshot) = Portable
is_portable(::TheorySnapshot) = true

"""Return all declarations in insertion order without exposing mutable state."""
function declarations(theory::TheorySnapshot)
    result = AbstractDeclaration[]
    cursor = theory
    while cursor.added !== nothing
        push!(result, (cursor.added::TheoryEntry).declaration)
        cursor = cursor.parent::TheorySnapshot
    end
    reverse!(result)
    return Tuple(result)
end

"""Return exact historical entries in insertion order."""
function theory_entries(theory::TheorySnapshot)
    result = TheoryEntry[]
    cursor = theory
    while cursor.added !== nothing
        push!(result, cursor.added::TheoryEntry)
        cursor = cursor.parent::TheorySnapshot
    end
    reverse!(result)
    return Tuple(result)
end

function _declaration_digest(declaration::ObjectDeclaration)
    declaration.foundation_digest == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError(
        "declaration foundation digest is not package-owned"))
    declaration.semantic_id == _object_semantic_id(_SEMANTIC_SET_CORE,
        declaration.semantic_key) ||
        throw(ArgumentError("declaration semantic id does not match its stable key"))
    return _object_declaration_digest(_SEMANTIC_SET_CORE, declaration.semantic_key)
end

semantic_digest(declaration::ObjectDeclaration) = _declaration_digest(declaration)
_declaration_foundation(declaration::ObjectDeclaration) = declaration.foundation_digest
semantic_key(declaration::ObjectDeclaration) = declaration.semantic_key
display_name(declaration::ObjectDeclaration) = declaration.display_name
semantic_id(declaration::ObjectDeclaration) = declaration.semantic_id
verification_class(::ObjectDeclaration) = AdmissionChecked
portability(::ObjectDeclaration) = Portable
is_portable(::ObjectDeclaration) = true
dependencies(::ObjectDeclaration) = ()

"""Return the stable reference for an admitted declaration."""
declaration_ref(declaration::ObjectDeclaration) =
    DeclarationRef(declaration.semantic_id, semantic_digest(declaration))

"""Resolve a declaration reference by both stable id and semantic digest."""
function lookup(theory::TheorySnapshot, reference::DeclarationRef)
    cursor = theory
    while cursor.added !== nothing
        declaration = (cursor.added::TheoryEntry).declaration
        if semantic_id(declaration) == reference.semantic_id &&
                semantic_digest(declaration) == reference.digest
            return declaration
        end
        cursor = cursor.parent::TheorySnapshot
    end
    throw(UnknownDeclarationReferenceError(reference))
end

function lookup(theory::TheorySnapshot, id::AbstractString)
    found = nothing
    cursor = theory
    while cursor.added !== nothing
        declaration = (cursor.added::TheoryEntry).declaration
        if semantic_id(declaration) == id
            found === nothing || throw(ArgumentError(
                "semantic id is ambiguous in this theory snapshot"))
            found = declaration
        end
        cursor = cursor.parent::TheorySnapshot
    end
    return found
end

function _contains_semantic_key(theory::TheorySnapshot, key::String)
    cursor = theory
    while cursor.added !== nothing
        declaration = (cursor.added::TheoryEntry).declaration
        semantic_key(declaration) == key && return true
        cursor = cursor.parent::TheorySnapshot
    end
    return false
end

"""Persistently add a package-owned declaration after checking its exact parent."""
function extend(theory::TheorySnapshot, declaration::ObjectDeclaration)
    _contains_semantic_key(theory, declaration.semantic_key) &&
        throw(DuplicateSemanticKeyError(declaration.semantic_key))
    declaration.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "declaration belongs to a different foundation profile"))
    is_portable(declaration) || throw(ArgumentError(
        "a theory snapshot requires portable declarations"))
    _declaration_digest(declaration) == declaration.digest || throw(ArgumentError(
        "declaration semantic digest is invalid"))
    entry = _object_entry(declaration, theory.digest)
    new_digest = _theory_digest(theory.profile, theory.digest, entry.digest)
    return TheorySnapshot(theory.profile, theory, entry, new_digest,
        _THEORY_SNAPSHOT_SEAL)
end

function _extend_checked_entry(theory::TheorySnapshot, declaration::AbstractDeclaration,
        admission::AdmissionArtifact)
    _contains_semantic_key(theory, semantic_key(declaration)) &&
        throw(DuplicateSemanticKeyError(semantic_key(declaration)))
    admission.parent_theory_digest == theory.digest || throw(ArgumentError(
        "admission was built for a different parent theory snapshot"))
    _declaration_foundation(declaration) == theory.profile.digest ||
        throw(ArgumentError("declaration belongs to a different foundation profile"))
    is_portable(declaration) || throw(ArgumentError("session-local declaration"))
    _declaration_digest(declaration) == semantic_digest(declaration) ||
        throw(ArgumentError("invalid declaration digest"))
    entry = TheoryEntry(declaration, admission, _entry_digest(declaration, admission),
        _THEORY_ENTRY_SEAL)
    new_digest = _theory_digest(theory.profile, theory.digest, entry.digest)
    return TheorySnapshot(theory.profile, theory, entry, new_digest,
        _THEORY_SNAPSHOT_SEAL)
end

function extend(::TheorySnapshot, ::AbstractDeclaration)
    throw(ArgumentError("declaration kind is not admitted by this Phase D implementation"))
end

"""Admit a fresh uninterpreted ObjectKind symbol into a new theory snapshot."""
function declare_object(theory::TheorySnapshot, semantic_key::AbstractString,
        display_name::AbstractString)
    key = String(semantic_key)
    label = String(display_name)
    isempty(key) && throw(ArgumentError("object semantic key cannot be empty"))
    isempty(label) && throw(ArgumentError("object display name cannot be empty"))
    isvalid(key) && isvalid(label) || throw(ArgumentError(
        "object declaration text must be valid UTF-8"))
    _contains_semantic_key(theory, key) && throw(DuplicateSemanticKeyError(key))

    object_id = _object_semantic_id(theory.profile, key)
    declaration_digest = _object_declaration_digest(theory.profile, key)
    declaration = ObjectDeclaration(key, label, object_id,
        theory.profile.digest, declaration_digest, _OBJECT_DECLARATION_SEAL)
    extended = extend(theory, declaration)
    return extended, declaration
end

"""Build the raw formal term carrying an admitted object's theory-owned id."""
formal_symbol(declaration::ObjectDeclaration) =
    DeclaredConstantTerm(declaration.semantic_id, ObjectKind)

function _validate_snapshot(theory::TheorySnapshot)
    chain = TheorySnapshot[]
    cursor = theory
    while true
        cursor.profile === _SEMANTIC_SET_CORE || return false
        push!(chain, cursor)
        cursor.parent === nothing && break
        cursor = cursor.parent::TheorySnapshot
    end
    root = pop!(chain)
    root.added === nothing || return false
    root.digest == _theory_digest(root.profile, nothing, nothing) || return false
    keys = Set{String}()
    while !isempty(chain)
        snapshot = pop!(chain)
        parent = snapshot.parent::TheorySnapshot
        entry = snapshot.added
        entry isa TheoryEntry || return false
        declaration = entry.declaration
        try
            key = semantic_key(declaration)
            key in keys && return false
            push!(keys, key)
            is_portable(declaration) || return false
            entry.admission.parent_theory_digest == parent.digest || return false
            _declaration_foundation(declaration) == snapshot.profile.digest || return false
            _declaration_digest(declaration) == semantic_digest(declaration) || return false
            _validate_entry_parent(parent, entry)
            _admission_matches(declaration, entry.admission) || return false
            entry.digest == _entry_digest(declaration, entry.admission) || return false
            snapshot.digest == _theory_digest(snapshot.profile, parent.digest,
                entry.digest) || return false
        catch
            return false
        end
    end
    return true
end


function _write_kind!(io::IO, kind::FormalKind)
    kind === ObjectKind && return _write_tag!(io, "ObjectKind")
    kind === SetKind && return _write_tag!(io, "SetKind")
    kind === MapKind && return _write_tag!(io, "MapKind")
    kind === RelationKind && return _write_tag!(io, "RelationKind")
    kind === FormulaKind && return _write_tag!(io, "FormulaKind")
    throw(ArgumentError("unknown formal kind in semantic digest"))
end

function _write_formal_node!(io::IO, node::_FormalIRNode, depth::Int, count::Base.RefValue{Int})
    depth <= _FORMAL_DIGEST_MAX_DEPTH || throw(ArgumentError(
        "formal syntax exceeds the semantic digest depth limit"))
    count[] += 1
    count[] <= _FORMAL_DIGEST_MAX_NODES || throw(ArgumentError(
        "formal syntax exceeds the semantic digest node limit"))

    if node isa BoundVariableTerm
        _write_tag!(io, "BoundVariableTerm/v1")
        _write_string!(io, string(node.index))
        _write_kind!(io, node.kind)
    elseif node isa ParameterTerm
        _write_tag!(io, "ParameterTerm/v1")
        _write_string!(io, node.semantic_id)
        _write_kind!(io, node.kind)
    elseif node isa DeclaredConstantTerm
        _write_tag!(io, "DeclaredConstantTerm/v1")
        _write_string!(io, node.semantic_id)
        _write_kind!(io, node.kind)
    elseif node isa FormalMapSymbol
        _write_tag!(io, "FormalMapSymbol/v1")
        _write_string!(io, node.semantic_id)
        _write_formal_node!(io, node.source_set, depth + 1, count)
        _write_formal_node!(io, node.actual_domain, depth + 1, count)
        _write_formal_node!(io, node.target_set, depth + 1, count)
        _write_kind!(io, node.argument_kind)
        _write_kind!(io, node.result_kind)
    elseif node isa FormalRelationSymbol
        _write_tag!(io, "FormalRelationSymbol/v1")
        _write_string!(io, node.semantic_id)
        _write_formal_node!(io, node.left_set, depth + 1, count)
        _write_formal_node!(io, node.right_set, depth + 1, count)
        _write_kind!(io, node.left_kind)
        _write_kind!(io, node.right_kind)
    elseif node isa ProductSetTerm
        _write_tag!(io, "ProductSetTerm/v1")
        _write_formal_node!(io, node.left_set, depth + 1, count)
        _write_formal_node!(io, node.right_set, depth + 1, count)
    elseif _is_phase_g_expression(node)
        _phase_g_write_digest!(io, node, depth, count)
    elseif node isa _PhaseFSetTerm
        _phase_f_write_digest!(io, node, depth, count)
    elseif node isa MapApplicationTerm
        _write_tag!(io, "MapApplicationTerm/v1")
        _write_formal_node!(io, node.map, depth + 1, count)
        _write_formal_node!(io, node.argument, depth + 1, count)
        _write_formal_node!(io, node.qualification, depth + 1, count)
    elseif node isa PairTerm
        _write_tag!(io, "PairTerm/v1")
        _write_formal_node!(io, node.product, depth + 1, count)
        _write_formal_node!(io, node.first, depth + 1, count)
        _write_formal_node!(io, node.second, depth + 1, count)
        _write_formal_node!(io, node.first_qualification, depth + 1, count)
        _write_formal_node!(io, node.second_qualification, depth + 1, count)
    elseif node isa BottomFormula
        _write_tag!(io, "BottomFormula/v1")
    elseif node isa MembershipFormula
        _write_tag!(io, "MembershipFormula/v1")
        _write_formal_node!(io, node.element, depth + 1, count)
        _write_formal_node!(io, node.set, depth + 1, count)
    elseif node isa SubsetFormula
        _write_tag!(io, "SubsetFormula/v1")
        _write_formal_node!(io, node.subset, depth + 1, count)
        _write_formal_node!(io, node.ambient, depth + 1, count)
    elseif node isa ElementEqualityFormula
        _write_tag!(io, "ElementEqualityFormula/v1")
        _write_formal_node!(io, node.context, depth + 1, count)
        _write_formal_node!(io, node.left, depth + 1, count)
        _write_formal_node!(io, node.right, depth + 1, count)
        _write_formal_node!(io, node.left_qualification, depth + 1, count)
        _write_formal_node!(io, node.right_qualification, depth + 1, count)
    elseif node isa RelationFormula
        _write_tag!(io, "RelationFormula/v1")
        _write_formal_node!(io, node.relation, depth + 1, count)
        _write_formal_node!(io, node.left, depth + 1, count)
        _write_formal_node!(io, node.right, depth + 1, count)
        _write_formal_node!(io, node.left_qualification, depth + 1, count)
        _write_formal_node!(io, node.right_qualification, depth + 1, count)
    elseif node isa AndFormula || node isa OrFormula
        _write_tag!(io, node isa AndFormula ? "AndFormula/v1" : "OrFormula/v1")
        _write_formal_node!(io, node.left, depth + 1, count)
        _write_formal_node!(io, node.right, depth + 1, count)
    elseif node isa ImpliesFormula
        _write_tag!(io, "ImpliesFormula/v1")
        _write_formal_node!(io, node.antecedent, depth + 1, count)
        _write_formal_node!(io, node.consequent, depth + 1, count)
    elseif node isa ForAllInFormula || node isa ExistsInFormula
        _write_tag!(io, node isa ForAllInFormula ? "ForAllInFormula/v1" :
            "ExistsInFormula/v1")
        _write_formal_node!(io, node.domain, depth + 1, count)
        _write_kind!(io, node.binder_kind)
        _write_formal_node!(io, node.body, depth + 1, count)
    else
        # Runtime constants, transient surface syntax, and foreign IR all fail closed.
        throw(ArgumentError("semantic digests accept only canonical portable formal IR"))
    end
    return nothing
end

"""Return direct semantic ids referenced anywhere in portable formal syntax."""
function declaration_ids(node::Union{FormalTerm,FormalFormula})
    ids = Set{String}()
    _collect_declaration_ids!(ids, node, 0, Ref(0))
    return Tuple(sort!(collect(ids)))
end

const _DEPENDENCY_MAX_DEPTH = 512
const _DEPENDENCY_MAX_NODES = 1_000_000

function _collect_declaration_ids!(ids::Set{String}, node::_FormalIRNode,
        depth::Int, count::Base.RefValue{Int})
    depth <= _DEPENDENCY_MAX_DEPTH || throw(ArgumentError(
        "formal syntax exceeds the dependency traversal depth limit"))
    count[] += 1
    count[] <= _DEPENDENCY_MAX_NODES || throw(ArgumentError(
        "formal syntax exceeds the dependency traversal node limit"))

    if node isa DeclaredConstantTerm || node isa FormalMapSymbol ||
            node isa FormalRelationSymbol
        isvalid(node.semantic_id) || throw(ArgumentError(
            "declaration semantic ids must be valid UTF-8"))
        push!(ids, node.semantic_id)
    end
    child(value) = _collect_declaration_ids!(ids, value, depth + 1, count)
    if node isa FormalMapSymbol
        child(node.source_set); child(node.actual_domain); child(node.target_set)
    elseif node isa FormalRelationSymbol
        child(node.left_set); child(node.right_set)
    elseif node isa ProductSetTerm
        child(node.left_set); child(node.right_set)
    elseif _is_phase_g_expression(node)
        foreach(child, _phase_g_children(node))
    elseif node isa _PhaseFSetTerm
        for value in _phase_f_children(node)
            child(value)
        end
    elseif node isa MapApplicationTerm
        child(node.map); child(node.argument); child(node.qualification)
    elseif node isa PairTerm
        child(node.product); child(node.first); child(node.second)
        child(node.first_qualification); child(node.second_qualification)
    elseif node isa MembershipFormula
        child(node.element); child(node.set)
    elseif node isa SubsetFormula
        child(node.subset); child(node.ambient)
    elseif node isa ElementEqualityFormula
        child(node.context); child(node.left); child(node.right)
        child(node.left_qualification); child(node.right_qualification)
    elseif node isa RelationFormula
        child(node.relation); child(node.left); child(node.right)
        child(node.left_qualification); child(node.right_qualification)
    elseif node isa AndFormula || node isa OrFormula
        child(node.left); child(node.right)
    elseif node isa ImpliesFormula
        child(node.antecedent); child(node.consequent)
    elseif node isa ForAllInFormula || node isa ExistsInFormula
        child(node.domain); child(node.body)
    elseif node isa BoundVariableTerm || node isa ParameterTerm ||
            node isa DeclaredConstantTerm || node isa BottomFormula
        nothing
    else
        throw(ArgumentError("dependency extraction accepts only known formal IR nodes"))
    end
    return nothing
end
