struct _MathematicalDeclarationSeal end
const _MATHEMATICAL_DECLARATION_SEAL = _MathematicalDeclarationSeal()

"""Public abstract supertype for all mathematically qualified carrier declarations
(both primitive `SetDeclaration` and foundation-constructed carriers)."""
abstract type AbstractCarrierDeclaration <: AbstractDeclaration end

"""A primitive set context with an explicit element kind."""
struct SetDeclaration <: AbstractCarrierDeclaration
    semantic_key::String
    display_name::String
    element_kind::FormalKind
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function SetDeclaration(key::String, name::String, kind::FormalKind,
            id::String, foundation::SemanticDigest, digest::SemanticDigest,
            seal::_MathematicalDeclarationSeal)
        seal === _MATHEMATICAL_DECLARATION_SEAL || throw(ArgumentError("invalid set seal"))
        _research_text(key, name)
        _require_term_kind(kind)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _mathematical_identity("SetDeclaration/v1", key,
            string(kind), ())
        (id, digest) == expected || throw(ArgumentError("invalid set identity"))
        return new(key, name, kind, id, foundation, digest)
    end
end

"""A map between already admitted primitive set contexts."""
struct MapDeclaration <: AbstractDeclaration
    semantic_key::String
    display_name::String
    source_ref::DeclarationRef
    domain_ref::DeclarationRef
    target_ref::DeclarationRef
    argument_kind::FormalKind
    result_kind::FormalKind
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function MapDeclaration(key::String, name::String, source::DeclarationRef,
            domain::DeclarationRef, target::DeclarationRef, argument::FormalKind,
            result::FormalKind, id::String, foundation::SemanticDigest,
            digest::SemanticDigest, seal::_MathematicalDeclarationSeal)
        seal === _MATHEMATICAL_DECLARATION_SEAL || throw(ArgumentError("invalid map seal"))
        _research_text(key, name)
        _require_term_kind(argument); _require_term_kind(result)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _mathematical_identity("MapDeclaration/v1", key,
            join((source.semantic_id, domain.semantic_id, target.semantic_id,
                string(argument), string(result)), "\0"), (source, domain, target))
        (id, digest) == expected || throw(ArgumentError("invalid map identity"))
        return new(key, name, source, domain, target, argument, result,
            id, foundation, digest)
    end
end

"""A relation between already admitted primitive set contexts."""
struct RelationDeclaration <: AbstractDeclaration
    semantic_key::String
    display_name::String
    left_ref::DeclarationRef
    right_ref::DeclarationRef
    left_kind::FormalKind
    right_kind::FormalKind
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function RelationDeclaration(key::String, name::String, left::DeclarationRef,
            right::DeclarationRef, left_kind::FormalKind, right_kind::FormalKind,
            id::String, foundation::SemanticDigest, digest::SemanticDigest,
            seal::_MathematicalDeclarationSeal)
        seal === _MATHEMATICAL_DECLARATION_SEAL || throw(ArgumentError("invalid relation seal"))
        _research_text(key, name)
        _require_term_kind(left_kind); _require_term_kind(right_kind)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _mathematical_identity("RelationDeclaration/v1", key,
            join((left.semantic_id, right.semantic_id, string(left_kind),
                string(right_kind)), "\0"), (left, right))
        (id, digest) == expected || throw(ArgumentError("invalid relation identity"))
        return new(key, name, left, right, left_kind, right_kind,
            id, foundation, digest)
    end
end

function _mathematical_identity(category::String, key::String, content::String,
        refs::Tuple)
    values = DeclarationRef[ref for ref in refs]
    return (_declaration_identity(_SEMANTIC_SET_CORE, category, key, content, values),
        _declaration_semantic_digest(_SEMANTIC_SET_CORE, category, key, content, values))
end

_math_identity(declaration::SetDeclaration) =
    _mathematical_identity("SetDeclaration/v1", declaration.semantic_key,
        string(declaration.element_kind), ())
_math_identity(declaration::MapDeclaration) =
    _mathematical_identity("MapDeclaration/v1", declaration.semantic_key,
        join((declaration.source_ref.semantic_id, declaration.domain_ref.semantic_id,
            declaration.target_ref.semantic_id, string(declaration.argument_kind),
            string(declaration.result_kind)), "\0"), dependencies(declaration))
_math_identity(declaration::RelationDeclaration) =
    _mathematical_identity("RelationDeclaration/v1", declaration.semantic_key,
        join((declaration.left_ref.semantic_id, declaration.right_ref.semantic_id,
            string(declaration.left_kind), string(declaration.right_kind)), "\0"),
        dependencies(declaration))

const _MathematicalDeclaration = Union{SetDeclaration,MapDeclaration,RelationDeclaration}
semantic_key(declaration::_MathematicalDeclaration) = declaration.semantic_key
display_name(declaration::_MathematicalDeclaration) = declaration.display_name
semantic_id(declaration::_MathematicalDeclaration) = declaration.semantic_id
_declaration_foundation(declaration::_MathematicalDeclaration) = declaration.foundation_digest
dependencies(::SetDeclaration) = ()
dependencies(declaration::MapDeclaration) =
    (declaration.source_ref, declaration.domain_ref, declaration.target_ref)
dependencies(declaration::RelationDeclaration) =
    (declaration.left_ref, declaration.right_ref)
function _declaration_digest(declaration::_MathematicalDeclaration)
    id, digest = _math_identity(declaration)
    id == declaration.semantic_id || throw(ArgumentError("invalid mathematical semantic id"))
    digest == declaration.digest || throw(ArgumentError("invalid mathematical digest"))
    return digest
end
semantic_digest(declaration::_MathematicalDeclaration) = _declaration_digest(declaration)
declaration_ref(declaration::_MathematicalDeclaration) =
    DeclarationRef(semantic_id(declaration), semantic_digest(declaration))
portability(::_MathematicalDeclaration) = Portable
is_portable(::_MathematicalDeclaration) = true
verification_class(::_MathematicalDeclaration) = AdmissionChecked
element_kind(declaration::SetDeclaration) = declaration.element_kind
formal_symbol(declaration::SetDeclaration) =
    DeclaredConstantTerm(declaration.semantic_id, SetKind)

_is_set_declaration(::SetDeclaration) = true
_is_provisional_obligation_candidate(::_MathematicalDeclaration) = true

function _require_admitted_set(theory::TheorySnapshot, ref::DeclarationRef)
    declaration = lookup(theory, ref)
    _is_set_declaration(declaration) || throw(ArgumentError("endpoint is not an admitted set"))
    return declaration
end

function formal_symbol(theory::TheorySnapshot, declaration::MapDeclaration)
    source = _require_admitted_set(theory, declaration.source_ref)
    domain = _require_admitted_set(theory, declaration.domain_ref)
    target = _require_admitted_set(theory, declaration.target_ref)
    return FormalMapSymbol(declaration.semantic_id, formal_symbol(source),
        formal_symbol(domain), formal_symbol(target), declaration.argument_kind,
        declaration.result_kind)
end

formal_symbol(declaration::MapDeclaration) = FormalMapSymbol(declaration.semantic_id,
    DeclaredConstantTerm(declaration.source_ref.semantic_id, SetKind),
    DeclaredConstantTerm(declaration.domain_ref.semantic_id, SetKind),
    DeclaredConstantTerm(declaration.target_ref.semantic_id, SetKind),
    declaration.argument_kind, declaration.result_kind)

function formal_symbol(theory::TheorySnapshot, declaration::RelationDeclaration)
    left = _require_admitted_set(theory, declaration.left_ref)
    right = _require_admitted_set(theory, declaration.right_ref)
    return FormalRelationSymbol(declaration.semantic_id, formal_symbol(left),
        formal_symbol(right), declaration.left_kind, declaration.right_kind)
end

formal_symbol(declaration::RelationDeclaration) = FormalRelationSymbol(
    declaration.semantic_id,
    DeclaredConstantTerm(declaration.left_ref.semantic_id, SetKind),
    DeclaredConstantTerm(declaration.right_ref.semantic_id, SetKind),
    declaration.left_kind, declaration.right_kind)

function set_candidate(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, kind::FormalKind=ObjectKind)
    k, n = String(key), String(name)
    _research_text(k, n)
    _require_term_kind(kind)
    _contains_semantic_key(theory, k) && throw(DuplicateSemanticKeyError(k))
    id, digest = _mathematical_identity("SetDeclaration/v1", k, string(kind), ())
    return SetDeclaration(k, n, kind, id, theory.profile.digest,
        digest, _MATHEMATICAL_DECLARATION_SEAL)
end

function map_candidate(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, source::AbstractDeclaration, domain::AbstractDeclaration,
        target::AbstractDeclaration)
    for endpoint in (source, domain, target)
        _require_admitted_set(theory, declaration_ref(endpoint))
    end
    element_kind(source) === element_kind(domain) ||
        throw(ArgumentError("map source/domain element-kind mismatch"))
    k, n = String(key), String(name)
    _research_text(k, n)
    _contains_semantic_key(theory, k) && throw(DuplicateSemanticKeyError(k))
    refs = (declaration_ref(source), declaration_ref(domain), declaration_ref(target))
    content = join((semantic_id(source), semantic_id(domain), semantic_id(target),
        string(element_kind(domain)), string(element_kind(target))), "\0")
    id, digest = _mathematical_identity("MapDeclaration/v1", k, content, refs)
    return MapDeclaration(k, n, refs..., element_kind(domain), element_kind(target),
        id, theory.profile.digest, digest, _MATHEMATICAL_DECLARATION_SEAL)
end

function relation_candidate(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, left::AbstractDeclaration, right::AbstractDeclaration)
    _require_admitted_set(theory, declaration_ref(left))
    _require_admitted_set(theory, declaration_ref(right))
    k, n = String(key), String(name)
    _research_text(k, n)
    _contains_semantic_key(theory, k) && throw(DuplicateSemanticKeyError(k))
    refs = (declaration_ref(left), declaration_ref(right))
    content = join((semantic_id(left), semantic_id(right),
        string(element_kind(left)), string(element_kind(right))), "\0")
    id, digest = _mathematical_identity("RelationDeclaration/v1", k, content, refs)
    return RelationDeclaration(k, n, refs..., element_kind(left), element_kind(right),
        id, theory.profile.digest, digest, _MATHEMATICAL_DECLARATION_SEAL)
end

function _validate_declaration_parent(theory::TheorySnapshot, declaration::SetDeclaration)
    return nothing
end

function _validate_declaration_parent(theory::TheorySnapshot, declaration::MapDeclaration)
    source = _require_admitted_set(theory, declaration.source_ref)
    domain = _require_admitted_set(theory, declaration.domain_ref)
    target = _require_admitted_set(theory, declaration.target_ref)
    source.element_kind === domain.element_kind === declaration.argument_kind ||
        throw(ArgumentError("map argument kind mismatch"))
    target.element_kind === declaration.result_kind ||
        throw(ArgumentError("map result kind mismatch"))
    return nothing
end

function _validate_declaration_parent(theory::TheorySnapshot, declaration::RelationDeclaration)
    left = _require_admitted_set(theory, declaration.left_ref)
    right = _require_admitted_set(theory, declaration.right_ref)
    left.element_kind === declaration.left_kind ||
        throw(ArgumentError("relation left kind mismatch"))
    right.element_kind === declaration.right_kind ||
        throw(ArgumentError("relation right kind mismatch"))
    return nothing
end

function required_obligations(declaration::SetDeclaration)
    laws = setoid_law_formulas(formal_symbol(declaration);
        element_kind=declaration.element_kind)
    return (("setoid.reflexivity", laws.reflexive),
        ("setoid.symmetry", laws.symmetric),
        ("setoid.transitivity", laws.transitive))
end

function required_obligations(theory::TheorySnapshot, declaration::MapDeclaration)
    symbol = formal_symbol(theory, declaration)
    return (("map.domain_inclusion", subset_formula(symbol.actual_domain,
        symbol.source_set)),
        ("map.respectfulness", map_respectfulness_formula(symbol)))
end

function required_obligations(theory::TheorySnapshot,
        declaration::RelationDeclaration)
    symbol = formal_symbol(theory, declaration)
    return (("relation.respectfulness", relation_respectfulness_formula(symbol)),)
end

required_obligations(::TheorySnapshot, declaration::SetDeclaration) =
    required_obligations(declaration)

abstract type AbstractObligationEvidence end
struct _ObligationSeal end
const _OBLIGATION_SEAL = _ObligationSeal()

struct AssumedObligation <: AbstractObligationEvidence
    candidate::DeclarationRef
    label::String
    formula::FormalFormula
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function AssumedObligation(candidate::DeclarationRef, label::String,
            formula::FormalFormula, foundation::SemanticDigest,
            digest::SemanticDigest, seal::_ObligationSeal)
        seal === _OBLIGATION_SEAL || throw(ArgumentError("invalid obligation seal"))
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        digest == _assumed_obligation_digest(candidate, label, formula,
            foundation) || throw(ArgumentError("invalid assumption identity"))
        return new(candidate, label, formula, foundation, digest)
    end
end

struct ProvenObligation <: AbstractObligationEvidence
    candidate::DeclarationRef
    label::String
    formula::FormalFormula
    proof::CheckedProofArtifact
    digest::SemanticDigest

    function ProvenObligation(candidate::DeclarationRef, label::String,
            formula::FormalFormula, proof::CheckedProofArtifact,
            digest::SemanticDigest, seal::_ObligationSeal)
        seal === _OBLIGATION_SEAL || throw(ArgumentError("invalid obligation seal"))
        semantic_digest(formula) == semantic_digest(proof.target) ||
            throw(ArgumentError("obligation proof target mismatch"))
        proof.provisional_candidate !== nothing &&
            declaration_ref(proof.provisional_candidate) == candidate ||
            throw(ArgumentError("obligation proof provisional candidate mismatch"))
        digest == _proven_obligation_digest(candidate, label, formula,
            proof) || throw(ArgumentError("invalid proven obligation identity"))
        return new(candidate, label, formula, proof, digest)
    end
end

_assumed_obligation_digest(candidate::DeclarationRef, label::String,
    formula::FormalFormula, foundation::SemanticDigest) =
    _hash_fields("SetSemantics/AssumedObligation/v1", candidate.semantic_id,
        candidate.digest.hex, label, semantic_digest(formula).hex, foundation.hex)
_proven_obligation_digest(candidate::DeclarationRef, label::String,
    formula::FormalFormula, proof::CheckedProofArtifact) =
    _hash_fields("SetSemantics/ProvenObligation/v1", candidate.semantic_id,
        candidate.digest.hex, label, semantic_digest(formula).hex,
        proof_artifact_digest(proof).hex)

semantic_digest(evidence::AbstractObligationEvidence) = evidence.digest
verification_class(::AssumedObligation) = Assumed
verification_class(::ProvenObligation) = KernelChecked
portability(::Union{AssumedObligation,ProvenObligation}) = Portable
is_portable(::Union{AssumedObligation,ProvenObligation}) = true

function _obligation_formula(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, label::String)
    for (known_label, formula) in required_obligations(theory, candidate)
        known_label == label && return formula
    end
    throw(ArgumentError("unknown obligation label: $label"))
end

function assume_obligation(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, label::AbstractString)
    name = String(label)
    formula = _obligation_formula(theory, candidate, name)
    ref = declaration_ref(candidate)
    digest = _assumed_obligation_digest(ref, name, formula, theory.profile.digest)
    return AssumedObligation(ref, name, formula, theory.profile.digest,
        digest, _OBLIGATION_SEAL)
end

function prove_obligation(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, label::AbstractString,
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
    digest = _proven_obligation_digest(declaration_ref(candidate), name,
        formula, proof)
    return ProvenObligation(declaration_ref(candidate), name, formula, proof,
        digest, _OBLIGATION_SEAL)
end

function _validate_obligations(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, evidence::Tuple)
    required = required_obligations(theory, candidate)
    length(evidence) == length(required) || throw(ArgumentError("missing declaration obligation"))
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

function _mathematical_admission(candidate::_MathematicalDeclaration,
        parent::SemanticDigest, evidence::Tuple)
    class = any(item -> item isa AssumedObligation, evidence) ? Assumed : AdmissionChecked
    io = IOBuffer()
    for item in evidence
        _write_string!(io, item.label)
        _write_string!(io, item.digest.hex)
    end
    evidence_digest = _digest_bytes("SetSemantics/MathematicalAdmissionEvidence/v1",
        take!(io))
    ref = declaration_ref(candidate)
    return AdmissionArtifact(ref, parent, class, evidence_digest,
        _admission_digest(ref, parent, class, evidence_digest),
        _ADMISSION_ARTIFACT_SEAL, evidence)
end

function _admission_matches(candidate::_MathematicalDeclaration,
        admission::AdmissionArtifact)
    evidence = admission.evidence
    evidence isa Tuple || return false
    try
        return semantic_digest(admission) == semantic_digest(
            _mathematical_admission(candidate, admission.parent_theory_digest,
                evidence))
    catch
        return false
    end
end

function _validate_admission_parent(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, admission::AdmissionArtifact)
    admission.evidence isa Tuple || throw(ArgumentError("missing obligation evidence"))
    _validate_obligations(theory, candidate, admission.evidence)
    return nothing
end

function admit_mathematical(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration, evidence::Tuple)
    _validate_declaration_parent(theory, candidate)
    _validate_obligations(theory, candidate, evidence)
    admission = _mathematical_admission(candidate, theory.digest, evidence)
    return _extend_checked_entry(theory, candidate, admission), candidate
end

declare_set(theory::TheorySnapshot, key::AbstractString, name::AbstractString,
    kind::FormalKind, evidence::Tuple) = admit_mathematical(theory,
        set_candidate(theory, key, name, kind), evidence)

declare_map(theory::TheorySnapshot, key::AbstractString, name::AbstractString,
    source::AbstractDeclaration, domain::AbstractDeclaration, target::AbstractDeclaration,
    evidence::Tuple) = admit_mathematical(theory,
        map_candidate(theory, key, name, source, domain, target), evidence)

declare_relation(theory::TheorySnapshot, key::AbstractString, name::AbstractString,
    left::AbstractDeclaration, right::AbstractDeclaration, evidence::Tuple) =
    admit_mathematical(theory,
        relation_candidate(theory, key, name, left, right), evidence)

function admission_assumption_refs(theory::TheorySnapshot,
        candidate::_MathematicalDeclaration)
    cursor = theory
    while cursor.added !== nothing
        entry = cursor.added::TheoryEntry
        if declaration_ref(entry.declaration) == declaration_ref(candidate)
            return Tuple(AdmissionAssumptionRef(entry.digest, item.label,
                item.digest) for item in entry.admission.evidence if
                item isa AssumedObligation)
        end
        cursor = cursor.parent::TheorySnapshot
    end
    throw(UnknownDeclarationReferenceError(declaration_ref(candidate)))
end
