struct _TheoremSeal end
const _THEOREM_SEAL = _TheoremSeal()

"""An intrinsic proposition whose exact admission carries a kernel proof."""
struct Theorem <: AbstractDeclaration
    semantic_key::String
    display_name::String
    statement::FormalFormula
    refs::Tuple
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function Theorem(key::String, name::String, proposition::FormalFormula,
            refs::Tuple, id::String, foundation::SemanticDigest,
            digest::SemanticDigest, seal::_TheoremSeal)
        seal === _THEOREM_SEAL || throw(ArgumentError("invalid theorem seal"))
        _research_text(key, name)
        _research_closed(proposition)
        _research_refs_match(proposition, refs)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _research_identity("Theorem/v1", key, proposition, refs)
        (id, digest) == expected || throw(ArgumentError("invalid theorem identity"))
        return new(key, name, proposition, refs, id, foundation, digest)
    end
end

statement(declaration::Theorem) = declaration.statement
semantic_key(declaration::Theorem) = declaration.semantic_key
display_name(declaration::Theorem) = declaration.display_name
semantic_id(declaration::Theorem) = declaration.semantic_id
dependencies(declaration::Theorem) = declaration.refs
_declaration_foundation(declaration::Theorem) = declaration.foundation_digest
function _declaration_digest(declaration::Theorem)
    _research_closed(declaration.statement)
    _research_refs_match(declaration.statement, declaration.refs)
    id, digest = _research_identity("Theorem/v1", declaration.semantic_key,
        declaration.statement, declaration.refs)
    id == declaration.semantic_id && digest == declaration.digest ||
        throw(ArgumentError("invalid theorem identity"))
    return digest
end
semantic_digest(declaration::Theorem) = _declaration_digest(declaration)
declaration_ref(declaration::Theorem) =
    DeclarationRef(declaration.semantic_id, semantic_digest(declaration))
portability(::Theorem) = Portable
is_portable(::Theorem) = true
verification_class(::Theorem) = KernelChecked

function _theorem_admission(declaration::Theorem, parent::SemanticDigest,
        proof::CheckedProofArtifact)
    proof.provisional_candidate === nothing ||
        throw(ArgumentError("theorem proof has a provisional candidate"))
    proof.checking_theory_digest == parent ||
        throw(ArgumentError("theorem proof checking theory mismatch"))
    semantic_digest(proof.target) == semantic_digest(statement(declaration)) ||
        throw(ArgumentError("theorem proof target mismatch"))
    reference = declaration_ref(declaration)
    evidence = proof_artifact_digest(proof)
    return AdmissionArtifact(reference, parent, KernelChecked, evidence,
        _admission_digest(reference, parent, KernelChecked, evidence),
        _ADMISSION_ARTIFACT_SEAL, proof)
end

function _admission_matches(declaration::Theorem, admission::AdmissionArtifact)
    proof = admission.evidence
    proof isa CheckedProofArtifact || return false
    try
        return semantic_digest(admission) == semantic_digest(_theorem_admission(
            declaration, admission.parent_theory_digest, proof))
    catch
        return false
    end
end

function _validate_declaration_parent(theory::TheorySnapshot,
        declaration::Theorem)
    for ref in declaration.refs
        lookup(theory, ref)
    end
    _check_research_symbols!(theory, declaration.statement)
    return nothing
end

function _validate_admission_parent(theory::TheorySnapshot,
        declaration::Theorem, admission::AdmissionArtifact)
    proof = admission.evidence
    proof isa CheckedProofArtifact || throw(ArgumentError("theorem lacks checked proof"))
    checked = checked_proof(theory, statement(declaration), proof.premises,
        proof.certificate)
    checked.digest == proof.digest || throw(ArgumentError("theorem proof digest mismatch"))
    return nothing
end

"""Admit a theorem whose proof was checked in this exact parent theory."""
function declare_theorem(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, proposition::FormalFormula,
        proof::CheckedProofArtifact)
    k, n = String(key), String(name)
    _research_text(k, n)
    _contains_semantic_key(theory, k) && throw(DuplicateSemanticKeyError(k))
    refs = _research_refs(theory, proposition)
    id, digest = _research_identity("Theorem/v1", k, proposition, refs)
    declaration = Theorem(k, n, proposition, refs, id, theory.profile.digest,
        digest, _THEOREM_SEAL)
    _validate_admission_parent(theory, declaration,
        _theorem_admission(declaration, theory.digest, proof))
    return _extend_checked_entry(theory, declaration,
        _theorem_admission(declaration, theory.digest, proof)), declaration
end

function prove_theorem(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, proposition::FormalFormula, premises::Tuple,
        certificate::ProofCertificate)
    proof = checked_proof(theory, proposition, premises, certificate)
    return declare_theorem(theory, key, name, proposition, proof)
end
