"""Closed references to facts already admitted in an exact theory ancestry."""
abstract type AbstractProofPremise end

struct TopLevelAxiomPremise <: AbstractProofPremise
    reference::DeclarationRef
end

struct TheoremPremise <: AbstractProofPremise
    reference::DeclarationRef
end

"""An assumption attached to one mathematical admission, not an intrinsic declaration."""
struct AdmissionAssumptionRef
    entry_digest::SemanticDigest
    label::String
    digest::SemanticDigest
end
Base.:(==)(left::AdmissionAssumptionRef, right::AdmissionAssumptionRef) =
    left.entry_digest == right.entry_digest && left.label == right.label &&
    left.digest == right.digest
Base.isequal(left::AdmissionAssumptionRef, right::AdmissionAssumptionRef) =
    isequal(left.entry_digest, right.entry_digest) &&
    isequal(left.label, right.label) && isequal(left.digest, right.digest)
Base.hash(ref::AdmissionAssumptionRef, seed::UInt) =
    hash(ref.digest, hash(ref.label, hash(ref.entry_digest, seed)))

struct AdmissionAssumptionPremise <: AbstractProofPremise
    reference::AdmissionAssumptionRef
end

struct _CheckedProofSeal end
const _CHECKED_PROOF_SEAL = _CheckedProofSeal()

struct CheckedProofArtifact
    target::FormalFormula
    checking_theory::TheorySnapshot
    checking_theory_digest::SemanticDigest
    foundation_digest::SemanticDigest
    premises::Tuple
    certificate::ProofCertificate
    digest::SemanticDigest

    function CheckedProofArtifact(target::FormalFormula, checking_theory::TheorySnapshot,
            theory::SemanticDigest,
            foundation::SemanticDigest, premises::Tuple,
            certificate::ProofCertificate, digest::SemanticDigest,
            seal::_CheckedProofSeal)
        seal === _CHECKED_PROOF_SEAL || throw(ArgumentError("invalid proof seal"))
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        theory == checking_theory.digest && foundation == checking_theory.profile.digest ||
            throw(ArgumentError("proof theory or foundation mismatch"))
        all(_builtin_proof_premise, premises) || throw(ArgumentError("foreign proof premise"))
        formulas = Tuple(_resolve_proof_premise(checking_theory, premise)
            for premise in premises)
        proof_accepted(check_certificate(certificate;
            context=ProofContext(formulas), goal=target)) ||
            throw(ArgumentError("proof certificate rejected by kernel"))
        digest == _checked_proof_digest(target, theory, foundation, premises,
            certificate) || throw(ArgumentError("invalid proof artifact digest"))
        return new(target, checking_theory, theory, foundation, premises,
            certificate, digest)
    end
end

_builtin_proof_premise(premise) = premise isa TopLevelAxiomPremise ||
    premise isa TheoremPremise || premise isa AdmissionAssumptionPremise

function _proof_node_digest(certificate::ProofCertificate)
    io = IOBuffer()
    _write_string!(io, string(certificate.root))
    _write_string!(io, string(length(certificate.nodes)))
    for node in certificate.nodes
        _is_builtin_kernel_node(node) || throw(ArgumentError("foreign proof node"))
        _wproofnode(io, node)
    end
    return _digest_bytes("SetSemantics/ProofCertificate/v1", take!(io))
end

function _checked_proof_digest(target::FormalFormula, theory::SemanticDigest,
        foundation::SemanticDigest, premises::Tuple, certificate::ProofCertificate)
    io = IOBuffer()
    for value in ("CheckedProofArtifact/v1", foundation.hex, theory.hex,
            semantic_digest(target).hex, string(length(premises)))
        _write_string!(io, value)
    end
    for premise in premises
        if premise isa TopLevelAxiomPremise || premise isa TheoremPremise
            _write_string!(io, premise isa TopLevelAxiomPremise ? "axiom" : "theorem")
            _write_string!(io, premise.reference.semantic_id)
            _write_string!(io, premise.reference.digest.hex)
        elseif premise isa AdmissionAssumptionPremise
            _write_string!(io, "admission-assumption")
            _write_string!(io, premise.reference.entry_digest.hex)
            _write_string!(io, premise.reference.label)
            _write_string!(io, premise.reference.digest.hex)
        else
            throw(ArgumentError("foreign proof premise"))
        end
    end
    _write_string!(io, _proof_node_digest(certificate).hex)
    return _digest_bytes("SetSemantics/CheckedProofArtifact/v1", take!(io))
end

function _resolve_proof_premise(theory::TheorySnapshot, premise::TopLevelAxiomPremise)
    declaration = lookup(theory, premise.reference)
    declaration isa Axiom || throw(ArgumentError("premise is not a top-level axiom"))
    return statement(declaration)
end

function _resolve_proof_premise(theory::TheorySnapshot, premise::TheoremPremise)
    declaration = lookup(theory, premise.reference)
    declaration isa Theorem || throw(ArgumentError("premise is not a theorem"))
    return statement(declaration)
end

function _resolve_proof_premise(theory::TheorySnapshot,
        premise::AdmissionAssumptionPremise)
    for entry in theory_entries(theory)
        if entry.digest == premise.reference.entry_digest
            entry.admission.evidence isa Tuple || break
            for evidence in entry.admission.evidence
                if evidence isa AssumedObligation && evidence.label == premise.reference.label &&
                        evidence.digest == premise.reference.digest
                    return evidence.formula
                end
            end
        end
    end
    throw(ArgumentError("unknown admission assumption premise"))
end

"""Check an exact target using only explicitly named admitted premise formulas."""
function checked_proof(theory::TheorySnapshot, target::FormalFormula,
        premises::Tuple, certificate::ProofCertificate)
    _research_closed(target)
    all(_builtin_proof_premise, premises) || throw(ArgumentError("foreign proof premise"))
    formulas = Tuple(_resolve_proof_premise(theory, premise) for premise in premises)
    result = check_certificate(certificate; context=ProofContext(formulas), goal=target)
    proof_accepted(result) || throw(ArgumentError("proof certificate rejected by kernel"))
    digest = _checked_proof_digest(target, theory.digest, theory.profile.digest,
        premises, certificate)
    return CheckedProofArtifact(target, theory, theory.digest, theory.profile.digest,
        premises, certificate, digest, _CHECKED_PROOF_SEAL)
end

proof_artifact_digest(artifact::CheckedProofArtifact) = artifact.digest
semantic_digest(artifact::CheckedProofArtifact) = artifact.digest
verification_class(::CheckedProofArtifact) = KernelChecked
portability(::CheckedProofArtifact) = Portable
is_portable(::CheckedProofArtifact) = true

_kernel_admission_evidence(proof::CheckedProofArtifact, parent::SemanticDigest,
    evidence::SemanticDigest) =
    proof.checking_theory_digest == parent && proof.digest == evidence
