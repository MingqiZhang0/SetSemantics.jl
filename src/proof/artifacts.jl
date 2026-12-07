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
    provisional_candidate::Union{Nothing,AbstractDeclaration}

    function CheckedProofArtifact(target::FormalFormula, checking_theory::TheorySnapshot,
            theory::SemanticDigest,
            foundation::SemanticDigest, premises::Tuple,
            certificate::ProofCertificate, digest::SemanticDigest,
            provisional_candidate, seal::_CheckedProofSeal)
        seal === _CHECKED_PROOF_SEAL || throw(ArgumentError("invalid proof seal"))
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        theory == checking_theory.digest && foundation == checking_theory.profile.digest ||
            throw(ArgumentError("proof theory or foundation mismatch"))
        all(_builtin_proof_premise, premises) || throw(ArgumentError("foreign proof premise"))
        formulas = Tuple(_resolve_proof_premise(checking_theory, premise)
            for premise in premises)
        candidate = _proof_candidate(checking_theory, target, provisional_candidate)
        _validate_proof_payload!(checking_theory, target, certificate;
            provisional=candidate)
        proof_accepted(check_certificate(certificate;
            context=ProofContext(formulas), goal=target)) ||
            throw(ArgumentError("proof certificate rejected by kernel"))
        digest == _checked_proof_digest(target, theory, foundation, premises,
            certificate) || throw(ArgumentError("invalid proof artifact digest"))
        return new(target, checking_theory, theory, foundation, premises,
            certificate, digest, provisional_candidate)
    end
end

_is_provisional_obligation_candidate(::Any) = false

function _proof_candidate(theory::TheorySnapshot, target::FormalFormula, candidate)
    candidate === nothing && return nothing
    _is_provisional_obligation_candidate(candidate) ||
        throw(ArgumentError("invalid provisional proof candidate"))
    _validate_declaration_parent(theory, candidate)
    any(pair -> semantic_digest(last(pair)) == semantic_digest(target),
        required_obligations(theory, candidate)) ||
        throw(ArgumentError("proof target is not a candidate obligation"))
    return candidate
end

function _validate_proof_formal!(theory::TheorySnapshot, node::_FormalIRNode,
        parameters::Tuple, provisional, cache::Dict{String,Any})
    is_portable(node) || throw(ArgumentError("session-local proof formal syntax"))
    semantic_digest(node) # Closed, package-owned IR; rejects foreign extensions.
    _check_signature_symbols!(theory, node, parameters, provisional, cache)
    return nothing
end

"""Validate every reachable rule payload, including rule-local eigenparameter scope."""
function _validate_proof_payload!(theory::TheorySnapshot, target::FormalFormula,
        certificate::ProofCertificate; parameters::Tuple=(), provisional=nothing)
    cache = Dict{String,Any}()
    _validate_proof_formal!(theory, target, parameters, provisional, cache)
    visited = falses(length(certificate.nodes))
    seen = Set{Any}()
    pending = Any[(certificate.root, ())]
    while !isempty(pending)
        index, locals = pop!(pending)
        state = (index, Tuple((parameter.semantic_id, parameter.kind)
            for parameter in locals))
        state in seen && continue
        push!(seen, state)
        visited[index] = true
        node = certificate.nodes[index]
        _is_builtin_kernel_node(node) || throw(ArgumentError("foreign proof node"))
        for field in 1:fieldcount(typeof(node))
            value = getfield(node, field)
            if value isa _FormalIRNode && !((node isa ForAllIntroNode ||
                    node isa ExistsElimNode) &&
                    fieldname(typeof(node), field) === :eigenvariable)
                _validate_proof_formal!(theory, value, (parameters..., locals...),
                    provisional, cache)
            end
        end
        if node isa ForAllIntroNode
            eigen = node.eigenvariable
            _validate_proof_formal!(theory, eigen, (parameters..., locals..., eigen),
                provisional, cache)
            push!(pending, (node.child, (locals..., eigen)))
        elseif node isa ExistsElimNode
            eigen = node.eigenvariable
            _validate_proof_formal!(theory, eigen, (parameters..., locals..., eigen),
                provisional, cache)
            push!(pending, (node.existential, locals))
            push!(pending, (node.branch, (locals..., eigen)))
        else
            for reference in _kernel_node_references(node)
                push!(pending, (reference, locals))
            end
        end
    end
    all(visited) || throw(ArgumentError("proof certificate contains unused nodes"))
    return nothing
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

_admission_obligations(ev::Tuple) = ev
_admission_obligations(::Any) = nothing

function _resolve_proof_premise(theory::TheorySnapshot,
        premise::AdmissionAssumptionPremise)
    for entry in theory_entries(theory)
        if entry.digest == premise.reference.entry_digest
            obligations = _admission_obligations(entry.admission.evidence)
            obligations === nothing && break
            for evidence in obligations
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
        premises::Tuple, certificate::ProofCertificate; candidate=nothing)
    _proof_candidate(theory, target, candidate)
    _validate_proof_payload!(theory, target, certificate; provisional=candidate)
    all(_builtin_proof_premise, premises) || throw(ArgumentError("foreign proof premise"))
    formulas = Tuple(_resolve_proof_premise(theory, premise) for premise in premises)
    result = check_certificate(certificate; context=ProofContext(formulas), goal=target)
    proof_accepted(result) || throw(ArgumentError("proof certificate rejected by kernel"))
    digest = _checked_proof_digest(target, theory.digest, theory.profile.digest,
        premises, certificate)
    return CheckedProofArtifact(target, theory, theory.digest, theory.profile.digest,
        premises, certificate, digest,
        candidate, _CHECKED_PROOF_SEAL)
end

proof_artifact_digest(artifact::CheckedProofArtifact) = artifact.digest
semantic_digest(artifact::CheckedProofArtifact) = artifact.digest
verification_class(::CheckedProofArtifact) = KernelChecked
portability(::CheckedProofArtifact) = Portable
is_portable(::CheckedProofArtifact) = true

_kernel_admission_evidence(proof::CheckedProofArtifact, parent::SemanticDigest,
    evidence::SemanticDigest) =
    proof.checking_theory_digest == parent && proof.digest == evidence
