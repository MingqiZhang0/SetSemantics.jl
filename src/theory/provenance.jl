"""Immutable summary of the sources on which an exact theory entry depends."""
struct ProvenanceReport
    declaration::DeclarationRef
    statement::Union{Nothing,FormalFormula}
    foundation_digest::SemanticDigest
    verification::VerificationClass
    checking_theory_digest::SemanticDigest
    admission_digest::SemanticDigest
    proof_artifact::Union{Nothing,SemanticDigest}
    statement_references::Tuple
    proof_premises::Tuple
    definitions::Tuple
    theorems::Tuple
    axioms::Tuple
    admission_assumptions::Tuple
    proven_obligation_proofs::Tuple
end

function _entry_for(theory::TheorySnapshot, ref::DeclarationRef)
    cursor = theory
    while cursor.added !== nothing
        entry = cursor.added::TheoryEntry
        declaration = entry.declaration
        declaration_ref(declaration) == ref && return entry
        cursor = cursor.parent::TheorySnapshot
    end
    throw(UnknownDeclarationReferenceError(ref))
end

function _provenance_visit!(theory::TheorySnapshot, ref::DeclarationRef,
        seen::Set{DeclarationRef}, definitions::Set{DeclarationRef},
        theorems::Set{DeclarationRef}, axioms::Set{DeclarationRef},
        assumptions::Set{AdmissionAssumptionRef},
        obligation_proofs::Set{SemanticDigest})
    ref in seen && return nothing
    push!(seen, ref)
    entry = _entry_for(theory, ref)
    declaration = entry.declaration
    declaration isa Definition && push!(definitions, ref)
    declaration isa Union{Theorem,TheoremSchema} && push!(theorems, ref)
    declaration isa Axiom && push!(axioms, ref)
    for dependency in dependencies(declaration)
        _provenance_visit!(theory, dependency, seen, definitions, theorems,
            axioms, assumptions, obligation_proofs)
    end
    evidence = entry.admission.evidence
    if evidence isa CheckedProofArtifact
        _provenance_proof!(theory, evidence, seen, definitions, theorems,
            axioms, assumptions, obligation_proofs)
    elseif evidence isa CheckedSchemaProof
        _provenance_proof!(theory, evidence, seen, definitions, theorems,
            axioms, assumptions, obligation_proofs)
    elseif evidence isa Tuple
        for item in evidence
            if item isa AssumedObligation
                push!(assumptions, AdmissionAssumptionRef(entry.digest,
                    item.label, item.digest))
            elseif item isa ProvenObligation
                push!(obligation_proofs, proof_artifact_digest(item.proof))
                _provenance_proof!(theory, item.proof, seen, definitions,
                    theorems, axioms, assumptions, obligation_proofs)
            end
        end
    elseif evidence isa _ConstructedCarrierAdmissionEvidence
        if evidence.existence_basis isa _AssumedExistenceBasis
            push!(assumptions, AdmissionAssumptionRef(entry.digest,
                "carrier_origin.existence", evidence.existence_basis.digest))
        elseif evidence.existence_basis isa _FoundationDerivedExistenceBasis
            basis = evidence.existence_basis
            for pref in basis.premise_refs
                _provenance_visit!(theory, pref, seen, definitions, theorems,
                    axioms, assumptions, obligation_proofs)
            end
            for passump in basis.premise_assumptions
                push!(assumptions, passump)
            end
            push!(assumptions, AdmissionAssumptionRef(entry.digest,
                "foundation.axiom.$(join((string(r) for r in basis.axiom_rules), "+"))",
                basis.digest))
        else
            throw(ArgumentError("unsupported or unverified carrier existence basis type"))
        end
        for item in evidence.obligations
            if item isa AssumedObligation
                push!(assumptions, AdmissionAssumptionRef(entry.digest,
                    item.label, item.digest))
            elseif item isa ProvenObligation
                push!(obligation_proofs, proof_artifact_digest(item.proof))
                _provenance_proof!(theory, item.proof, seen, definitions,
                    theorems, axioms, assumptions, obligation_proofs)
            end
        end
    end
    return nothing
end

function _provenance_proof!(theory::TheorySnapshot,
        proof::Union{CheckedProofArtifact,CheckedSchemaProof},
        seen, definitions, theorems, axioms, assumptions, obligation_proofs)
    for premise in proof.premises
        if premise isa TopLevelAxiomPremise || premise isa TheoremPremise
            _provenance_visit!(theory, premise.reference, seen, definitions,
                theorems, axioms, assumptions, obligation_proofs)
        elseif premise isa AdmissionAssumptionPremise
            push!(assumptions, premise.reference)
            for entry in theory_entries(theory)
                entry.digest == premise.reference.entry_digest || continue
                _provenance_visit!(theory, declaration_ref(entry.declaration),
                    seen, definitions, theorems, axioms, assumptions,
                    obligation_proofs)
                break
            end
        end
    end
    return nothing
end

_ordered_refs(values) = Tuple(sort!(collect(values);
    by=ref -> (ref.semantic_id, ref.digest.hex)))
_ordered_assumptions(values) = Tuple(sort!(collect(values);
    by=ref -> (ref.entry_digest.hex, ref.label, ref.digest.hex)))
_ordered_digests(values) = Tuple(sort!(collect(values); by=digest -> digest.hex))

"""Trace exact statement, proof, and mathematical-admission dependencies."""
function explain(theory::TheorySnapshot, declaration::AbstractDeclaration)
    ref = declaration_ref(declaration)
    entry = _entry_for(theory, ref)
    seen = Set{DeclarationRef}()
    definitions = Set{DeclarationRef}()
    theorems = Set{DeclarationRef}()
    axioms = Set{DeclarationRef}()
    assumptions = Set{AdmissionAssumptionRef}()
    obligation_proofs = Set{SemanticDigest}()
    _provenance_visit!(theory, ref, seen, definitions, theorems, axioms,
        assumptions, obligation_proofs)
    delete!(definitions, ref)
    delete!(theorems, ref)
    delete!(axioms, ref)
    evidence = entry.admission.evidence
    premises = evidence isa Union{CheckedProofArtifact,CheckedSchemaProof} ?
        evidence.premises : ()
    proposition = declaration isa Union{Axiom,Conjecture,Theorem,TheoremSchema} ?
        statement(declaration) : nothing
    proof_digest = evidence isa Union{CheckedProofArtifact,CheckedSchemaProof} ?
        proof_artifact_digest(evidence) : nothing
    return ProvenanceReport(ref, proposition, theory.profile.digest,
        entry.admission.verification, entry.admission.parent_theory_digest,
        entry.admission.digest, proof_digest,
        dependencies(declaration), premises, _ordered_refs(definitions),
        _ordered_refs(theorems), _ordered_refs(axioms),
        _ordered_assumptions(assumptions), _ordered_digests(obligation_proofs))
end

statement_dependencies(declaration::AbstractDeclaration) = dependencies(declaration)
definition_dependencies(theory::TheorySnapshot, declaration::AbstractDeclaration) =
    explain(theory, declaration).definitions
theorem_dependencies(theory::TheorySnapshot, declaration::AbstractDeclaration) =
    explain(theory, declaration).theorems
axiom_dependencies(theory::TheorySnapshot, declaration::AbstractDeclaration) =
    explain(theory, declaration).axioms
admission_assumption_dependencies(theory::TheorySnapshot,
    declaration::AbstractDeclaration) = explain(theory, declaration).admission_assumptions
assumption_dependencies(theory::TheorySnapshot, declaration::AbstractDeclaration) =
    (axiom_dependencies(theory, declaration)...,
        admission_assumption_dependencies(theory, declaration)...)
proof_dependencies(theory::TheorySnapshot, declaration::AbstractDeclaration) =
    explain(theory, declaration).proof_premises

@enum ConsistencyStatus::UInt8 NoKnownContradiction KnownInconsistent

"""Report only directly admitted bottom axioms or checked bottom theorems."""
function consistency_status(theory::TheorySnapshot)
    for entry in theory_entries(theory)
        declaration = entry.declaration
        if declaration isa Union{Axiom,Theorem} &&
                statement(declaration) isa BottomFormula
            return KnownInconsistent
        end
    end
    return NoKnownContradiction
end
