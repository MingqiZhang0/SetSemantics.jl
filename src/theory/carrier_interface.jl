# JMC-ST1 (ST0-Q3): Public, Construction-Agnostic Mathematical Carrier Interface.
#
# Provides a stable public contract for querying and verifying any admitted
# mathematical carrier (primitive `SetDeclaration`, ST0 bounded separation carrier,
# ST1 Cartesian product carrier, or future foundation-constructed carriers)
# without exposing internal `_ConstructedCarrierDeclaration` types to downstream
# libraries (Algebra, Topology, Analysis, Geometry).

"""Return `true` iff `x` is a qualified `AbstractCarrierDeclaration`."""
is_carrier_declaration(x) = x isa AbstractCarrierDeclaration

"""Return the formal `SetKind` symbol representing `decl`."""
carrier_symbol(decl::AbstractCarrierDeclaration) = formal_symbol(decl)

"""Return the `FormalKind` of elements of `decl`."""
carrier_element_kind(decl::AbstractCarrierDeclaration) = element_kind(decl)

"""Return the canonical tuple of `DeclarationRef` dependencies of `decl`."""
carrier_dependencies(decl::AbstractCarrierDeclaration) = dependencies(decl)

"""Return the equality interpretation identifier for `decl`."""
carrier_equality_interpretation(::SetDeclaration) = "eq.setoid.declared.v1"
carrier_equality_interpretation(decl::_ConstructedCarrierDeclaration) =
    decl.equality_interpretation.id

"""Return the provenance classification of `decl`:
`:assumed_set`, `:foundation_constructed`, or `:local_witness`."""
carrier_provenance_kind(::SetDeclaration) = :assumed_set
function carrier_provenance_kind(decl::_ConstructedCarrierDeclaration)
    decl.provenance === _FOUNDATION_CONSTRUCTED_CARRIER && return :foundation_constructed
    decl.provenance === _LOCAL_WITNESS_CARRIER && return :local_witness
    return :assumed_set
end

"""Verify that `decl` is admitted in `theory` and matches the exact admitted entry.
Throws `ArgumentError` or `UnknownDeclarationReferenceError` on mismatch."""
function verify_carrier_in_theory(theory::TheorySnapshot, decl::AbstractCarrierDeclaration)
    looked_up = lookup(theory, declaration_ref(decl))
    looked_up == decl || throw(ArgumentError(
        "carrier declaration $(semantic_id(decl)) is not admitted in the provided TheorySnapshot"))
    return decl
end

"""Query the mathematical existence basis of an admitted carrier in `theory`.
Returns a structured NamedTuple summarizing provenance, capability, construction
kind, contract mode, and foundation axiom rules."""
function carrier_existence_basis(theory::TheorySnapshot, decl::SetDeclaration)
    verify_carrier_in_theory(theory, decl)
    return (
        kind = :assumed_set,
        capability_id = nothing,
        construction_kind = nothing,
        contract_mode = nothing,
        axiom_rules = (),
        origin_id = nothing,
    )
end

function carrier_existence_basis(theory::TheorySnapshot, decl::_ConstructedCarrierDeclaration)
    verify_carrier_in_theory(theory, decl)
    entry = _entry_for(theory, declaration_ref(decl))
    ev = entry.admission.evidence
    if ev isa _ConstructedCarrierAdmissionEvidence
        basis = ev.existence_basis
        if basis isa _FoundationDerivedExistenceBasis
            return (
                kind = :foundation_derived,
                capability_id = basis.capability_id,
                construction_kind = basis.construction_kind,
                contract_mode = basis.contract_mode,
                axiom_rules = basis.axiom_rules,
                origin_id = decl.origin_id,
            )
        elseif basis isa _AssumedExistenceBasis
            return (
                kind = :assumed_origin,
                capability_id = basis.capability_id,
                construction_kind = nothing,
                contract_mode = nothing,
                axiom_rules = (),
                origin_id = decl.origin_id,
            )
        end
    end
    throw(ArgumentError("constructed carrier $(semantic_id(decl)) lacks valid existence basis"))
end
