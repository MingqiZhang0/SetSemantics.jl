# JMC-ST2 Research Candidate: Public Map Qualification Interface.
#
# Provides a construction-agnostic query interface for admitted maps
# (primitive `MapDeclaration` and foundation-constructed functional-relation maps).

"""Return `true` iff `x` is a qualified `MapDeclaration`."""
is_map_declaration(x) = x isa MapDeclaration

"""Verify that `decl` is admitted in `theory` and matches the exact admitted entry."""
function verify_map_in_theory(theory::TheorySnapshot, decl::MapDeclaration)
    looked_up = lookup(theory, declaration_ref(decl))
    looked_up == decl || throw(ArgumentError(
        "map declaration $(semantic_id(decl)) is not admitted in the provided TheorySnapshot"))
    return decl
end

"""Return the admitted domain carrier declaration of `decl` in `theory`."""
function map_domain_carrier(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    return lookup(theory, decl.domain_ref)
end

"""Return the admitted codomain (target) carrier declaration of `decl` in `theory`."""
function map_codomain_carrier(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    return lookup(theory, decl.target_ref)
end

"""Return the equality semantics `(domain_eq, codomain_eq)` of `decl` in `theory`."""
function map_equality_semantics(theory::TheorySnapshot, decl::MapDeclaration)
    dom = map_domain_carrier(theory, decl)
    cod = map_codomain_carrier(theory, decl)
    return (
        domain = carrier_equality_interpretation(dom),
        codomain = carrier_equality_interpretation(cod),
    )
end

"""Return `true` iff `decl` is a total map (`source_ref == domain_ref`) in `theory`."""
function map_is_total(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    return decl.source_ref == decl.domain_ref
end

"""Return `true` iff `decl` has admitted respectfulness obligation in `theory`."""
function map_is_respectful(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    refs = admission_assumption_refs(theory, decl)
    return any(r -> r.label == "map.respectfulness", refs) ||
           !isempty(required_obligations(theory, decl))
end

"""Return the provenance classification of `decl` in `theory`:
`:foundation_constructed`, `:assumed_map`, or `:representative_realized`."""
function map_provenance_kind(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    if _has_functional_relation_map_basis(theory, decl)
        return :foundation_constructed
    end
    return :assumed_map
end

"""Query the mathematical existence basis of an admitted map in `theory`."""
function map_existence_basis(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    basis = _lookup_functional_relation_map_basis(theory, decl)
    if basis !== nothing
        return basis
    end
    return (
        kind = :assumed_map,
        capability_id = nothing,
        construction_kind = nothing,
        contract_mode = nothing,
        axiom_rules = (),
        graph_carrier_ref = nothing,
        has_representative_realization = true,
        has_computable_realization = false,
    )
end

"""Return `true` iff `decl` represents a representative-valued map in `theory`."""
function map_has_representative_realization(theory::TheorySnapshot, decl::MapDeclaration)
    verify_map_in_theory(theory, decl)
    return true
end

"""Return `false` for pure formal `MapDeclaration` (computable realization requires
an explicit `RuntimeInterpretation` binding)."""
map_has_computable_realization(::MapDeclaration) = false
