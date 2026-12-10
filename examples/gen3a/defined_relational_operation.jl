# JMC-GEN3A Example 2: Definitional Relation Abbreviation
#
# Demonstrates abbreviating a complex relational operation schema (e.g., a
# quotient operation with nested ExistsIn binders) into a fresh RelationDeclaration
# with certified fold/unfold and KernelChecked totality, functionality, and
# respectfulness transfer.

using SetSemantics
using Algebra

function run_defined_relational_operation_example()
    th = TheorySnapshot(SemanticSetCore())
    th, A = algebraic_carrier(th, "ex.def.A", "A")
    th, add_b = binary_operation(th, A, "ex.def.add", "+")
    th, add_rel = operation_to_relational(th, add_b; key="ex.def.add_rel", name="+")

    th, op_abbr, def_rel = abbreviate_relational_operation(th, add_rel;
        key="ex.def.add_abbr", name="AddAbbr")

    println("Definitional relation created: ", def_rel.key)
    println("  Totality KernelChecked:       ", op_abbr.totality isa Theorem)
    println("  Functionality KernelChecked:  ", op_abbr.functionality isa Theorem)
    println("  Respectfulness KernelChecked: ", op_abbr.respectfulness isa Theorem)
    println("  Biconditional Axiom:          ", def_rel.biconditional_axiom.semantic_key)
    return (th, op_abbr, def_rel)
end

if abspath(PROGRAM_FILE) == @__FILE__
    run_defined_relational_operation_example()
end
