# Example 3: Owner Blind-Test Template — Unknown Multi-Sorted Finite Algebra (Phase 2C)
# Modify only the signature, operations, generators, and relations below;
# zero production code edits are needed.
# Run with: F:\MathConstructsWorkshop\run_julia.ps1 --project=. examples/phase2c/unknown_algebra_template.jl

using SetSemantics
using Algebra

println("=== Phase 2C Example 3: Unknown 2-Sort Algebra Template ===")

t = TheorySnapshot(SemanticSetCore())
t, St = algebraic_carrier(t, "tpl.St", "State")
t, Sg = algebraic_carrier(t, "tpl.Sg", "Signal")
t, step_op = unary_operation(t, St, St, "tpl.step", "step")
t, trig_op = heterogeneous_binary_operation(t, Sg, St, St, "tpl.trig", "trigger")

spec = generative_theory_spec(t, AlgebraicCarrier[Sg, St], UniversalOperation[step_op, trig_op], EquationalLaw[])
ec_Sg = finite_carrier_representation(t, Sg, [0, 1])
ec_St = finite_carrier_representation(t, St, [0, 1, 2, 3])
rep = effective_representation(spec, [ec_Sg, ec_St], [
    callback_operation_realization(t, step_op, [ec_St], ec_St, x -> mod(x + 2, 4)),
    callback_operation_realization(t, trig_op, [ec_Sg, ec_St], ec_St, (s, x) -> s == 0 ? x : mod(x + 1, 4)),
])

sub = generate_subalgebra(spec, rep; generators=Dict(Sg => [0], St => [0]))
println("Generated State subalgebra = ", sort(sub.elements[St.decl.semantic_key]),
    " | verified=", verify_generated_subalgebra(sub).valid)

cg = generate_congruence(spec, rep; relations=Dict(Sg => [(0, 1)]))
q = realize_generated_quotient(cg)
println("Congruence classes (Signal, State) = (",
    length(cg.equivalence_classes[Sg.decl.semantic_key]), ", ",
    length(cg.equivalence_classes[St.decl.semantic_key]), ") | quotient=", q.status)
