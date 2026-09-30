using Test
using SetSemantics

@testset "MUTATION KILLER H-TRACE-TARGET" begin
    witness = ParameterTerm("mutation.H.witness", ObjectKind)
    child = BottomFormula()
    parent = and_formula(child, not_formula(child))
    child_event = FiniteTraceEvent(:witness, child, witness, (witness,))
    result = FiniteDecisionResult(parent, nothing, nothing, true,
        FiniteDecisionTrace((child_event,)))
    @test finite_witness(result) === nothing
end
