using Test
using SetSemantics

@testset "MUTATION KILLER C-KERNEL-TARGET" begin
    source = BottomFormula()
    wrong_goal = implies_formula(BottomFormula(), BottomFormula())
    result = check_certificate(ProofCertificate((HypothesisNode(1),), 1);
        context=ProofContext((source,)), goal=wrong_goal)
    @test !proof_accepted(result)
end
