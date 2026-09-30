using Test
using SetSemantics

@testset "MUTATION KILLER A-BINDER-KIND" begin
    domain = DeclaredConstantTerm("mutation.A.domain", SetKind)
    @test_throws ArgumentError forall_in(domain; kind=ObjectKind) do _
        membership_formula(BoundVariableTerm(0, SetKind), domain)
    end
end
