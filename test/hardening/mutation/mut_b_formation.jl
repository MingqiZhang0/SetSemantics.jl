using Test
using SetSemantics

@testset "MUTATION KILLER B-FORMATION-QUALIFICATION" begin
    source = DeclaredConstantTerm("mutation.B.source", SetKind)
    actual_domain = DeclaredConstantTerm("mutation.B.domain", SetKind)
    target = DeclaredConstantTerm("mutation.B.target", SetKind)
    map = formal_map("mutation.B.map", source, actual_domain, target)
    point = ParameterTerm("mutation.B.point", ObjectKind)
    @test_throws ArgumentError apply_term(map, point)
    @test_throws ArgumentError apply_term(map, point;
        context=FormationContext(membership_formula(point, source)))
end
