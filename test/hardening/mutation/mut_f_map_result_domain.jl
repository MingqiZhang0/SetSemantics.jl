using Test
using SetSemantics

@testset "MUTATION KILLER F-SETKIND-MAP-RESULT" begin
    domain = DeclaredConstantTerm("mutation.F.map-domain", SetKind)
    target = DeclaredConstantTerm("mutation.F.map-target", SetKind)
    map = formal_map("mutation.F.set-map", domain, domain, target;
        result_kind=SetKind)
    point = ParameterTerm("mutation.F.map-point", ObjectKind)
    context = FormationContext(membership_formula(point, domain))
    result = map_apply_term(map, point; context)
    @test formal_kind(result) === SetKind
    @test !SetSemantics._is_core_formation_domain(result)
    @test_throws ArgumentError empty_set(result)
end
