using Test
using SetSemantics

@testset "FW-F-B-01 semantic sets cannot grant core formation" begin
    ambient = DeclaredConstantTerm("governance.semantic-set.ambient", SetKind)
    semantic = power_set(ambient)
    mixed = product_set(semantic, ambient)
    nested = product_set(product_set(ambient, ambient), semantic)
    core = product_set(ambient, ambient)

    @test formal_kind(semantic) === SetKind
    @test !SetSemantics._is_core_formation_domain(semantic)
    @test !SetSemantics._is_core_formation_domain(mixed)
    @test !SetSemantics._is_core_formation_domain(nested)
    @test SetSemantics._is_core_formation_domain(core)
    @test_throws ArgumentError empty_set(semantic)
    @test_throws ArgumentError empty_set(mixed)
    @test_throws ArgumentError empty_set(nested)
end

@testset "FW-G-B-01 derived propositions do not promote formation" begin
    ambient = DeclaredConstantTerm("governance.derived.ambient", SetKind)
    point = ParameterTerm("governance.derived.point", ObjectKind)
    context = FormationContext()
    proposition = membership_formula(point, ambient)

    @test proposition isa FormalFormula
    @test isempty(context.facts)
    @test_throws ArgumentError formal_map("governance.bad-derived-domain",
        power_set(ambient), ambient, ambient)
end
