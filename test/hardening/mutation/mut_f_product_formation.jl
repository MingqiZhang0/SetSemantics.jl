using Test
using SetSemantics

@testset "MUTATION KILLER F-PRODUCT-FORMATION" begin
    domain = DeclaredConstantTerm("mutation.F.domain", SetKind)
    semantic = empty_set(domain)
    wrapped = product_set(semantic, domain)
    @test !SetSemantics._is_core_formation_domain(semantic)
    @test !SetSemantics._is_core_formation_domain(wrapped)
    @test_throws ArgumentError empty_set(wrapped)
end
