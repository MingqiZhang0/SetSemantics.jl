@testset "software equality remains container-safe" begin
    q = _parity_quotient()
    c1 = EquivalenceClass(q, 1)
    c3 = EquivalenceClass(q, 3)
    c1_copy = EquivalenceClass(q, 1)
    other_context_copy = EquivalenceClass(_parity_quotient(), 1)

    @test is_established(same_class(c1, c3))
    @test isequal(c1, c1_copy)
    @test !isequal(c1, other_context_copy)
    @test hash(c1) == hash(c1_copy)

    dictionary = Dict(c1 => :one, c3 => :three)
    @test length(dictionary) == 2
    @test dictionary[c1_copy] == :one
    @test length(Set([c1, c3, c1_copy, other_context_copy])) == 3
end
