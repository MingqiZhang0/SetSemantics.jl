using Test
using SetSemantics
using Algebra

@testset "Algebra.jl Phase 1" begin
    include("formation.jl")
    include("group_theorems.jl")
    include("oracle_and_replay.jl")
end
