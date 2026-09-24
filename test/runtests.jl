using SetSemantics
using Test

const SS = SetSemantics

struct _TestEndpoint
    name::Symbol
end

struct _OpaqueCarrier end

SS.membership(x::Int, ::_TestEndpoint) = Judgment(Established; provenance="test endpoint")
SS.object_compatibility(a::_TestEndpoint, b::_TestEndpoint) =
    a.name === b.name ?
        Judgment(a.name === :assumed ? Assumed : Established; provenance="test endpoint names") :
        Judgment(Refuted; provenance="test endpoint names")

include("evidence_sets.jl")
include("relations.jl")
include("maps.jl")
include("quotients.jl")
include("julia_semantics.jl")

@testset "dispatch and inference checks" begin
    ambiguities = Test.detect_ambiguities(SetSemantics; recursive=true)
    @test isempty(ambiguities)

    ints = PredicateSet(:integers_for_inference, x -> x isa Int)
    f = SS.Map(ints, ints, x -> x + 1)
    @test (@inferred membership(1, ints)) isa Judgment
    @test (@inferred apply(f, 4)) == 5
end
