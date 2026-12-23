using Test
using SetSemantics

@testset "MUTATION KILLER D-UNKNOWN-CODEC-TAG" begin
    reader = SetSemantics._reader(UInt8[0xff], SetSemantics.ReplayLimits())
    @test_throws SetSemantics.PortableArtifactParseError SetSemantics._rformal(reader)
end
