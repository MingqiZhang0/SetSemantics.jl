@testset "judgments preserve uncertainty" begin
    established = Judgment(Established; provenance="exact rule")
    refuted = Judgment(Refuted; provenance="exact counterexample")
    assumed = Judgment(Assumed; provenance="caller supplied assumption")
    unknown = Judgment(Unknown; provenance="not decided")
    not_applicable = Judgment(NotApplicable; provenance="wrong context")

    @test is_established(established)
    @test is_refuted(refuted)
    @test is_assumed(assumed)
    @test is_unknown(unknown)
    @test is_not_applicable(not_applicable)
    @test provenance(established) == "exact rule"
    @test !is_established(assumed)
    @test !is_unknown(refuted)
    @test !is_refuted(unknown)
    @test_throws MethodError Bool(unknown)
    @test_throws MethodError Bool(refuted)
    @test SS._lift_judgment(true).status === Established
    @test SS._lift_judgment(false).status === Refuted
end

@testset "predicate sets need not be collections" begin
    integers = PredicateSet(:integers, x -> x isa Int)
    undecided = PredicateSet(:partly_known, x -> x === :mystery ? Judgment(Unknown) : x isa Int)
    naturals = PredicateSet(:naturals, x -> x isa Int && x >= 0)

    @test is_established(membership(7, integers))
    @test is_refuted(membership("7", integers))
    @test is_unknown(membership(:mystery, undecided))
    @test is_not_applicable(membership(1, _OpaqueCarrier()))
    @test is_established(membership(7, naturals))
    @test is_unknown(object_compatibility(integers, naturals))
    @test is_established(object_compatibility(integers, PredicateSet(:integers, x -> x isa Int)))
    @test_throws MethodError 7 in integers
    @test_throws MethodError iterate(integers)
    @test_throws MethodError length(integers)
    @test_throws MethodError collect(integers)
end
