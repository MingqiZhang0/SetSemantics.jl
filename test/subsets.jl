@testset "subset queries are conservative mathematical judgments" begin
    integers = PredicateSet(:subset_integers, x -> x isa Int)
    separately_constructed = PredicateSet(:subset_integers, x -> x isa Int)
    nonnegative = PredicateSet(:subset_nonnegative, x -> x isa Int && x >= 0)

    reflexive = subseteq(integers, integers)
    @test is_affirmed(reflexive) && is_established(reflexive)
    @test is_unknown(subseteq(integers, separately_constructed))
    @test is_unknown(subseteq(nonnegative, integers))
    @test is_unknown(subseteq(integers, nonnegative))
    @test_throws InvalidSubsetInclusionError subset_inclusion(
        integers, separately_constructed)
    foreign = ForeignSet()
    foreign_other = ForeignSet()
    foreign_inclusion = subset_inclusion(foreign, foreign)
    @test is_affirmed(inclusion_evidence(foreign_inclusion))
    @test is_denied(subseteq(foreign, foreign_other))
    @test_throws InvalidSubsetInclusionError subset_inclusion(foreign, foreign_other)
    @test included_set(foreign_inclusion) === foreign
    @test ambient_set(foreign_inclusion) === foreign
end

@testset "subset inclusion evidence is bound, sealed, and composable" begin
    A = PredicateSet(:subset_A, x -> x isa Int)
    B = PredicateSet(:subset_B, x -> x isa Int)
    C = PredicateSet(:subset_C, x -> x isa Int)
    assumed = assume_subset(A, B; provenance="test subset assumption")
    @test is_affirmed(inclusion_evidence(assumed))
    @test is_assumption_dependent(inclusion_evidence(assumed))

    @test_throws InvalidSubsetInclusionError SubsetInclusion(A, B, Judgment(Denied))
    @test_throws InvalidSubsetInclusionError SubsetInclusion(A, B, Judgment(Unknown))
    @test_throws InvalidSubsetInclusionError SubsetInclusion(A, B, Judgment(NotApplicable))
    @test_throws InvalidSubsetInclusionError SubsetInclusion{
        typeof(A),typeof(B)}(A, B, Judgment(Unknown))

    established_bc = SubsetInclusion(B, C, Judgment(Affirmed))
    composed = SS._compose_inclusions(assumed, established_bc)
    @test included_set(composed) === A
    @test ambient_set(composed) === C
    @test is_affirmed(inclusion_evidence(composed))
    @test is_assumption_dependent(inclusion_evidence(composed))

    established_ab = SubsetInclusion(A, B, Judgment(Affirmed))
    established_composition = SS._compose_inclusions(established_ab, established_bc)
    @test is_established(inclusion_evidence(established_composition))

    other_B = PredicateSet(:subset_B, x -> x isa Int)
    unknown_middle = SubsetInclusion(other_B, C, Judgment(Affirmed))
    @test_throws SubsetContextIdentityUnknownError SS._compose_inclusions(
        established_ab, unknown_middle)

    endpoint_a, endpoint_b, endpoint_c = _TestEndpoint(:a),
        _TestEndpoint(:b), _TestEndpoint(:c)
    known_mismatch = SubsetInclusion(endpoint_c, endpoint_a, Judgment(Affirmed))
    @test_throws IncompatibleSubsetContextsError SS._compose_inclusions(
        SubsetInclusion(endpoint_a, endpoint_b, Judgment(Affirmed)), known_mismatch)
    @test_throws SubsetEndpointMismatchError SS._validated_inclusion(
        SubsetInclusion(endpoint_a, endpoint_b, Judgment(Affirmed)), endpoint_c, endpoint_b)
end
