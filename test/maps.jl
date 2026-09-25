@testset "maps carry endpoints and compose conservatively" begin
    integers = PredicateSet(:map_integers, x -> x isa Int)
    naturals = PredicateSet(:map_naturals, x -> x isa Int && x >= 0)
    square = x -> x * x
    f = SS.Map(integers, integers, square)
    g = SS.Map(naturals, naturals, square)
    @test source(f) === integers
    @test target(f) === integers
    @test domain(f) === source(f)
    @test source(g) === naturals
    @test target(g) === naturals
    @test is_unknown(same_context(source(f), source(g)))
    @test apply(f, -3) == 9
    @test_throws OutsideSourceError apply(g, -3)

    shift = SS.Map(integers, integers, x -> x + 2)
    triple = SS.Map(integers, integers, x -> 3x)
    composed = compose(triple, shift)
    @test source(composed) === integers
    @test target(composed) === integers
    @test apply(composed, 2) == 12

    h = SS.Map(integers, integers, x -> x - 1)
    left_associated = compose(compose(h, triple), shift)
    right_associated = compose(h, compose(triple, shift))
    @test apply(left_associated, 5) == apply(right_associated, 5)

    unknown_middle = PredicateSet(:separate_naturals_context, x -> x isa Int && x >= 0)
    f_unknown = SS.Map(integers, naturals, identity)
    g_unknown = SS.Map(unknown_middle, unknown_middle, identity)
    @test_throws EndpointContextUnknownError compose(g_unknown, f_unknown)

    endpoint_a, endpoint_b = _TestEndpoint(:a), _TestEndpoint(:b)
    known_bad_f = SS.Map(integers, endpoint_a, identity)
    known_bad_g = SS.Map(endpoint_b, integers, identity)
    @test_throws IncompatibleEndpointsError compose(known_bad_g, known_bad_f)

    assumed_endpoint = _TestEndpoint(:assumed)
    assumed_before = SS.Map(integers, assumed_endpoint, identity)
    assumed_after = SS.Map(assumed_endpoint, integers, identity)
    assumed_composition = compose(assumed_after, assumed_before)
    @test is_affirmed(SS.composition_context_evidence(assumed_composition))
    @test is_assumption_dependent(SS.composition_context_evidence(assumed_composition))
    @test is_affirmed(membership(1, domain(assumed_composition)))
    @test is_assumption_dependent(membership(1, domain(assumed_composition)))

    unknown_source = PredicateSet(:map_unknown_source,
        x -> x === :maybe ? Judgment(Unknown) : x isa Int)
    @test_throws SourceMembershipUnknownError apply(SS.Map(unknown_source, integers, identity), :maybe)
    @test_throws MethodError apply(SS.Map(_OpaqueCarrier(), integers, identity), 1)
    @test_throws MapMembershipNotApplicableError apply(SS.Map(_ExplicitNotApplicableSet(), integers, identity), 1)
    bad_target = SS.Map(integers, naturals, x -> x - 10)
    @test_throws TargetViolationError apply(bad_target, 2)
    unknown_target = PredicateSet(:unknown_target, _ -> Judgment(Unknown))
    @test apply(SS.Map(integers, unknown_target, identity), 9) == 9
    @test apply(SS.Map(integers, _OpaqueCarrier(), identity), 9) == 9
    @test_throws MapMembershipNotApplicableError apply(
        SS.Map(integers, _ExplicitNotApplicableSet(), identity), 9)
    @test_throws MethodError apply(
        SS.Map(integers, _ThrowingMembershipContext(), identity), 9)
end

@testset "foreign maps compose in either order with reference maps" begin
    carrier = ForeignSet()
    foreign = ForeignMap(carrier, carrier, carrier, x -> 3x)
    reference_before = SS.Map(carrier, carrier, x -> x + 2)
    reference_after = SS.Map(carrier, carrier, x -> 3x)
    foreign_before = ForeignMap(carrier, carrier, carrier, x -> x + 2)

    @test apply(compose(foreign, reference_before), 2) == 12
    @test apply(compose(reference_after, foreign_before), 2) == 12
end

@testset "partial maps use their actual domain as applicability" begin
    integers = PredicateSet(:partial_integers, x -> x isa Int)
    all_values = PredicateSet(:all_partial_values, _ -> true)
    evens = PredicateSet(:even_integers,
        x -> x === 2 ? Judgment(Unknown) : (x isa Int && iseven(x)))
    halve = SS.PartialMap(integers, integers, evens, x -> div(x, 2);
        domain_inclusion=SS.SubsetInclusion(evens, integers,
            Judgment(Affirmed; provenance="even integers are integers")))

    @test domain(halve) === evens
    @test is_established(inclusion_evidence(domain_inclusion(halve)))
    @test is_affirmed(membership(4, domain(halve)))
    @test is_denied(membership(3, domain(halve)))
    @test is_affirmed(membership(3, source(halve)))
    @test apply(halve, 8) == 4
    @test_throws OutsideDomainError apply(halve, 3)
    @test_throws DomainMembershipUnknownError apply(halve, 2)
    @test_throws InvalidSubsetInclusionError SS.SubsetInclusion(
        evens, integers, Judgment(Unknown))

    uncertain_source = PredicateSet(:uncertain_ambient_source,
        x -> x === :in_domain ? Judgment(Unknown) : x isa Int)
    actual_domain = PredicateSet(:actual_domain,
        x -> x === :in_domain || (x isa Int && iseven(x)))
    partial_with_uncertain_source = SS.PartialMap(uncertain_source, all_values,
        actual_domain, identity; domain_inclusion=SS.SubsetInclusion(
            actual_domain, uncertain_source, Judgment(Affirmed)))
    @test apply(partial_with_uncertain_source, :in_domain) === :in_domain

    opaque_source = _OpaqueCarrier()
    no_source_capability = SS.PartialMap(opaque_source, all_values,
        actual_domain, identity; domain_inclusion=SS.SubsetInclusion(
            actual_domain, opaque_source, Judgment(Affirmed)))
    @test apply(no_source_capability, :in_domain) === :in_domain

    throwing_endpoint = _ThrowingMembershipContext()
    throwing_source = SS.PartialMap(throwing_endpoint, all_values,
        actual_domain, identity; domain_inclusion=SS.SubsetInclusion(
            actual_domain, throwing_endpoint, Judgment(Affirmed)))
    @test_throws MethodError apply(throwing_source, :in_domain)

    contradictory_source = PredicateSet(:contradictory_source, x -> x isa Int)
    contradictory_domain = PredicateSet(:contradictory_domain,
        x -> x === :outside_source || (x isa Int && iseven(x)))
    contradictory = SS.PartialMap(contradictory_source, all_values,
        contradictory_domain, identity; domain_inclusion=SS.SubsetInclusion(
            contradictory_domain, contradictory_source, Judgment(Affirmed)))
    @test_throws InconsistentEvidenceError apply(contradictory, :outside_source)

    not_applicable_endpoint = _ExplicitNotApplicableSet()
    not_applicable_source = SS.PartialMap(not_applicable_endpoint, all_values,
        actual_domain, identity; domain_inclusion=SS.SubsetInclusion(
            actual_domain, not_applicable_endpoint, Judgment(Affirmed)))
    @test_throws InconsistentEvidenceError apply(not_applicable_source, 4)

    identity_map = SS.Map(integers, integers, identity)
    assumed_domain = SS.PartialMap(integers, integers, evens, identity;
        domain_inclusion=SS.assume_subset(evens, integers;
            provenance="subset inclusion assumed"))
    @test is_assumption_dependent(inclusion_evidence(domain_inclusion(assumed_domain)))
    assumed_composite = compose(assumed_domain, identity_map)
    @test is_affirmed(SS.composition_context_evidence(assumed_composite))
    @test is_established(SS.composition_context_evidence(assumed_composite))
    @test is_affirmed(membership(4, domain(assumed_composite)))
    @test is_assumption_dependent(membership(4, domain(assumed_composite)))

    @test apply(identity_map, 11) == 11

    composed = compose(halve, identity_map)
    @test is_affirmed(membership(8, domain(composed)))
    @test is_denied(membership(3, domain(composed)))
    @test is_unknown(membership(2, domain(composed)))
    @test apply(composed, 8) == 4
    @test_throws OutsideDomainError apply(composed, 3)
    @test_throws DomainMembershipUnknownError apply(composed, 2)
end

@testset "composed domains have stable direct context identity" begin
    integers = PredicateSet(:composed_domain_integers, x -> x isa Int)
    shift = SS.Map(integers, integers, x -> x + 1)
    double = SS.Map(integers, integers, x -> 2x)
    composite = compose(double, shift)

    d1 = domain(composite)
    d2 = domain(composite)
    @test is_affirmed(same_context(d1, d2))

    into_domain = SS.Map(integers, d1, identity)
    out_of_domain = SS.Map(d2, integers, identity)
    @test apply(compose(out_of_domain, into_domain), 4) == 4

    opaque_source = _OpaqueCarrier()
    partial_without_source_method = SS.PartialMap(opaque_source, integers,
        integers, identity; domain_inclusion=SS.SubsetInclusion(
            integers, opaque_source, Judgment(Affirmed)))
    inner_composite = compose(SS.Map(integers, integers, identity),
        partial_without_source_method)
    nested_composite = compose(SS.Map(integers, integers, identity), inner_composite)
    @test apply(nested_composite, 4) == 4

    other_composite = compose(double, shift)
    @test is_unknown(same_context(d1, domain(other_composite)))
    @test_throws MethodError SS._CompositeMap{typeof(double),typeof(shift)}(
        double, shift, Judgment(Affirmed), SS._ContextToken())
    @test_throws MethodError SS._CompositionDomain{typeof(composite)}(
        composite, SS._ContextToken())
end

@testset "invariant-bearing map constructors reject low-level bypasses" begin
    integers = PredicateSet(:constructor_integers, x -> x isa Int)
    evens = PredicateSet(:constructor_evens, x -> x isa Int && iseven(x))
    inclusion = SS.SubsetInclusion(evens, integers, Judgment(Affirmed))
    @test_throws SubsetEndpointIdentityUnknownError SS.PartialMap(
        integers, integers, PredicateSet(:different_even_context, x -> x isa Int && iseven(x)),
        identity; domain_inclusion=inclusion)
    @test_throws SubsetEndpointIdentityUnknownError SS.PartialMap{
        typeof(integers),typeof(integers),typeof(PredicateSet(:another_evens, identity)),
        typeof(identity),typeof(inclusion)}(
            integers, integers, PredicateSet(:another_evens, identity), identity, inclusion)
end
