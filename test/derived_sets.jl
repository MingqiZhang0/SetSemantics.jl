@testset "domain inclusion and restriction compose proposition-bound evidence" begin
    integers = PredicateSet(:derived_integers, x -> x isa Int)
    evens = PredicateSet(:derived_evens, x -> x isa Int && iseven(x))
    multiples_of_four = PredicateSet(:derived_multiples_of_four,
        x -> x isa Int && x % 4 == 0)
    total = SS.Map(integers, integers, x -> x + 1)

    total_domain = domain_inclusion(total)
    @test included_set(total_domain) === integers
    @test ambient_set(total_domain) === integers
    @test is_established(inclusion_evidence(total_domain))

    restricted_total = restrict(total, evens,
        SubsetInclusion(evens, integers, Judgment(Affirmed)))
    @test source(restricted_total) === integers
    @test target(restricted_total) === integers
    @test domain(restricted_total) === evens
    @test apply(restricted_total, 8) == apply(total, 8)
    @test_throws OutsideDomainError apply(restricted_total, 3)

    partial = SS.PartialMap(integers, integers, evens, x -> div(x, 2);
        domain_inclusion=SubsetInclusion(evens, integers, Judgment(Affirmed)))
    @test included_set(domain_inclusion(partial)) === evens
    @test ambient_set(domain_inclusion(partial)) === integers
    @test is_established(inclusion_evidence(domain_inclusion(partial)))

    restricted_partial = restrict(partial, multiples_of_four,
        SubsetInclusion(multiples_of_four, evens, Judgment(Affirmed)))
    @test source(restricted_partial) === integers
    @test target(restricted_partial) === integers
    @test domain(restricted_partial) === multiples_of_four
    @test apply(restricted_partial, 8) == apply(partial, 8)
    @test is_established(inclusion_evidence(domain_inclusion(restricted_partial)))

    @test_throws SubsetEndpointIdentityUnknownError restrict(partial, multiples_of_four,
        SubsetInclusion(multiples_of_four, integers, Judgment(Affirmed)))

    assumed_partial = SS.PartialMap(integers, integers, evens, identity;
        domain_inclusion=assume_subset(evens, integers))
    assumed_restriction = restrict(assumed_partial, multiples_of_four,
        assume_subset(multiples_of_four, evens))
    @test is_assumption_dependent(inclusion_evidence(domain_inclusion(assumed_restriction)))

    composite = compose(SS.Map(integers, integers, identity), partial)
    @test is_affirmed(inclusion_evidence(domain_inclusion(composite)))
    @test is_established(inclusion_evidence(domain_inclusion(composite)))
    assumed_composite = compose(SS.Map(integers, integers, identity), assumed_partial)
    @test is_assumption_dependent(inclusion_evidence(domain_inclusion(assumed_composite)))
    nested = compose(SS.Map(integers, integers, identity), assumed_composite)
    @test is_assumption_dependent(inclusion_evidence(domain_inclusion(nested)))

    foreign_context = ForeignSet()
    foreign_map = ForeignMap(foreign_context, foreign_context, foreign_context, x -> 2x)
    foreign_restriction = restrict(foreign_map, foreign_context,
        subset_inclusion(foreign_context, foreign_context))
    @test apply(foreign_restriction, 5) == apply(foreign_map, 5)
end

@testset "lazy image descriptors keep existential membership undecided" begin
    integers = PredicateSet(:image_integers, x -> x isa Int)
    evens = PredicateSet(:image_evens, x -> x isa Int && iseven(x))
    nonnegative = PredicateSet(:image_nonnegative, x -> x isa Int && x >= 0)
    doubling = SS.Map(integers, integers, x -> 2x)
    image_set = image(doubling, evens,
        SubsetInclusion(evens, integers, Judgment(Affirmed)))
    assumed_image = image(doubling, evens, assume_subset(evens, integers))
    wrong_source_witness = SubsetInclusion(evens, nonnegative, Judgment(Affirmed))

    @test defining_map(image_set) === doubling
    @test image_source_set(image_set) === evens
    @test is_affirmed(same_context(image_set, image_set))
    @test is_unknown(same_context(image_set, image(doubling, evens,
        SubsetInclusion(evens, integers, Judgment(Affirmed)))))
    @test is_unknown(membership(4, image_set))
    @test is_assumption_dependent(inclusion_evidence(image_domain_inclusion(assumed_image)))
    @test is_unknown(subseteq(image_set, integers))
    @test_throws SubsetEndpointIdentityUnknownError image(doubling, evens,
        wrong_source_witness)
    @test_throws SubsetEndpointIdentityUnknownError ImageSet{
        typeof(doubling),typeof(evens),typeof(wrong_source_witness)}(
            doubling, evens, wrong_source_witness)
    @test_throws InvalidSubsetInclusionError image(doubling, evens,
        subset_inclusion(evens, integers))
    @test_throws MethodError iterate(image_set)

    # A positive result in the declared target does not solve existential image membership.
    @test is_affirmed(membership(5, target(doubling)))
    @test is_unknown(membership(5, image_set))

    # Foreign map/set protocols are sufficient for image construction.
    foreign = ForeignSet()
    foreign_map = ForeignMap(foreign, foreign, foreign, identity)
    foreign_image = image(foreign_map, foreign, subset_inclusion(foreign, foreign))
    @test is_unknown(membership(1, foreign_image))
end

@testset "preimage membership follows domain, action, and target judgments" begin
    integers = PredicateSet(:preimage_integers, x -> x isa Int)
    evens = PredicateSet(:preimage_evens, x -> x isa Int && iseven(x))
    naturals = PredicateSet(:preimage_naturals, x -> x isa Int && x >= 0)
    half = SS.PartialMap(integers, integers, evens, x -> div(x, 2);
        domain_inclusion=SubsetInclusion(evens, integers, Judgment(Affirmed)))
    naturals_integers = SubsetInclusion(naturals, integers, Judgment(Affirmed))
    natural_preimage = preimage(half, naturals, naturals_integers)

    @test is_affirmed(membership(8, natural_preimage))
    @test is_denied(membership(3, natural_preimage))
    @test is_affirmed(inclusion_evidence(preimage_domain_inclusion(natural_preimage)))
    @test included_set(preimage_domain_inclusion(natural_preimage)) === natural_preimage
    @test is_established(inclusion_evidence(preimage_source_inclusion(natural_preimage)))
    @test is_affirmed(same_context(natural_preimage, natural_preimage))
    @test is_unknown(same_context(natural_preimage,
        preimage(half, naturals, naturals_integers)))
    @test_throws MethodError iterate(natural_preimage)
    @test_throws InvalidSubsetInclusionError preimage(half, naturals,
        subset_inclusion(naturals, integers))

    wrong_target_witness = SubsetInclusion(naturals, evens, Judgment(Affirmed))
    @test_throws SubsetEndpointIdentityUnknownError preimage(half, naturals,
        wrong_target_witness)
    @test_throws SubsetEndpointIdentityUnknownError PreimageSet{
        typeof(half),typeof(naturals),typeof(wrong_target_witness)}(
            half, naturals, wrong_target_witness)

    unknown_domain = PredicateSet(:preimage_unknown_domain,
        x -> x === :maybe ? Judgment(Unknown) : (x isa Int && iseven(x)))
    uncertain_map = SS.PartialMap(integers, integers, unknown_domain, identity;
        domain_inclusion=SubsetInclusion(unknown_domain, integers, Judgment(Affirmed)))
    uncertain_preimage = preimage(uncertain_map, naturals, naturals_integers)
    @test is_unknown(membership(:maybe, uncertain_preimage))

    opaque_domain = _OpaqueCarrier()
    no_domain_rule = ForeignMap(opaque_domain, integers, opaque_domain, identity)
    no_domain_preimage = preimage(no_domain_rule, naturals, naturals_integers)
    @test is_unknown(membership(1, no_domain_preimage))

    throwing_domain = _ThrowingMembershipContext()
    throwing_domain_map = ForeignMap(throwing_domain, integers, throwing_domain, identity)
    throwing_domain_preimage = preimage(throwing_domain_map, naturals,
        naturals_integers)
    @test_throws MethodError membership(1, throwing_domain_preimage)

    opaque_target = _OpaqueCarrier()
    no_target_membership = ForeignMap(integers, opaque_target, integers, identity)
    opaque_target_preimage = preimage(no_target_membership, opaque_target,
        subset_inclusion(opaque_target, opaque_target))
    @test is_unknown(membership(1, opaque_target_preimage))

    not_applicable_target = _ExplicitNotApplicableSet()
    ordinary_target = PredicateSet(:preimage_ordinary_target, x -> x isa Int)
    map_to_ordinary_target = SS.Map(integers, ordinary_target, identity)
    not_applicable_preimage = preimage(map_to_ordinary_target, not_applicable_target,
        SubsetInclusion(not_applicable_target, ordinary_target, Judgment(Affirmed)))
    @test is_not_applicable(membership(1, not_applicable_preimage))

    never = PredicateSet(:preimage_never, _ -> false)
    assumed_preimage = preimage(SS.Map(integers, integers, identity), never,
        assume_subset(never, integers))
    assumed_negative = membership(1, assumed_preimage)
    @test is_denied(assumed_negative) && is_assumption_dependent(assumed_negative)
    assumed_positive_preimage = preimage(SS.Map(integers, integers, identity), naturals,
        assume_subset(naturals, integers))
    assumed_positive = membership(1, assumed_positive_preimage)
    @test is_affirmed(assumed_positive) && is_assumption_dependent(assumed_positive)

    assumption_dependent_map = SS.PartialMap(integers, integers, evens, identity;
        domain_inclusion=assume_subset(evens, integers))
    source_inclusion = preimage_source_inclusion(
        preimage(assumption_dependent_map, naturals, naturals_integers))
    @test is_assumption_dependent(inclusion_evidence(source_inclusion))

    foreign = ForeignSet()
    foreign_map = ForeignMap(foreign, foreign, foreign, identity)
    foreign_preimage = preimage(foreign_map, foreign, subset_inclusion(foreign, foreign))
    @test is_affirmed(membership(1, foreign_preimage))
end
