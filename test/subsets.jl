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

@testset "total-map domain inclusion is structural and established" begin
    opaque_source = _UnprovidedIdentityContext()
    opaque_target = _UnprovidedIdentityContext()
    @test is_unknown(same_context(opaque_source, opaque_source))
    @test is_unknown(subseteq(opaque_source, opaque_source))

    opaque_map = SS.Map(opaque_source, opaque_target, identity)
    opaque_inclusion = domain_inclusion(opaque_map)
    @test included_set(opaque_inclusion) === domain(opaque_map)
    @test ambient_set(opaque_inclusion) === source(opaque_map)
    @test is_affirmed(inclusion_evidence(opaque_inclusion))
    @test is_established(inclusion_evidence(opaque_inclusion))

    assumed_identity_source = _AssumedSelfIdentityContext()
    assumed_identity = same_context(assumed_identity_source, assumed_identity_source)
    @test is_affirmed(assumed_identity) && is_assumption_dependent(assumed_identity)
    assumed_identity_map = SS.Map(assumed_identity_source, opaque_target, identity)
    structural_inclusion = domain_inclusion(assumed_identity_map)
    @test included_set(structural_inclusion) === domain(assumed_identity_map)
    @test ambient_set(structural_inclusion) === source(assumed_identity_map)
    @test is_affirmed(inclusion_evidence(structural_inclusion))
    @test is_established(inclusion_evidence(structural_inclusion))
end

@testset "validated inclusions rebind endpoints and propagate assumptions" begin
    included_token = Ref(nothing)
    ambient_token = Ref(nothing)
    included_alias = _AliasContextA(included_token, Established)
    ambient_alias = _AliasContextA(ambient_token, Established)
    included_context = _AliasContextB(included_token, Established)
    ambient_context = _AliasContextB(ambient_token, Established)
    established_witness = SubsetInclusion(
        included_alias, ambient_alias, Judgment(Affirmed))

    integers = PredicateSet(:canonical_alias_membership, x -> x isa Int)
    partial = SS.PartialMap(ambient_context, integers, included_context, identity;
        domain_inclusion=established_witness)
    partial_inclusion = domain_inclusion(partial)
    @test included_set(partial_inclusion) === included_context
    @test ambient_set(partial_inclusion) === ambient_context
    @test fieldtype(typeof(partial), :domain_witness) === typeof(partial_inclusion)
    @test is_established(inclusion_evidence(partial_inclusion))

    image_map = SS.Map(ambient_context, integers, identity)
    image_set = image(image_map, included_context, established_witness)
    image_inclusion = image_domain_inclusion(image_set)
    @test included_set(image_inclusion) === included_context
    @test ambient_set(image_inclusion) === ambient_context
    @test fieldtype(typeof(image_set), :source_inclusion) === typeof(image_inclusion)

    assumed_included = _AliasContextA(Ref(nothing), AssumptionDependent)
    canonical_included = _AliasContextB(assumed_included.context_token, Established)
    established_ambient = _AliasContextA(Ref(nothing), Established)
    canonical_ambient = _AliasContextB(established_ambient.context_token, Established)
    established_input = SubsetInclusion(
        assumed_included, established_ambient, Judgment(Affirmed))
    assumed_partial = SS.PartialMap(canonical_ambient, integers, canonical_included,
        identity; domain_inclusion=established_input)
    rebound_assumption = domain_inclusion(assumed_partial)
    @test included_set(rebound_assumption) === canonical_included
    @test ambient_set(rebound_assumption) === canonical_ambient
    @test is_affirmed(inclusion_evidence(rebound_assumption))
    @test is_assumption_dependent(inclusion_evidence(rebound_assumption))

    established_included = _AliasContextA(Ref(nothing), Established)
    canonical_established_included = _AliasContextB(
        established_included.context_token, Established)
    assumed_ambient = _AliasContextA(Ref(nothing), AssumptionDependent)
    canonical_assumed_ambient = _AliasContextB(
        assumed_ambient.context_token, Established)
    ambient_assumption_input = SubsetInclusion(
        established_included, assumed_ambient, Judgment(Affirmed))
    ambient_assumption_partial = SS.PartialMap(canonical_assumed_ambient, integers,
        canonical_established_included, identity;
        domain_inclusion=ambient_assumption_input)
    @test is_assumption_dependent(inclusion_evidence(
        domain_inclusion(ambient_assumption_partial)))

    assumed_input_included = _AliasContextA(Ref(nothing), Established)
    assumed_input_ambient = _AliasContextA(Ref(nothing), Established)
    assumed_input = assume_subset(assumed_input_included, assumed_input_ambient)
    consumer_included = _AliasContextB(
        assumed_input_included.context_token, Established)
    consumer_ambient = _AliasContextB(
        assumed_input_ambient.context_token, Established)
    already_assumed = SS.PartialMap(consumer_ambient, integers, consumer_included,
        identity; domain_inclusion=assumed_input)
    @test is_assumption_dependent(inclusion_evidence(domain_inclusion(already_assumed)))

    target_token = Ref(nothing)
    target_context = _AliasContextB(target_token, Established)
    assumed_target_alias = _AliasContextA(target_token, AssumptionDependent)
    map_target_context = _AliasContextB(Ref(nothing), Established)
    preimage_input = SubsetInclusion(assumed_target_alias,
        _AliasContextA(map_target_context.context_token, Established), Judgment(Affirmed))
    preimage_map = SS.Map(integers, map_target_context, identity)
    preimage_set = preimage(preimage_map, target_context, preimage_input)
    target_inclusion = preimage_target_inclusion(preimage_set)
    @test included_set(target_inclusion) === target_context
    @test ambient_set(target_inclusion) === map_target_context
    @test fieldtype(typeof(preimage_set), :target_inclusion) === typeof(target_inclusion)
    positive_preimage = membership(1, preimage_set)
    @test is_affirmed(positive_preimage)
    @test is_assumption_dependent(positive_preimage)
end

@testset "canonical inclusion validation still rejects mismatched endpoints" begin
    included, ambient, other = _TestEndpoint(:included),
        _TestEndpoint(:ambient), _TestEndpoint(:other)
    witness = SubsetInclusion(included, ambient, Judgment(Affirmed))
    @test_throws SubsetEndpointMismatchError SS._validated_inclusion(
        witness, other, ambient)
    @test_throws SubsetEndpointMismatchError SS._validated_inclusion(
        witness, included, other)

    unknown = PredicateSet(:unknown_inclusion_endpoint, x -> x isa Int)
    @test_throws SubsetEndpointIdentityUnknownError SS._validated_inclusion(
        witness, unknown, ambient)
    @test_throws SubsetEndpointIdentityUnknownError SS._validated_inclusion(
        witness, included, unknown)
end
