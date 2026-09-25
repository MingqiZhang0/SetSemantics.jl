@testset "indexed families use mathematical index contexts" begin
    symbols = PredicateSet(:family_symbols, x -> x isa Symbol)
    family = IndexedFamily(symbols, i -> i === :fiber ?
        PredicateSet(:fiber_set, x -> x isa Int) : 17)

    @test index_set(family) === symbols
    @test family_value(family, :fiber) isa PredicateSet
    @test family_value(family, :number) === 17
    @test is_affirmed(same_context(family, family))
    @test is_unknown(same_context(family,
        IndexedFamily(symbols, i -> i === :fiber ? :other : 17)))
    @test_throws OutsideIndexSetError family_value(family, 1)
    @test_throws MethodError iterate(family)
    @test_throws MethodError length(family)

    non_enumerable = PredicateSet(:family_non_enumerable,
        x -> x isa String && startswith(x, "i"))
    non_enumerable_family = IndexedFamily(non_enumerable, i -> Symbol(i))
    @test family_value(non_enumerable_family, "index") === :index

    unknown_indices = PredicateSet(:family_unknown_indices,
        i -> i === :maybe ? Judgment(Unknown) : i isa Symbol)
    unknown_family = IndexedFamily(unknown_indices, identity)
    @test_throws IndexMembershipUnknownError family_value(unknown_family, :maybe)

    not_applicable_family = IndexedFamily(_ExplicitNotApplicableSet(), identity)
    @test_throws IndexMembershipNotApplicableError family_value(not_applicable_family, 1)

    # No membership method remains capability absence, and an internal MethodError
    # from a defined provider is not mistaken for missing capability.
    @test_throws MethodError family_value(IndexedFamily(_OpaqueCarrier(), identity), 1)
    @test_throws MethodError family_value(
        IndexedFamily(_ThrowingMembershipContext(), identity), 1)
end
