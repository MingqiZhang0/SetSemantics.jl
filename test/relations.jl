@testset "relations and equivalence evidence use open protocols" begin
    integers = PredicateSet(:relation_integers, x -> x isa Int)
    unknown_endpoint = PredicateSet(:unknown_endpoint,
        x -> x === :maybe ? Judgment(Unknown) : x isa Int)
    parity = SS.Relation(integers, integers, (x, y) -> iseven(x - y))
    @test is_affirmed(relates(parity, 1, 3))
    @test is_denied(relates(parity, 1, 2))
    @test is_not_applicable(relates(parity, "outside", 2))

    uncertain = SS.Relation(unknown_endpoint, integers, (x, y) -> x == y)
    @test is_unknown(relates(uncertain, :maybe, 1))
    @test_throws MethodError QuotientSet(parity)

    valid = EquivalenceRelation(parity;
        reflexive=Judgment(Affirmed; provenance="provider establishes reflexivity"),
        symmetric=Judgment(Affirmed; provenance="provider establishes symmetry"),
        transitive=Judgment(Affirmed; provenance="provider establishes transitivity"))
    @test is_established(equivalence_evidence(valid).reflexive)

    @test_throws InvalidEquivalenceError EquivalenceRelation(parity;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Unknown),
        transitive=Judgment(Affirmed))
    @test_throws InvalidEquivalenceError EquivalenceRelation(parity;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Denied),
        transitive=Judgment(Affirmed))

    invalid_properties = (; reflexive=Judgment(Unknown), symmetric=Judgment(Denied),
        transitive=Judgment(Unknown))
    @test_throws InvalidEquivalenceError SS.EquivalenceRelation{typeof(parity)}(
        parity, invalid_properties)
    @test_throws MethodError SS.EquivalenceRelation{typeof(parity)}(
        parity, invalid_properties, Judgment(Affirmed))

    other_context = PredicateSet(:other_relation_context, x -> x isa Int)
    non_endorelation = SS.Relation(integers, other_context, (x, y) -> x == y)
    @test_throws InvalidEquivalenceError EquivalenceRelation(non_endorelation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    valid_properties = (; reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    @test_throws InvalidEquivalenceError SS.EquivalenceRelation{typeof(non_endorelation)}(
        non_endorelation, valid_properties)

    assumed = EquivalenceRelation(parity;
        reflexive=assume(Affirmed; provenance="assumed"),
        symmetric=Judgment(Affirmed), transitive=Judgment(Affirmed))
    @test is_assumption_dependent(equivalence_evidence(assumed).reflexive)
    @test is_affirmed(relates(assumed, 1, 3))
    @test is_established(relates(assumed, 1, 3))
    @test is_denied(relates(assumed, 1, 2))
    @test is_established(relates(assumed, 1, 2))
    @test is_affirmed(SS.equivalence_validity(assumed))
    @test is_assumption_dependent(SS.equivalence_validity(assumed))

    quotient = QuotientSet(assumed)
    @test is_affirmed(SS.quotient_validity(quotient))
    @test is_assumption_dependent(SS.quotient_validity(quotient))
    @test_throws MethodError SS.QuotientSet{typeof(assumed)}(assumed, Ref(nothing))
end

@testset "foreign relation and set can define a quotient" begin
    carrier_set = ForeignSet()
    relation = ForeignRelation(carrier_set, carrier_set)
    equivalence = EquivalenceRelation(relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    quotient = QuotientSet(equivalence)
    @test carrier(quotient) === carrier_set
    same_foreign_context = ForeignSet(carrier_set.identity_token)
    @test is_affirmed(same_context(carrier_set, same_foreign_context))
    @test is_unknown(same_context(carrier_set, ForeignSet()))
    @test is_affirmed(relates(equivalence, 4, 4))
    @test is_denied(relates(equivalence, 4, 5))
    @test is_affirmed(same_class(EquivalenceClass(quotient, 4), EquivalenceClass(quotient, 4)))
end
