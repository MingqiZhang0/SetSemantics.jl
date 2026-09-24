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

    other_context = PredicateSet(:other_relation_context, x -> x isa Int)
    non_endorelation = SS.Relation(integers, other_context, (x, y) -> x == y)
    @test_throws InvalidEquivalenceError EquivalenceRelation(non_endorelation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))

    assumed = EquivalenceRelation(parity;
        reflexive=assume(Affirmed; provenance="assumed"),
        symmetric=Judgment(Affirmed), transitive=Judgment(Affirmed))
    @test is_assumption_dependent(equivalence_evidence(assumed).reflexive)
    @test is_affirmed(relates(assumed, 1, 3))
    @test is_assumption_dependent(relates(assumed, 1, 3))
    @test is_denied(relates(assumed, 1, 2))
    @test is_assumption_dependent(relates(assumed, 1, 2))
end

@testset "foreign relation and set can define a quotient" begin
    carrier_set = ForeignSet()
    relation = ForeignRelation(carrier_set, carrier_set)
    equivalence = EquivalenceRelation(relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    quotient = QuotientSet(equivalence)
    @test carrier(quotient) === carrier_set
    @test is_affirmed(relates(equivalence, 4, 4))
    @test is_denied(relates(equivalence, 4, 5))
    @test is_affirmed(same_class(EquivalenceClass(quotient, 4), EquivalenceClass(quotient, 4)))
end
