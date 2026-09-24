@testset "relations retain endpoints and property evidence" begin
    integers = PredicateSet(:relation_integers, x -> x isa Int)
    unknown_endpoint = PredicateSet(:unknown_endpoint,
        x -> x === :maybe ? Judgment(Unknown) : x isa Int)
    parity = SS.Relation(integers, integers, (x, y) -> iseven(x - y))
    @test is_established(relates(parity, 1, 3))
    @test is_refuted(relates(parity, 1, 2))
    @test is_not_applicable(relates(parity, "outside", 2))

    uncertain = SS.Relation(unknown_endpoint, integers, (x, y) -> x == y)
    @test is_unknown(relates(uncertain, :maybe, 1))
    @test_throws MethodError QuotientSet(parity)

    valid = EquivalenceRelation(parity;
        reflexive=Judgment(Established; provenance="parity proof"),
        symmetric=Judgment(Established; provenance="parity proof"),
        transitive=Judgment(Established; provenance="parity proof"))
    @test is_established(equivalence_evidence(valid).reflexive)

    @test_throws InvalidEquivalenceError EquivalenceRelation(parity;
        reflexive=Judgment(Established), symmetric=Judgment(Unknown),
        transitive=Judgment(Established))
    @test_throws InvalidEquivalenceError EquivalenceRelation(parity;
        reflexive=Judgment(Established), symmetric=Judgment(Established),
        transitive=Judgment(Refuted))

    other_context = PredicateSet(:other_relation_context, x -> x isa Int)
    non_endorelation = SS.Relation(integers, other_context, (x, y) -> x == y)
    @test_throws InvalidEquivalenceError EquivalenceRelation(non_endorelation;
        reflexive=Judgment(Established), symmetric=Judgment(Established),
        transitive=Judgment(Established))

    assumed = EquivalenceRelation(parity;
        reflexive=Judgment(Assumed; provenance="assumed"),
        symmetric=Judgment(Established), transitive=Judgment(Established))
    @test is_assumed(equivalence_evidence(assumed).reflexive)
end
