function _parity_quotient(descriptor=:quotient_integers; assumed=false)
    integers = PredicateSet(descriptor, x -> x isa Int)
    parity = SS.Relation(integers, integers, (x, y) -> iseven(x - y))
    proof = assumed ? Judgment(Assumed; provenance="equivalence assumed for this fixture") :
                      Judgment(Established; provenance="congruence modulo two")
    equivalence = EquivalenceRelation(parity;
        reflexive=proof, symmetric=proof, transitive=proof)
    return QuotientSet(equivalence)
end

@testset "quotient classes are distinct from representatives" begin
    q = _parity_quotient()
    c1 = EquivalenceClass(q, 1)
    c3 = EquivalenceClass(q, 3)
    @test representative(c1) == 1
    @test representative(c3) == 3
    @test is_established(same_class(c1, c3))
    @test !isequal(c1, c3)
    @test c1 != c3
end

@testset "canonical quotient map and class context" begin
    q = _parity_quotient()
    projection = quotient_map(q)
    @test source(projection) === carrier(q)
    @test target(projection) === q
    projected_1 = apply(projection, 1)
    projected_3 = apply(projection, 3)
    @test is_established(same_class(projected_1, projected_3))
    @test is_unknown(same_class(projected_1, EquivalenceClass(_parity_quotient(:other), 3)))
    @test is_unknown(membership(EquivalenceClass(_parity_quotient(:other), 3), q))
    @test_throws MethodError +(q, q)

    assumed_q = _parity_quotient(:assumed_integers; assumed=true)
    @test is_assumed(same_class(EquivalenceClass(assumed_q, 1), EquivalenceClass(assumed_q, 3)))
end

@testset "controlled operation-descent experiment" begin
    q = _parity_quotient()
    addition = (x, y) -> x + y
    halving = (x, y) -> div(x, 2) + y - y

    @test is_established(SS._descent_sample(q, addition, 1, 3, 2, 4))
    @test is_refuted(SS._descent_sample(q, halving, 1, 3, 0, 0))

    add_witness = SS._descend_binary(q, addition,
        Judgment(Established; provenance="addition respects congruence modulo two"))
    result_a = SS._apply_descended(add_witness, EquivalenceClass(q, 1), EquivalenceClass(q, 2))
    result_b = SS._apply_descended(add_witness, EquivalenceClass(q, 3), EquivalenceClass(q, 4))
    @test representative(result_a) != representative(result_b)
    @test is_established(same_class(result_a, result_b))

    @test_throws SS._NonDescendingOperationError SS._descend_binary(q, halving,
        Judgment(Refuted; provenance="counterexample 1~3 changes output parity"))
    unknown_descent = try
        SS._descend_binary(q, addition, Judgment(Unknown; provenance="no descent argument"))
    catch err
        err
    end
    @test unknown_descent isa SS._DescentUnknownError
    @test is_unknown(unknown_descent.evidence)
end
