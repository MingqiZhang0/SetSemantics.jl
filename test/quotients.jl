function _parity_quotient(descriptor=:quotient_integers; assumed=false)
    integers = PredicateSet(descriptor, x -> x isa Int)
    parity = SS.Relation(integers, integers, (x, y) -> iseven(x - y))
    proof = assumed ? assume(Affirmed; provenance="equivalence assumed for this fixture") :
                      Judgment(Affirmed; provenance="congruence modulo two")
    equivalence = EquivalenceRelation(parity;
        reflexive=proof, symmetric=proof, transitive=proof)
    return QuotientSet(equivalence)
end

@testset "quotient classes are distinct from representatives" begin
    q = _parity_quotient()
    c1 = EquivalenceClass(q, 1)
    c3 = EquivalenceClass(q, 3)
    typed_c1 = EquivalenceClass{typeof(q),Int}(q, 1)
    @test representative(c1) == 1
    @test representative(c3) == 3
    @test typed_c1 == c1
    @test is_affirmed(same_class(typed_c1, c1))
    @test fieldtype(typeof(typed_c1), :quotient) == typeof(q)
    @test is_affirmed(same_class(c1, c3))
    @test is_established(same_class(c1, c3))
    @test is_denied(same_class(c1, EquivalenceClass(q, 2)))
    @test !isequal(c1, c3)
    @test c1 != c3
    @test_throws InvalidQuotientError EquivalenceClass{typeof(q),String}(q, "outside")
    @test_throws MethodError EquivalenceClass{typeof(q),Int}(
        q, 1, Judgment(Affirmed))
end

@testset "EquivalenceClass rejects fake quotients at typed construction" begin
    fake_carrier = PredicateSet(:fake_carrier, _ -> true)
    fake_q = FakeQuotient(fake_carrier)
    @test is_affirmed(membership(1, carrier(fake_q)))

    construction_result = try
        EquivalenceClass{typeof(fake_q),Int}(fake_q, 1)
    catch err
        err
    end
    @test construction_result isa Union{TypeError,MethodError}
    @test !(construction_result isa EquivalenceClass)
end

@testset "EquivalenceClass preserves representative evidence validation" begin
    carrier_set = PredicateSet(:representative_evidence_carrier, x ->
        x === :unknown ? Judgment(Unknown) :
        x === :not_applicable ? Judgment(NotApplicable) : x isa Int)
    relation = SS.Relation(carrier_set, carrier_set, (x, y) -> iseven(x - y))
    proof = Judgment(Affirmed; provenance="representative validation fixture")
    quotient = QuotientSet(EquivalenceRelation(relation;
        reflexive=proof, symmetric=proof, transitive=proof))

    @test_throws InvalidQuotientError EquivalenceClass{typeof(quotient),String}(quotient, "outside")
    @test_throws InvalidQuotientError EquivalenceClass{typeof(quotient),Symbol}(quotient, :unknown)
    @test_throws InvalidQuotientError EquivalenceClass{typeof(quotient),Symbol}(quotient, :not_applicable)
end

@testset "canonical quotient map and class context" begin
    q = _parity_quotient()
    projection = quotient_map(q)
    @test source(projection) === carrier(q)
    @test target(projection) === q
    @test is_affirmed(same_context(q, q))
    projected_1 = apply(projection, 1)
    projected_3 = apply(projection, 3)
    @test is_affirmed(same_class(projected_1, projected_3))
    @test is_unknown(same_class(projected_1, EquivalenceClass(_parity_quotient(:other), 3)))
    @test is_unknown(membership(EquivalenceClass(_parity_quotient(:other), 3), q))
    @test is_unknown(same_context(q, _parity_quotient(:other)))
    @test_throws MethodError +(q, q)

    assumed_q = _parity_quotient(:assumed_integers; assumed=true)
    assumed_same_class = same_class(EquivalenceClass(assumed_q, 1), EquivalenceClass(assumed_q, 3))
    assumed_different_class = same_class(EquivalenceClass(assumed_q, 1),
        EquivalenceClass(assumed_q, 2))
    @test is_affirmed(assumed_same_class) && is_assumption_dependent(assumed_same_class)
    @test is_denied(assumed_different_class) && is_assumption_dependent(assumed_different_class)
    @test is_assumption_dependent(membership(EquivalenceClass(assumed_q, 1), assumed_q))
    @test_throws MethodError SS.QuotientSet{typeof(assumed_q.equivalence)}(
        assumed_q.equivalence, Ref(nothing))
end

@testset "controlled operation-descent implication samples" begin
    q = _parity_quotient()
    addition = (x, y) -> x + y
    halving = (x, y) -> div(x, 2) + y - y

    supporting = SS._descent_sample(q, addition, 1, 3, 2, 4)
    counterexample = SS._descent_sample(q, halving, 1, 3, 0, 0)
    vacuous = SS._descent_sample(q, halving, 1, 2, 0, 0)
    @test is_affirmed(supporting)
    @test is_denied(counterexample)
    @test is_not_applicable(vacuous)

    unknown_carrier = PredicateSet(:unknown_descent_carrier,
        x -> x isa Int || x === :maybe)
    unknown_relation = SS.Relation(unknown_carrier, unknown_carrier, (x, y) ->
        (x === :maybe || y === :maybe) ? Judgment(Unknown) : iseven(x - y))
    unknown_equivalence = EquivalenceRelation(unknown_relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    unknown_q = QuotientSet(unknown_equivalence)
    unknown_premise = SS._descent_sample(unknown_q, addition, :maybe, 1, 0, 0)
    @test is_unknown(unknown_premise)

    assumed_q = _parity_quotient(:assumed_descent; assumed=true)
    assumed_supporting = SS._descent_sample(assumed_q, addition, 1, 3, 2, 4)
    assumed_counterexample = SS._descent_sample(assumed_q, halving, 1, 3, 0, 0)
    @test is_affirmed(assumed_supporting) && is_assumption_dependent(assumed_supporting)
    @test is_denied(assumed_counterexample) && is_assumption_dependent(assumed_counterexample)

    add_witness = SS._descend_binary(q, addition,
        Judgment(Affirmed; provenance="addition respects congruence modulo two"))
    result_a = SS._apply_descended(add_witness, EquivalenceClass(q, 1), EquivalenceClass(q, 2))
    result_b = SS._apply_descended(add_witness, EquivalenceClass(q, 3), EquivalenceClass(q, 4))
    @test representative(result_a) != representative(result_b)
    @test is_affirmed(same_class(result_a, result_b))

    @test_throws SS._NonDescendingOperationError SS._descend_binary(q, halving,
        Judgment(Denied; provenance="counterexample 1~3 changes output parity"))
    @test_throws MethodError SS._DescendedBinaryOperation{typeof(q),typeof(addition)}(
        q, addition, Judgment(Unknown))
    unknown_descent = try
        SS._descend_binary(q, addition, Judgment(Unknown; provenance="no descent argument"))
    catch err
        err
    end
    @test unknown_descent isa SS._DescentUnknownError
    @test is_unknown(unknown_descent.evidence)
end
