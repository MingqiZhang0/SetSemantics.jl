@testset "judgments separate proposition polarity from evidence" begin
    established_true = Judgment(Affirmed; provenance="exact rule")
    established_false = Judgment(Denied; provenance="exact counterexample")
    assumed_true = assume(Affirmed; provenance="caller supplied assumption")
    assumed_false = assume(Denied; provenance="caller supplied negative assumption")
    unknown = Judgment(Unknown; provenance="not decided")
    not_applicable = Judgment(NotApplicable; provenance="wrong context")

    @test is_affirmed(established_true)
    @test is_established(established_true)
    @test !is_assumption_dependent(established_true)
    @test is_denied(established_false)
    @test is_established(established_false)
    @test is_affirmed(assumed_true)
    @test is_assumption_dependent(assumed_true)
    @test !is_established(assumed_true)
    @test is_denied(assumed_false)
    @test is_assumption_dependent(assumed_false)
    @test !is_unknown(established_false)
    @test is_unknown(unknown)
    @test !is_denied(unknown)
    @test is_not_applicable(not_applicable)
    @test !is_unknown(not_applicable)
    @test is_unknown(SS._under_assumptions(unknown, assumed_true))
    @test is_not_applicable(SS._under_assumptions(not_applicable, assumed_false))
    @test provenance(established_true) == "exact rule"
    @test evidence_basis(assumed_false) === AssumptionDependent
    @test_throws MethodError Bool(unknown)
    @test_throws MethodError Bool(established_false)
    @test SS._lift_judgment(true).outcome === Affirmed
    @test SS._lift_judgment(false).outcome === Denied

    # Equivalence-law assumptions apply to quotient-level propositions, not
    # to an independently evaluated raw relation proposition.
    ints = PredicateSet(:judgment_relation_integers, x -> x isa Int)
    parity = SS.Relation(ints, ints, (x, y) -> iseven(x - y))
    under_assumed_laws = EquivalenceRelation(parity;
        reflexive=assume(Affirmed; provenance="reflexivity assumed"),
        symmetric=Judgment(Affirmed), transitive=Judgment(Affirmed))
    positive = relates(under_assumed_laws, 1, 3)
    negative = relates(under_assumed_laws, 1, 2)
    @test is_affirmed(positive) && is_established(positive)
    @test is_denied(negative) && is_established(negative)
    @test !is_unknown(negative)
end

@testset "predicate sets are mathematical contexts, not collections" begin
    integers = PredicateSet(:integers, x -> x isa Int)
    undecided = PredicateSet(:partly_known,
        x -> x === :mystery ? Judgment(Unknown) : x isa Int)
    naturals = PredicateSet(:naturals, x -> x isa Int && x >= 0)

    @test is_affirmed(membership(7, integers))
    @test is_denied(membership("7", integers))
    @test is_unknown(membership(:mystery, undecided))
    @test_throws MethodError membership(1, _OpaqueCarrier())
    @test is_not_applicable(membership(1, _ExplicitNotApplicableSet()))
    @test is_affirmed(membership(7, naturals))
    @test is_unknown(same_context(integers, naturals))
    @test is_affirmed(same_context(integers, integers))
    @test is_unknown(same_context(integers, PredicateSet(:integers, x -> x isa Int)))
    predicate = x -> x isa Int
    same_predicate_a = PredicateSet(:same_label, predicate)
    same_predicate_b = PredicateSet(:same_label, predicate)
    @test is_unknown(same_context(same_predicate_a, same_predicate_b))
    @test_throws MethodError PredicateSet{typeof(:same_label),typeof(predicate)}(
        :same_label, predicate, SS._ContextToken())
    reference_context = _ReferenceContext()
    @test is_unknown(same_context(reference_context, reference_context))
    @test is_unknown(same_context(_ValueContext(:same), _ValueContext(:same)))
    @test_throws MethodError 7 in integers
    @test_throws MethodError iterate(integers)
    @test_throws MethodError length(integers)
    @test_throws MethodError collect(integers)
end

@testset "descriptor collisions do not establish endpoint identity" begin
    all_integers = PredicateSet(:integers, x -> x isa Int)
    even_integers = PredicateSet(:integers, x -> x isa Int && iseven(x))
    @test all_integers.descriptor == even_integers.descriptor
    @test is_unknown(same_context(all_integers, even_integers))

    before = SS.Map(all_integers, all_integers, identity)
    after = SS.Map(even_integers, even_integers, identity)
    @test_throws EndpointContextUnknownError compose(after, before)
end

@testset "logical requirement conjunction" begin
    @test is_denied(SS._conjoin_requirements(Judgment(Denied), Judgment(Unknown)))
    @test is_unknown(SS._conjoin_requirements(Judgment(Affirmed), Judgment(Unknown)))
    @test is_not_applicable(SS._conjoin_requirements(Judgment(Affirmed), Judgment(NotApplicable)))
    combined = SS._conjoin_requirements(assume(Affirmed), Judgment(Affirmed))
    @test is_affirmed(combined) && is_assumption_dependent(combined)
end
