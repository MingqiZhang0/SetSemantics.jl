using SetSemantics
using Test

const SS = SetSemantics

struct _TestEndpoint
    name::Symbol
end

struct _OpaqueCarrier end
struct _ExplicitNotApplicableSet end
struct _ValueContext
    label::Symbol
end
mutable struct _ReferenceContext end
struct _ThrowingMembershipContext end

struct FakeQuotient{C}
    carrier_set::C
end

struct ForeignSet
    identity_token::Base.RefValue{Nothing}
end
ForeignSet() = ForeignSet(Ref(nothing))

struct ForeignRelation{L,R}
    left::L
    right::R
end

struct ForeignMap{S,T,D,F}
    source_set::S
    target_set::T
    actual_domain::D
    rule::F
end

SS.membership(x::Int, ::_TestEndpoint) = Judgment(Affirmed; provenance="test endpoint")
SS.same_context(a::_TestEndpoint, b::_TestEndpoint) =
    a.name === b.name ?
        (a.name === :assumed ? assume(Affirmed; provenance="test endpoint assumption") :
            Judgment(Affirmed; provenance="test endpoint names")) :
        Judgment(Denied; provenance="test endpoint names")

SS.membership(::Int, ::ForeignSet) = Judgment(Affirmed; provenance="foreign set provider")
SS.carrier(q::FakeQuotient) = q.carrier_set
SS.same_context(a::ForeignSet, b::ForeignSet) =
    a.identity_token === b.identity_token ?
        Judgment(Affirmed; provenance="same foreign set context") :
        Judgment(Unknown; provenance="separate foreign set contexts")
SS.left_endpoint(R::ForeignRelation) = R.left
SS.right_endpoint(R::ForeignRelation) = R.right
SS.relates(::ForeignRelation, x, y) =
    Judgment(x == y ? Affirmed : Denied; provenance="foreign equality relation")
SS.source(f::ForeignMap) = f.source_set
SS.target(f::ForeignMap) = f.target_set
SS.domain(f::ForeignMap) = f.actual_domain
SS.apply(f::ForeignMap, x) = f.rule(x)

SS.membership(::Int, ::_ExplicitNotApplicableSet) =
    Judgment(NotApplicable; provenance="provider says this membership question does not apply")
SS.membership(x, ::_ThrowingMembershipContext) = SS.membership(:internal, :no_provider)

include("evidence_sets.jl")
include("relations.jl")
include("maps.jl")
include("quotients.jl")
include("julia_semantics.jl")

@testset "dispatch and inference checks" begin
    ambiguities = Test.detect_ambiguities(SetSemantics; recursive=true)
    @test isempty(ambiguities)

    ints = PredicateSet(:integers_for_inference, x -> x isa Int)
    f = SS.Map(ints, ints, x -> x + 1)
    @test (@inferred membership(1, ints)) isa Judgment
    @test (@inferred same_context(ints, ints)) isa Judgment
    @test (@inferred apply(f, 4)) == 5

    relation = SS.Relation(ints, ints, (x, y) -> iseven(x - y))
    @test (@inferred relates(relation, 1, 3)) isa Judgment
    partial = SS.PartialMap(ints, ints, ints, identity;
        subset_evidence=Judgment(Affirmed))
    @test (@inferred apply(partial, 4)) == 4
    equivalence = EquivalenceRelation(relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    quotient = QuotientSet(equivalence)
    @test (@inferred same_class(EquivalenceClass(quotient, 1),
        EquivalenceClass(quotient, 3))) isa Judgment
end
