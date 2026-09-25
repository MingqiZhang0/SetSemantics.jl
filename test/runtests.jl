using SetSemantics
using Test

const SS = SetSemantics

struct _TestEndpoint
    name::Symbol
end

struct _OpaqueCarrier
    identity_token::Base.RefValue{Nothing}
end
_OpaqueCarrier() = _OpaqueCarrier(Ref(nothing))
struct _ExplicitNotApplicableSet
    identity_token::Base.RefValue{Nothing}
end
_ExplicitNotApplicableSet() = _ExplicitNotApplicableSet(Ref(nothing))
struct _ValueContext
    label::Symbol
end
mutable struct _ReferenceContext end
struct _ThrowingMembershipContext
    identity_token::Base.RefValue{Nothing}
end
_ThrowingMembershipContext() = _ThrowingMembershipContext(Ref(nothing))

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
SS.same_context(a::_OpaqueCarrier, b::_OpaqueCarrier) =
    a.identity_token === b.identity_token ?
    Judgment(Affirmed; provenance="same opaque test context") :
    Judgment(Unknown; provenance="separate opaque test contexts")
SS.same_context(a::_ExplicitNotApplicableSet, b::_ExplicitNotApplicableSet) =
    a.identity_token === b.identity_token ?
    Judgment(Affirmed; provenance="same not-applicable test context") :
    Judgment(Unknown; provenance="separate not-applicable test contexts")
SS.same_context(a::_ThrowingMembershipContext, b::_ThrowingMembershipContext) =
    a.identity_token === b.identity_token ?
    Judgment(Affirmed; provenance="same throwing test context") :
    Judgment(Unknown; provenance="separate throwing test contexts")
SS.subseteq(a::ForeignSet, b::ForeignSet) = a === b ?
    Judgment(Affirmed; provenance="foreign set reflexivity") :
    Judgment(Denied; provenance="foreign test subset counterexample")
SS.left_endpoint(R::ForeignRelation) = R.left
SS.right_endpoint(R::ForeignRelation) = R.right
SS.relates(::ForeignRelation, x, y) =
    Judgment(x == y ? Affirmed : Denied; provenance="foreign equality relation")
SS.source(f::ForeignMap) = f.source_set
SS.target(f::ForeignMap) = f.target_set
SS.domain(f::ForeignMap) = f.actual_domain
SS.apply(f::ForeignMap, x) = f.rule(x)
SS.domain_inclusion(f::ForeignMap) = SS.subset_inclusion(domain(f), source(f))

SS.membership(::Int, ::_ExplicitNotApplicableSet) =
    Judgment(NotApplicable; provenance="provider says this membership question does not apply")
SS.membership(x, ::_ThrowingMembershipContext) = SS.membership(:internal, :no_provider)

include("evidence_sets.jl")
include("relations.jl")
include("subsets.jl")
include("maps.jl")
include("derived_sets.jl")
include("families.jl")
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
    @test (@inferred subseteq(ints, ints)) isa Judgment
    total_inclusion = @inferred domain_inclusion(f)
    @test total_inclusion isa SubsetInclusion
    reflexive_inclusion = @inferred subset_inclusion(ints, ints)
    restricted = @inferred restrict(f, ints, reflexive_inclusion)
    @test (@inferred apply(restricted, 4)) == 5
    image_set = @inferred image(f, ints, reflexive_inclusion)
    @test (@inferred membership(5, image_set)) isa Judgment
    preimage_set = @inferred preimage(f, ints, reflexive_inclusion)
    @test (@inferred membership(4, preimage_set)) isa Judgment
    family = IndexedFamily(ints, x -> x + 1)
    @test (@inferred family_value(family, 4)) == 5

    relation = SS.Relation(ints, ints, (x, y) -> iseven(x - y))
    @test (@inferred relates(relation, 1, 3)) isa Judgment
    partial = SS.PartialMap(ints, ints, ints, identity;
        domain_inclusion=SS.subset_inclusion(ints, ints))
    @test (@inferred apply(partial, 4)) == 4
    equivalence = EquivalenceRelation(relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    quotient = QuotientSet(equivalence)
    @test (@inferred same_class(EquivalenceClass(quotient, 1),
        EquivalenceClass(quotient, 3))) isa Judgment
end
