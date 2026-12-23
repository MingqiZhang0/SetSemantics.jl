using SetSemantics
using Test

const SS = SetSemantics

struct _FormalEqualityTrap end
Base.:(==)(::_FormalEqualityTrap, ::_FormalEqualityTrap) =
    error("runtime equality must not decide contextual mathematical equality")
Base.isequal(::_FormalEqualityTrap, ::_FormalEqualityTrap) =
    error("runtime isequal must not decide contextual mathematical equality")

struct _ForeignFormalTerm <: SS.FormalTerm
    kind::FormalKind
end
struct _ForeignFormalFormula <: SS.FormalFormula end
struct _ForeignFormalRelation <: SS.FormalTerm
    kind::FormalKind
end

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

struct _UnprovidedIdentityContext end
struct _AssumedSelfIdentityContext end

struct _AliasContextA
    context_token::Base.RefValue{Nothing}
    identity_basis::EvidenceBasis
end
struct _AliasContextB
    context_token::Base.RefValue{Nothing}
    identity_basis::EvidenceBasis
end
const _AliasContext = Union{_AliasContextA,_AliasContextB}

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
SS.same_context(a::_AssumedSelfIdentityContext, b::_AssumedSelfIdentityContext) =
    a === b ? assume(Affirmed; provenance="assumed self-context identity") :
        Judgment(Unknown; provenance="separate assumed-identity contexts")
function SS.same_context(a::_AliasContext, b::_AliasContext)
    a.context_token === b.context_token || return Judgment(Unknown;
        provenance="distinct alias context tokens")
    basis = a.identity_basis === AssumptionDependent ||
        b.identity_basis === AssumptionDependent ? AssumptionDependent : Established
    return Judgment(Affirmed; basis,
        provenance="shared test alias context token")
end
SS.membership(::Int, ::_AliasContext) =
    Judgment(Affirmed; provenance="test alias context membership")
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

const _FOUNDATION_TEST_FILES = (
    "evidence_sets.jl", "relations.jl", "subsets.jl", "maps.jl",
    "derived_sets.jl", "families.jl", "quotients.jl", "julia_semantics.jl")
const _PHASE_TEST_FILES = Dict(
    "A" => ("formal_ir.jl", "hardening/phase_a.jl"),
    "B" => ("formal_scoped.jl", "hardening/phase_b.jl"),
    "C" => ("proof_kernel.jl", "hardening/phase_c.jl"),
    "D" => ("phase_d_identity.jl", "phase_d_research_declarations.jl",
        "phase_d_complete.jl", "hardening/phase_d.jl"),
    "E" => ("phase_e_bridge.jl", "hardening/phase_e.jl"),
    "F" => ("phase_f_set_calculus.jl", "hardening/phase_f.jl",
        "hardening/scoped_binder_provenance.jl",
        "hardening/bind12_qualification_provenance.jl",
        "hardening/bind13_structural_authority.jl",
        "hardening/bind14_family_index_integration.jl",
        "hardening/fp3b001_binder_domain_context.jl",
        "hardening/range_independent_family_descriptor.jl"),
    "G" => ("phase_g_relation_map_calculus.jl", "hardening/phase_g.jl"),
    "H" => ("phase_h_finite_reasoning.jl", "hardening/phase_h.jl"),
    "I" => ("phase_i_structured_proof_ux.jl", "hardening/phase_i.jl"))
const _PHASE_ORDER = ("A", "B", "C", "D", "E", "F", "G", "H", "I")

const _FOCUSED_PHASE = uppercase(get(ENV, "SETSEMANTICS_FOCUSED_PHASE", ""))
if isempty(_FOCUSED_PHASE)
    foreach(include, _FOUNDATION_TEST_FILES)
    foreach(phase -> foreach(include, _PHASE_TEST_FILES[phase]), _PHASE_ORDER)
elseif haskey(_PHASE_TEST_FILES, _FOCUSED_PHASE)
    foreach(include, _PHASE_TEST_FILES[_FOCUSED_PHASE])
else
    error("SETSEMANTICS_FOCUSED_PHASE must be A through I or unset")
end

if isempty(_FOCUSED_PHASE)
    include("governance/dependency_graph.jl")
    include("governance/edge_contracts.jl")
    include("hardening/property_fuzz.jl")
    include("hardening/constitutional.jl")
    include("hardening/campaign3b1_pp_carrier_origin_tests.jl")
    include("hardening/campaign3b1_pp_repair_tests.jl")
    include("hardening/campaign3b1_s_certified_support_tests.jl")
    include("hardening/campaign3b1_s_closure_tests.jl")
    include("hardening/campaign3b1_f_foundation_provider_tests.jl")
    include("hardening/campaign3b1_f_closure_tests.jl")
    include("hardening/campaign3b1_pc001_tests.jl")
    include("hardening/campaign3b1_pc001_mc_tests.jl")
    include("papers/runtests.jl")
    include("campaign4_oracles_test.jl")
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
    included_token = Ref(nothing)
    ambient_token = Ref(nothing)
    included_alias = _AliasContextA(included_token, Established)
    ambient_alias = _AliasContextA(ambient_token, Established)
    included_context = _AliasContextB(included_token, Established)
    ambient_context = _AliasContextB(ambient_token, Established)
    alias_inclusion = SubsetInclusion(included_alias, ambient_alias, Judgment(Affirmed))
    canonical_partial = @inferred SS.PartialMap(ambient_context, ints,
        included_context, identity; domain_inclusion=alias_inclusion)
    canonical_partial_inclusion = @inferred domain_inclusion(canonical_partial)
    @test included_set(canonical_partial_inclusion) === included_context
    @test ambient_set(canonical_partial_inclusion) === ambient_context
    @test fieldtype(typeof(canonical_partial), 5) ===
        typeof(canonical_partial_inclusion)
    equivalence = EquivalenceRelation(relation;
        reflexive=Judgment(Affirmed), symmetric=Judgment(Affirmed),
        transitive=Judgment(Affirmed))
    quotient = QuotientSet(equivalence)
    @test (@inferred same_class(EquivalenceClass(quotient, 1),
        EquivalenceClass(quotient, 3))) isa Judgment
end
end
