# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
# Explicit adapters only. A finite oracle is not a kernel coverage theorem.
using Test, TOML
include("carrier_authority_protocol_prototype.jl")
include("functional_support_foundation_prototype.jl")
include("set_valued_family_representation_prototype.jl")
const P3B0=CarrierProtocolPrototype
const F3B0=FunctionalSupportPrototype
const R3B0=FamilyRepresentationPrototype

struct ModelCoverage
    theory::String
    foundation::String
    family::String
    carrier::String
    assumption::Symbol
    target::Tuple
end
function support_view(t,issuer,f,a,coverage,approved_targets)
    P3B0.consume(t,issuer,a.carrier)
    f.parent in (t.id,t.ancestry...) || throw(ArgumentError("foreign family stage"))
    expected=(:ALL_FIBER_ELEMENTS,R3B0.identity(f),a.carrier)
    coverage isa ModelCoverage || throw(ArgumentError("fake coverage"))
    (coverage.theory,coverage.foundation,coverage.family,coverage.carrier,
        coverage.assumption,coverage.target)==
        (issuer.id,t.foundation,R3B0.identity(f),a.carrier,:FOUNDATION_AXIOM,expected) ||
        throw(ArgumentError("coverage target/provenance mismatch"))
    expected in approved_targets || throw(ArgumentError("unvalidated coverage"))
    # Guard is retained in output. No core flag or new origin is returned.
    (structural=a.carrier,semantic=R3B0.identity(f),
        membership=(:EXISTS_INDEX,:INDEX_GUARD,:FIBER_MEMBERSHIP),
        provenance=:FOUNDATION_AXIOM)
end
function fixture()
    t0=P3B0.root()
    allowed=("I","function:f")
    b=R3B0.Binder("index.1","i",:ObjectKind)
    f=R3B0.family(t0.id,"I",b,R3B0.apply_set("f",R3B0.variable(b)),allowed)
    input=F3B0.FamilyInput(t0.id,f.index,R3B0.identity(f),R3B0.wire(f),f.equality,:functional)
    evidence=F3B0.FunctionEvidence(t0.id,f.index,input.family,f.equality,:DEFINITIONAL)
    c=F3B0.capability(t0.foundation)
    fa=F3B0.support(t0.foundation,c,(c,),input,evidence)
    pc=P3B0.Capability(fa.foundation,fa.capability,fa.revision)
    # Canonical family is a T0 prerequisite, independent of future U.
    stage=P3B0.State(t0.id,t0.foundation,(),(),(t0.dependencies...,input.family=>("I",)))
    a=P3B0.origin(stage,pc,fa.dependencies,fa.parameters,"support.1")
    registry=P3B0.Registry((pc,),(P3B0.origin_digest(a),))
    t1=P3B0.register(stage,a,registry)
    target=(:ALL_FIBER_ELEMENTS,input.family,a.carrier)
    coverage=ModelCoverage(t1.id,t1.foundation,input.family,a.carrier,fa.assumption,target)
    (;stage,t1,f,input,evidence,c,fa,a,registry,coverage,target,allowed)
end

function replay_envelope(q,bytes)
    d=TOML.parse(bytes)
    Set(keys(d))==Set(("family","foundation","origin")) ||
        throw(ArgumentError("unexpected replay envelope fields"))
    rf=R3B0.replay(d["family"],q.stage.id,q.allowed)
    R3B0.identity(rf)==q.input.family || throw(ArgumentError("wrong replay family"))
    F3B0.replay(d["foundation"],q.stage.foundation,(q.c,),q.input,q.evidence)
    t1=P3B0.replay(q.stage,d["origin"],q.registry)
    support_view(t1,t1,rf,q.a,q.coverage,(q.target,))
    (t1.id,R3B0.identity(rf))
end
function envelope(q)
    io=IOBuffer();TOML.print(io,Dict("family"=>R3B0.wire(q.f),
        "foundation"=>F3B0.wire(q.fa),"origin"=>P3B0.wire(q.a));sorted=true)
    String(take!(io))
end

@testset "3B0 integrated two-key model" begin
    q=fixture()
    @test !P3B0.visible(q.stage,q.a.carrier)
    @test P3B0.visible(q.t1,q.a.carrier)
    view=support_view(q.t1,q.t1,q.f,q.a,q.coverage,(q.target,))
    @test view.structural==q.a.carrier
    @test view.semantic==R3B0.identity(q.f)
    @test !R3B0.is_carrier(q.f)
    @test view.membership==(:EXISTS_INDEX,:INDEX_GUARD,:FIBER_MEMBERSHIP)
    @test P3B0.acyclic(q.t1.dependencies)
    @test !(q.a.carrier in q.fa.dependencies)
    @test_throws ArgumentError F3B0.support(q.stage.foundation,q.c,(),q.input,q.evidence)
    @test_throws ArgumentError P3B0.register(q.stage,q.f,q.registry)
    @test_throws ArgumentError P3B0.register(q.stage,(coverage=q.coverage,),q.registry)
    @test_throws ArgumentError support_view(q.t1,q.t1,q.f,q.a,nothing,(q.target,))
    @test_throws ArgumentError support_view(q.t1,q.t1,q.f,q.a,q.coverage,())
    @test_throws ArgumentError support_view(q.stage,q.t1,q.f,q.a,q.coverage,(q.target,))
    @test_throws ArgumentError P3B0.register(P3B0.root("foundation.B"),q.a,q.registry)
    false_cover=ModelCoverage(q.t1.id,q.t1.foundation,R3B0.identity(q.f),q.a.carrier,
        :FOUNDATION_AXIOM,(:U_RELATIVE_ONLY,R3B0.identity(q.f),q.a.carrier))
    @test_throws ArgumentError support_view(q.t1,q.t1,q.f,q.a,false_cover,(q.target,))
    laundered=ModelCoverage(q.t1.id,q.t1.foundation,R3B0.identity(q.f),q.a.carrier,
        :KernelChecked,q.target)
    @test_throws ArgumentError support_view(q.t1,q.t1,q.f,q.a,laundered,(q.target,))
    # Fresh model reconstruction: separate R/F/P validation, then coverage.
    rf=R3B0.replay(R3B0.wire(q.f),q.stage.id,q.allowed)
    rfa=F3B0.replay(F3B0.wire(q.fa),q.stage.foundation,(q.c,),q.input,q.evidence)
    t1=P3B0.replay(q.stage,P3B0.wire(q.a),q.registry)
    @test t1.id==q.t1.id
    @test R3B0.identity(rf)==R3B0.identity(q.f)
    @test rfa.assumption===:FOUNDATION_AXIOM
    @test support_view(t1,t1,rf,q.a,q.coverage,(q.target,))==view
    @test replay_envelope(q,envelope(q))==(q.t1.id,R3B0.identity(q.f))
    @test_throws ArgumentError replay_envelope(q,envelope(q)*"is_core=true\n")
    # Independent finite consumer oracle, including omitted element, oversized
    # support and inactive index. These are semantic controls, not certificates.
    fibers=Dict(1=>Set((2,3)),2=>Set((4,)))
    support=Set((2,3,4,99)); active=Set((1,))
    actual=Set(x for x in support if any(i -> i in active && x in fibers[i],keys(fibers)))
    @test actual==Set((2,3))
    @test !(99 in actual) && !(4 in actual)
    @test Set(x for x in support if any(i -> x in fibers[i],keys(fibers))) != actual
    @test !issubset(Set((2,3,4)),Set((2,3)))
    gap=only(filter(g -> g["id"]=="GAP-PC001-002",
        TOML.parsefile(joinpath(@__DIR__,"..","papers","gaps.toml"))["gap"]))
    @test gap["status"]=="OPEN" && gap["implementation_status"]=="NOT_IMPLEMENTED"
end

# Portable replay determinism observed by the runner in two Julia processes.
q3b0=fixture()
identity3b0=(q3b0.t1.id,R3B0.identity(q3b0.f))
if length(ARGS)==2 && ARGS[1]=="--write-replay"
    write(ARGS[2],envelope(q3b0))
elseif length(ARGS)==2 && ARGS[1]=="--read-replay"
    # Independent process consumes the exact first-process bytes. The reviewed
    # capabilities and approved request fixture are rebuilt out-of-band; wire
    # metadata cannot install its own trusted issuer or checked coverage.
    identity3b0=replay_envelope(q3b0,read(ARGS[2],String))
elseif !isempty(ARGS)
    error("usage: [--write-replay|--read-replay PATH]")
end
println("3B0 REPLAY IDENTITY ",identity3b0[1]," ",identity3b0[2])
