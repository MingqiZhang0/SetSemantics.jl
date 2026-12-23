# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
# Closed toy trust registry supplied out-of-band. No mathematics, production
# types, cryptographic signatures, or production authority is implemented here.
module CarrierProtocolPrototype
using SHA, TOML, Test

digest(parts...) = bytes2hex(sha256(join(string(ncodeunits(string(p)),":",p)
    for p in parts)))

struct Capability
    foundation::String
    id::String
    revision::Int
end
struct State
    id::String
    foundation::String
    ancestry::Tuple
    carriers::Tuple
    dependencies::Tuple # immutable ID => dependency IDs graph
end
struct Origin
    foundation::String
    capability::String
    revision::Int
    parent::String
    dependencies::Tuple
    parameters::String # opaque canonical bytes; protocol does not interpret math
    key::String
    carrier::String
    provenance::Symbol
end
struct Registry
    capabilities::Tuple
    approved::Tuple # exact origin digests from an external reviewed validator
end
origin_digest(a::Origin) = digest(a.foundation,a.capability,a.revision,a.parent,
    digest(a.dependencies...),a.parameters,a.key,a.carrier,a.provenance)
carrier_id(foundation,parent,capability,revision,parameters,key) =
    digest(foundation,parent,capability,revision,parameters,key)
function origin(t::State,c::Capability,dependencies,parameters,key;
        provenance=:FOUNDATION_CONSTRUCTED_CARRIER)
    Origin(c.foundation,c.id,c.revision,t.id,Tuple(dependencies),parameters,key,
        carrier_id(c.foundation,t.id,c.id,c.revision,parameters,key),provenance)
end
root(f="foundation.A",key="root") = State(digest(f,key),f,(),(),("I"=>(),))
function acyclic(graph)
    marks = Dict{String,Int}()
    nodes = Dict(graph)
    function visit(id)
        get(marks,id,0) == 1 && throw(ArgumentError("dependency cycle"))
        get(marks,id,0) == 2 && return
        haskey(nodes,id) || throw(ArgumentError("missing dependency"))
        marks[id] = 1
        for dep in nodes[id]; visit(dep) end
        marks[id] = 2
    end
    for id in keys(nodes); visit(id) end
    true
end
function register(t::State,a::Origin,r::Registry;name="U")
    a.parent == t.id || throw(ArgumentError("foreign parent theory"))
    a.foundation == t.foundation || throw(ArgumentError("foreign foundation"))
    any(c -> (c.foundation,c.id,c.revision) ==
        (a.foundation,a.capability,a.revision),r.capabilities) ||
        throw(ArgumentError("unknown capability or revision"))
    a.provenance === :FOUNDATION_CONSTRUCTED_CARRIER ||
        throw(ArgumentError("wrong provenance class"))
    a.carrier == carrier_id(a.foundation,a.parent,a.capability,a.revision,
        a.parameters,a.key) || throw(ArgumentError("tampered identity"))
    a.carrier in t.carriers && throw(ArgumentError("duplicate carrier identity"))
    acyclic((t.dependencies...,a.carrier=>a.dependencies))
    origin_digest(a) in r.approved || throw(ArgumentError("unapproved origin"))
    # Publication follows all validation. No counter, cache, seal or ID leaks.
    child = digest(t.id,origin_digest(a))
    State(child,t.foundation,(t.id,t.ancestry...),
        (t.carriers...,a.carrier),(t.dependencies...,a.carrier=>a.dependencies))
end
register(::State,::Any,::Registry;kwargs...) = throw(ArgumentError("not origin authority"))
visible(t::State,id) = id in t.carriers
function consume(t::State,issuer::State,id)
    t.foundation == issuer.foundation &&
        (t.id == issuer.id || issuer.id in t.ancestry) && visible(t,id) ||
        throw(ArgumentError("foreign/reverse stage carrier use"))
    id
end
function wire(a::Origin)
    d = Dict("foundation"=>a.foundation,"capability"=>a.capability,
        "revision"=>a.revision,"parent"=>a.parent,
        "dependencies"=>collect(a.dependencies),"parameters"=>a.parameters,
        "key"=>a.key,"carrier"=>a.carrier,"provenance"=>string(a.provenance))
    io=IOBuffer(); TOML.print(io,d;sorted=true); String(take!(io))
end
function replay(t::State,bytes::String,r::Registry)
    d=TOML.parse(bytes)
    Set(keys(d)) == Set(("foundation","capability","revision","parent",
        "dependencies","parameters","key","carrier","provenance")) ||
        throw(ArgumentError("unknown origin fields / authority bit"))
    a=Origin(d["foundation"],d["capability"],d["revision"],d["parent"],
        Tuple(d["dependencies"]),d["parameters"],d["key"],d["carrier"],
        Symbol(d["provenance"]))
    register(t,a,r)
end
replace(a::Origin;foundation=a.foundation,capability=a.capability,
    revision=a.revision,parent=a.parent,dependencies=a.dependencies,
    parameters=a.parameters,key=a.key,carrier=a.carrier,provenance=a.provenance) =
    Origin(foundation,capability,revision,parent,dependencies,parameters,key,carrier,provenance)

function tests()
    @testset "3B0-P carrier authority protocol" begin
        t0=root(); c=Capability(t0.foundation,"opaque.capability",1)
        a=origin(t0,c,("I",),"opaque parameters","fresh.1")
        # Independent negative oracle: delimiter-bearing IDs cannot alias a list.
        @test origin_digest(replace(a;dependencies=("left","right"))) !=
            origin_digest(replace(a;dependencies=("left,right",)))
        r=Registry((c,),(origin_digest(a),))
        t1=register(t0,a,r) # P-01
        @test t1.id != t0.id
        @test visible(t1,a.carrier) # P-02
        @test !visible(t0,a.carrier) # P-03
        b=origin(t1,c,(a.carrier,),"other parameters","fresh.2")
        rr=Registry((c,),(r.approved...,origin_digest(b)))
        t2=register(t1,b,rr) # P-04
        @test t1.id in t2.ancestry
        rebuilt=replay(root(),wire(a),Registry((Capability(t0.foundation,c.id,1),),r.approved))
        @test rebuilt.id == t1.id && rebuilt.carriers == t1.carriers # P-05
        @test consume(t2,t1,a.carrier) == a.carrier # P-06
        other=root(t0.foundation,"unrelated")
        same=origin(other,c,("I",),"opaque parameters","fresh.1")
        alternate=register(other,same,Registry((c,),(origin_digest(same),));name="U")
        @test same.carrier != a.carrier && alternate.id != t1.id # P-07
        independent=origin(t0,c,("I",),"opaque parameters","fresh.2")
        @test independent.carrier != a.carrier # P-08
        for payload in ((kind=:SetKind,), (theorem="checked",), (membership=true,))
            @test_throws ArgumentError register(t0,payload,r) # P-N01..03
        end
        @test_throws ArgumentError register(t0,replace(a;foundation="foundation.B"),r)
        @test_throws ArgumentError register(other,a,r)
        @test_throws ArgumentError register(t0,replace(a;dependencies=("missing",)),r)
        @test_throws ArgumentError register(t0,replace(a;dependencies=(a.carrier,)),r)
        cyclic=State(t0.id,t0.foundation,(),(),("I"=>(),"V"=>(a.carrier,)))
        @test_throws ArgumentError register(cyclic,replace(a;dependencies=("V",)),r)
        @test_throws ArgumentError register(t0,replace(a;revision=2),r)
        @test_throws ArgumentError replay(t0,wire(replace(a;carrier="tampered")),r)
        @test_throws ArgumentError replay(t0,wire(replace(a;parameters="changed")),r)
        # Collision attack with exact current parent and an already visible ID.
        collision=State(t0.id,t0.foundation,(),(a.carrier,),t0.dependencies)
        @test_throws ArgumentError register(collision,a,r)
        before=(t0.id,t0.carriers,t0.dependencies)
        @test_throws ArgumentError register(t0,a,Registry((c,),()))
        @test (t0.id,t0.carriers,t0.dependencies) == before # P-N12
        @test_throws ArgumentError replay(t0,wire(replace(a;foundation="unknown")),r)
        @test_throws ArgumentError replay(t0,wire(a)*"is_core = true\n",r)
        @test_throws ArgumentError replay(other,wire(a),r)
        @test_throws ArgumentError consume(t0,t1,a.carrier)
        @test_throws ArgumentError consume(alternate,t1,a.carrier)
        @test_throws ArgumentError register(t0,replace(a;provenance=:ASSUMED_CARRIER),r)
        @test_throws ArgumentError register(t0,replace(a;provenance=:LOCAL_WITNESS_CARRIER),r)
        @test acyclic(t2.dependencies)
    end
end
end
if abspath(PROGRAM_FILE) == @__FILE__
    CarrierProtocolPrototype.tests()
end
