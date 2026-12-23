# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
# Separate schema AST, not a FormalTerm subtype. It grants no formation rights.
module FamilyRepresentationPrototype
using Test, SHA, TOML

struct Binder
    identity::String
    name::String
    kind::Symbol
end
struct Expr
    tag::Symbol
    kind::Symbol
    value::String
    children::Tuple
end
struct Description
    parent::String
    index::String
    index_kind::Symbol
    body::Expr # canonical de Bruijn body, one implicit index binder
    equality::String # explicit foundation interpretation; not syntactic equality
end
constant(id;kind=:SetKind)=Expr(:constant,kind,id,())
variable(b::Binder)=Expr(:surface,b.kind,b.identity,())
apply_set(id,x)=Expr(:set_application,:SetKind,id,(x,))
function lower(e::Expr,scope::Tuple,allowed::Tuple)
    if e.tag === :surface
        position=findfirst(b -> b.identity == e.value,scope)
        position === nothing && throw(ArgumentError("escaped binder"))
        scope[position].kind === e.kind || throw(ArgumentError("binder kind"))
        return Expr(:bound,e.kind,string(position-1),())
    elseif e.tag === :bound
        n=tryparse(Int,e.value)
        n !== nothing && 0 <= n < length(scope) && scope[n+1].kind === e.kind ||
            throw(ArgumentError("wrong bound index/kind"))
        return e
    elseif e.tag === :constant
        e.value in allowed || throw(ArgumentError("foreign/unqualified parameter"))
        isempty(e.children) || throw(ArgumentError("constant children"))
    elseif e.tag === :set_application
        # Signature is part of the closed input manifest, with SetKind result
        # and index-kind argument. No codomain set is presumed by this AST.
        ("function:"*e.value) in allowed || throw(ArgumentError("unknown function"))
        e.kind === :SetKind && length(e.children)==1 || throw(ArgumentError("signature"))
        e.children[1].kind === scope[1].kind || throw(ArgumentError("argument kind"))
    elseif e.tag === :set_union
        e.kind === :SetKind && length(e.children)==2 &&
            all(c -> c.kind === :SetKind,e.children) || throw(ArgumentError("union kind"))
    else
        throw(ArgumentError("unsupported schema node"))
    end
    Expr(e.tag,e.kind,e.value,Tuple(lower(c,scope,allowed) for c in e.children))
end
function family(parent,index,binder::Binder,body::Expr,allowed;
        equality="foundation.set-equality.v1",target=nothing,universe=false)
    index in allowed || throw(ArgumentError("explicit index carrier required"))
    target === nothing || throw(ArgumentError("future range target is circular"))
    universe && throw(ArgumentError("SOURCE_STRENGTHENING universe assumption"))
    body.kind === :SetKind || throw(ArgumentError("ObjectKind family body"))
    isempty(equality) && throw(ArgumentError("equality interpretation required"))
    Description(parent,index,binder.kind,lower(body,(binder,),Tuple(allowed)),equality)
end
encode_expr(e)=Dict("tag"=>string(e.tag),"kind"=>string(e.kind),"value"=>e.value,
    "children"=>[encode_expr(c) for c in e.children])
function decode_expr(d)
    Set(keys(d)) == Set(("tag","kind","value","children")) ||
        throw(ArgumentError("unknown expression fields"))
    Expr(Symbol(d["tag"]),Symbol(d["kind"]),d["value"],
        Tuple(decode_expr(c) for c in d["children"]))
end
function wire(f::Description)
    d=Dict("parent"=>f.parent,"index"=>f.index,"index_kind"=>string(f.index_kind),
        "equality"=>f.equality,"body"=>encode_expr(f.body))
    io=IOBuffer();TOML.print(io,d;sorted=true);String(take!(io))
end
identity(f::Description)=bytes2hex(sha256(wire(f)))
function replay(bytes,parent,allowed)
    d=TOML.parse(bytes)
    Set(keys(d))==Set(("parent","index","index_kind","equality","body")) ||
        throw(ArgumentError("unknown family fields"))
    d["parent"] == parent || throw(ArgumentError("foreign family theory"))
    b=Binder("replay.index","i",Symbol(d["index_kind"]))
    family(parent,d["index"],b,decode_expr(d["body"]),allowed;equality=d["equality"])
end
is_carrier(::Description)=false
formation_domain(::Description)=throw(ArgumentError("family syntax is not carrier authority"))
function tests()
    @testset "3B0-R range independent family" begin
        allowed=("I","A","B","function:f")
        i=Binder("binder.1","same",:ObjectKind)
        j=Binder("binder.2","same",:ObjectKind)
        f=family("T0","I",i,constant("A"),allowed)
        @test f.body == constant("A") # R-01
        dependent=family("T0","I",i,apply_set("f",variable(i)),allowed)
        @test dependent.body.tag === :set_application # R-02
        # Independent hand-built oracle for binder depth; no helper comparison.
        expected=Expr(:set_application,:SetKind,"f",(Expr(:bound,:ObjectKind,"0",()),))
        @test encode_expr(dependent.body) == encode_expr(expected)
        nested=family("T0","I",i,Expr(:set_union,:SetKind,"",
            (apply_set("f",variable(i)),constant("B"))),allowed)
        @test nested.body.children[1].children[1].value == "0" # R-03
        @test dependent.body.children[1].tag === :bound # R-04
        @test i.identity != j.identity && i.name == j.name # R-05
        @test_throws ArgumentError family("T0","I",j,apply_set("f",variable(i)),allowed)
        alpha=family("T0","I",j,apply_set("f",variable(j)),allowed)
        @test identity(alpha)==identity(dependent)
        rebuilt=replay(wire(nested),"T0",allowed)
        @test wire(rebuilt)==wire(nested) # R-06
        # The interface is plain canonical data; foundation-neutral.
        input=(parent=f.parent,index=f.index,family=identity(f),
            functional=true,equality=f.equality,parameters=wire(f))
        @test input.index=="I" && input.family==identity(f) # R-07
        @test !hasfield(Description,:target) && !hasfield(Description,:ambient) # R-08
        @test_throws ArgumentError family("T0","I",i,constant("A"),allowed;target="range(f)")
        @test_throws ArgumentError family("T0","I",i,constant("A"),allowed;universe=true)
        @test_throws ArgumentError family("T0","I",i,constant("A";kind=:ObjectKind),allowed)
        @test_throws ArgumentError family("T0","I",i,variable(j),allowed)
        @test_throws ArgumentError family("T0","I",i,constant("foreign.A"),allowed)
        @test_throws ArgumentError replay(wire(f),"foreign.T0",allowed)
        @test !is_carrier(f)
        @test_throws ArgumentError formation_domain(f)
        @test_throws ArgumentError family("T0","I",i,constant("Sets"),allowed)
        @test_throws ArgumentError family("T0","I",i,Expr(:bound,:SetKind,"7",()),allowed)
        @test_throws ArgumentError family("T0","I",i,Expr(:unknown,:SetKind,"",()),allowed)
        @test_throws ArgumentError family("T0","I",i,constant("A"),allowed;equality="")
        @test_throws ArgumentError replay(wire(f)*"is_core=true\n","T0",allowed)
    end
end
end
if abspath(PROGRAM_FILE)==@__FILE__; FamilyRepresentationPrototype.tests() end
