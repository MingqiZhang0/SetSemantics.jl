# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
# Abstract assumed schema, not a kernel proof or implementation of Replacement.
# No protocol state or consumer syntax imported by this foundation model.
module FunctionalSupportPrototype
using Test, SHA, TOML

struct Capability
    foundation::String
    id::String
    revision::Int
    assumption::Symbol
    requirements::Tuple
end
struct FamilyInput
    parent::String
    index::String
    family::String
    parameters::String
    equality::String
    mode::Symbol
end
struct FunctionEvidence
    parent::String
    index::String
    family::String
    equality::String
    class::Symbol # definitional term uniqueness or explicit formula uniqueness
end
struct Authorization
    foundation::String
    capability::String
    revision::Int
    parent::String
    dependencies::Tuple
    parameters::String
    assumption::Symbol
    contract::Symbol
    family::String
    index::String
    equality::String
end
capability(f="foundation.A")=Capability(f,"functional-family-support",1,
    :FOUNDATION_AXIOM,())
function support(foundation,c::Capability,catalog::Tuple,input::FamilyInput,
        evidence::FunctionEvidence)
    c.foundation==foundation || throw(ArgumentError("foreign foundation"))
    any(x -> (x.foundation,x.id,x.revision,x.assumption,x.requirements)==
        (c.foundation,c.id,c.revision,c.assumption,c.requirements),catalog) ||
        throw(ArgumentError("unselected capability"))
    c.id=="functional-family-support" && c.revision==1 &&
        c.assumption===:FOUNDATION_AXIOM && isempty(c.requirements) ||
        throw(ArgumentError("unsupported schema / logic profile"))
    isempty(input.index) && throw(ArgumentError("explicit index domain required"))
    isempty(input.equality) && throw(ArgumentError("equality interpretation required"))
    input.mode===:functional || throw(ArgumentError("relation is not functional family"))
    input.family==bytes2hex(sha256(input.parameters)) ||
        throw(ArgumentError("family data mismatch"))
    (evidence.parent,evidence.index,evidence.family,evidence.equality)==
        (input.parent,input.index,input.family,input.equality) ||
        throw(ArgumentError("foreign functionality evidence"))
    evidence.class in (:DEFINITIONAL,:FORMULA_UNIQUENESS_ASSUMED) ||
        throw(ArgumentError("missing functionality interpretation"))
    # Contract is universal coverage, no minimality or exact-union promise.
    Authorization(foundation,c.id,c.revision,input.parent,(input.index,input.family),
        input.parameters,:FOUNDATION_AXIOM,:COVERAGE_ONLY,input.family,input.index,input.equality)
end
support(args...)=throw(ArgumentError("typed capability / functionality required"))
function wire(a::Authorization)
    io=IOBuffer();TOML.print(io,Dict("foundation"=>a.foundation,
        "capability"=>a.capability,"revision"=>a.revision,"parent"=>a.parent,
        "dependencies"=>collect(a.dependencies),"parameters"=>a.parameters,
        "assumption"=>string(a.assumption),"contract"=>string(a.contract),
        "family"=>a.family,"index"=>a.index,"equality"=>a.equality);sorted=true)
    String(take!(io))
end
function replay(bytes,foundation,catalog,input,evidence)
    expected=support(foundation,capability(foundation),catalog,input,evidence)
    TOML.parse(bytes)==TOML.parse(wire(expected)) ||
        throw(ArgumentError("tampered capability provenance"))
    expected
end
function claim(a::Authorization,principle::Symbol)
    principle===:COVERAGE_ONLY || throw(ArgumentError("capability does not imply this principle"))
    a.contract===principle
end
function tests()
    @testset "3B0-F functional foundation support" begin
        c=capability();catalog=(c,)
        parameters="canonical family f(i)"
        input=FamilyInput("T0","I",bytes2hex(sha256(parameters)),parameters,
            "extensional.set-equality",:functional)
        e=FunctionEvidence(input.parent,input.index,input.family,input.equality,:DEFINITIONAL)
        a=support(c.foundation,c,catalog,input,e)
        @test a isa Authorization # F-01
        @test a.index=="I" # F-02
        @test claim(a,:COVERAGE_ONLY) # F-03
        @test !(:Choice in c.requirements) # F-04
        @test !(:ExcludedMiddle in c.requirements) # F-05
        @test a.foundation==c.foundation # F-06
        @test replay(wire(a),c.foundation,catalog,input,e).assumption===:FOUNDATION_AXIOM # F-07
        @test_throws ArgumentError support(c.foundation,c,(),input,e) # F-08: weaker foundation
        rel=FamilyInput(input.parent,input.index,input.family,parameters,input.equality,:relation)
        @test_throws ArgumentError support(c.foundation,c,catalog,rel,e) # F-N01
        @test_throws ArgumentError support(c.foundation,c,catalog,input,nothing) # F-N02
        @test_throws ArgumentError support(c.foundation,"functional-support"=>true,catalog,input,e)
        @test_throws ArgumentError support("foundation.B",c,catalog,input,e)
        @test_throws ArgumentError replay(replace(wire(a),"FOUNDATION_AXIOM"=>"KernelChecked"),
            c.foundation,catalog,input,e)
        @test_throws ArgumentError claim(a,:Choice)
        @test_throws ArgumentError claim(a,:StrongCollection)
        @test_throws ArgumentError claim(a,:EXACT_UNION)
        absent=FamilyInput(input.parent,"",input.family,parameters,input.equality,:functional)
        @test_throws ArgumentError support(c.foundation,c,catalog,absent,e)
        @test_throws ArgumentError support(c.foundation,c,catalog,input,
            FunctionEvidence("foreign",input.index,input.family,input.equality,:DEFINITIONAL))
        @test_throws ArgumentError support(c.foundation,c,catalog,input,
            FunctionEvidence(input.parent,input.index,input.family,input.equality,:KernelChecked))
        stronger=Capability(c.foundation,c.id,1,:FOUNDATION_AXIOM,(:ExcludedMiddle,))
        @test_throws ArgumentError support(c.foundation,stronger,(stronger,),input,e)
        # Independent finite semantics: oversize coverage suffices; one witness
        # per index does not collect all relational alternatives.
        fibers=Dict(1=>Set((2,3)),2=>Set((4,)))
        cover=Set((2,3,4,99))
        exact=Set((2,3,4))
        @test all(s -> issubset(s,cover),values(fibers))
        @test cover != exact
        alternatives=Dict(1=>Set((2,7)))
        witnesses=Set((2,))
        @test all(i -> any(x -> x in alternatives[i],witnesses),keys(alternatives))
        @test all(x -> any(i -> x in alternatives[i],keys(alternatives)),witnesses)
        @test !issubset(alternatives[1],witnesses)
        functional=Dict(1=>Set((2,)),2=>Set((4,)))
        collected=Set((2,4))
        @test all(v -> issubset(v,collected),values(functional))
        # Generality controls: singleton fibers for image, ordinary support,
        # tagged singleton fibers for projection/image. Pairing/tagging would
        # be explicit additional mathematical premises outside this contract.
        image_fibers=(Set((5,)),Set((8,)))
        @test all(v -> issubset(v,Set((5,8))),image_fibers)
        tagged=(Set(((1,2),)),Set(((2,4),)))
        @test all(v -> issubset(v,Set(((1,2),(2,4)))),tagged)
        @test issubset(Set((2,4)),cover)
    end
end
end
if abspath(PROGRAM_FILE)==@__FILE__; FunctionalSupportPrototype.tests() end
