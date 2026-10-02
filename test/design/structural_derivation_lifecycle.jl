# Design-only model. No SetSemantics methods are added or replaced.
module StructuralDerivationDesign
using SetSemantics, Test
const S = SetSemantics

struct Env
    facts::Tuple
    nominal::Tuple  # actual enclosing traversal identities, never inferred from facts
    bound::Tuple    # de Bruijn domains, nearest first
end
Env(ctx::FormationContext=FormationContext(); nominal=(), bound=()) =
    Env(ctx.facts, nominal, bound)
struct MissingPremise <: Exception
    fact::MembershipFormula
end
struct ScopeFailure <: Exception end

function validate(t::FormalTerm, e::Env)
    if t isa S._SurfaceVariableTerm
        any(id -> id === t.identity, e.nominal) || throw(ScopeFailure())
    elseif t isa BoundVariableTerm
        t.index < length(e.bound) || throw(ScopeFailure())
    elseif t isa MapApplicationTerm
        sig = S._formal_map_signature(t.map)
        validate(t.map, e)
        validate(t.argument, e)  # must happen even if e asserts the outer conclusion
        @assert t.qualification == membership_formula(t.argument, sig.domain)
        @assert formal_kind(t.argument) === sig.argument_kind
        member_validated(t.argument,sig.domain,e) || throw(MissingPremise(t.qualification))
    elseif t isa PairTerm
        validate(t.product, e)
        validate(t.first, e); validate(t.second, e)
        @assert t.first_qualification == membership_formula(t.first,t.product.left_set)
        @assert t.second_qualification == membership_formula(t.second,t.product.right_set)
        member_validated(t.first,t.product.left_set,e) || throw(MissingPremise(t.first_qualification))
        member_validated(t.second,t.product.right_set,e) || throw(MissingPremise(t.second_qualification))
    elseif t isa FormalMapSymbol
        S._formal_map_signature(t)
        validate(t.source_set,e); validate(t.actual_domain,e); validate(t.target_set,e)
    elseif t isa ProductSetTerm
        S._require_formation_domain(t)
        validate(t.left_set,e); validate(t.right_set,e)
    elseif t isa S.EmptySetTerm
        validate(t.ambient,e)
    elseif !(t isa Union{ParameterTerm,DeclaredConstantTerm})
        throw(ArgumentError("unsupported model node"))
    end
    nothing
end

# Called only after validating the term. Membership lookup never validates an
# outer term by consulting its own conclusion; recursive calls use strict children.
function member_validated(t, domain, e)
    expected = membership_formula(t,domain)
    expected in e.facts && return true
    if t isa MapApplicationTerm
        return domain == t.map.target_set
    elseif t isa PairTerm
        return domain == t.product
    elseif t isa S._SurfaceVariableTerm
        return domain == t.binder_domain && any(id -> id === t.identity,e.nominal)
    elseif t isa BoundVariableTerm
        return domain == e.bound[t.index+1]
    end
    false
end
function need(t, domain, e)
    validate(t,e)
    member_validated(t,domain,e) || throw(MissingPremise(membership_formula(t,domain)))
    nothing
end
function derive(t,e)
    validate(t,e)
    t isa MapApplicationTerm && return (membership_formula(t,t.map.target_set),)
    t isa PairTerm && return (membership_formula(t,t.product),)
    ()
end
function empty_consume(t,domain,e)
    need(t,domain,e)
    BottomFormula()
end
function family_consume(family,index,e)
    # Prototype deliberately restricted to a real constant-body family.
    @assert family.body isa S.EmptySetTerm
    domain = S._semantic_domain(family.index_set,family.index_kind).formation_domain
    need(index,domain,e)
    family.body
end
accepts(thunk) = try thunk(); true catch err
    err isa Union{MissingPremise,ScopeFailure} || rethrow()
    false
end

# B: certificate is an explicit conditional judgment envelope. Stored premises
# explain its conditions; they are not automatically injected into a consumer.
struct JudgmentEnvelope
    syntax::FormalTerm
    assumptions::Tuple
end
struct Provisional
    syntax::FormalTerm
end
certify(t,e) = (validate(t,e); JudgmentEnvelope(t,e.facts))
use_b(j::JudgmentEnvelope,e) = (validate(j.syntax,e); j.syntax)
transform_b(j,target,replacement) = Provisional(substitute_term(j.syntax,target,replacement))
recertify(p::Provisional,e) = certify(p.syntax,e)
Base.copy(j::JudgmentEnvelope) = j
Base.deepcopy_internal(j::JudgmentEnvelope,::IdDict) = j

# C: a separate record stores a rule tree, not a syntax-address registry.
struct Derivation
    syntax::FormalTerm
    rule::Symbol
    assumptions::Tuple
    premises::Tuple
end
function record(t,e)
    validate(t,e)
    if t isa MapApplicationTerm
        return Derivation(t,:application,e.facts,(record(t.argument,e),))
    elseif t isa PairTerm
        return Derivation(t,:pair,e.facts,(record(t.first,e),record(t.second,e)))
    end
    Derivation(t,:environment,e.facts,())
end
function use_c(t,d,e)
    t == d.syntax || throw(ArgumentError("derivation concerns different syntax"))
    rebuilt = record(t,e)
    rebuilt.rule == d.rule || throw(ArgumentError("rule mismatch"))
    t
end

function wire(t)
    io=IOBuffer(); S._wformal(io,t); take!(io)
end
function unwire(bytes)
    reader=S._reader(bytes,S.ReplayLimits())
    t=S._rterm(reader,0)
    @assert reader.position == length(bytes)+1
    t
end

function fixtures()
    D=DeclaredConstantTerm("design.D",SetKind)
    T=DeclaredConstantTerm("design.T",SetKind)
    U=DeclaredConstantTerm("design.U",SetKind)
    E=DeclaredConstantTerm("design.E",SetKind)
    p=ParameterTerm("design.p",ObjectKind); q=ParameterTerm("design.q",ObjectKind)
    f=formal_total_map("design.f",D,T); g=formal_total_map("design.g",T,U)
    h=formal_total_map("design.h",E,E)
    ctx=FormationContext(membership_formula(p,D),membership_formula(q,E))
    env=Env(ctx); absent=Env(); wrong=Env(FormationContext(membership_formula(p,E)))
    good=apply_term(f,p;context=ctx)
    captured=Ref{Any}(); source=Ref{Any}()
    forall_in(D;name=:same) do a,c
        captured[]=a; source[]=apply_term(f,a;context=c); BottomFormula()
    end
    bad=substitute_term(source[],captured[],p)
    fixed=apply_term(h,q;context=ctx)
    nested=apply_term(g,bad;context=ctx)
    product=product_set(T,E)
    pair=pair_term(product,bad,fixed;context=ctx)
    family=set_family(T,U) do _,_; empty_set(U); end
    (;D,T,U,E,p,q,f,g,h,ctx,env,absent,wrong,good,bad,captured=captured[],source=source[],fixed,nested,product,pair,family)
end

function run()
    x=fixtures()
    (;D,T,U,E,p,q,f,g,ctx,env,absent,wrong,good,bad,source,captured,nested,pair,product,family)=x
    @testset "contract audit (unchanged production observations)" begin
        @test all(name -> name in names(S),(:FormationContext,:formation_context,:MapApplicationTerm,:PairTerm))
        @test fieldnames(MapApplicationTerm)==(:map,:argument,:qualification,:kind)
        @test fieldnames(PairTerm)==(:product,:first,:second,:first_qualification,:second_qualification,:kind)
        @test good==bad
        @test hash(good)==hash(bad)
        @test semantic_digest(good)==semantic_digest(bad)
        @test is_portable(bad)
        @test isempty(formation_context(p).facts)
        @test_throws MethodError MapApplicationTerm(f,p,membership_formula(p,D))
        @test_throws ArgumentError canonicalize(good)
        @test canonicalize(good;context=ctx)==good
        @test formation_context(good).facts==(membership_formula(good,T),)
        @test set_membership_formula(bad,empty_set(T))==BottomFormula() # characterization, NOT desired contract
        @test unwire(wire(bad))==bad
        @test unwire(wire(pair))==pair
    end
    @testset "candidate A" begin
        @test derive(good,env)==(membership_formula(good,T),)
        @test_throws MissingPremise derive(bad,absent)
        @test_throws MissingPremise derive(bad,wrong)
        @test derive(nested,env)==(membership_formula(nested,U),)
        @test_throws MissingPremise derive(nested,absent)
        @test derive(pair,env)==(membership_formula(pair,product),)
        @test_throws MissingPremise derive(pair,Env(FormationContext(membership_formula(q,E))))
        @test family_consume(family,bad,env)==empty_set(U)
        @test_throws MissingPremise family_consume(family,bad,absent)
        @test empty_consume(bad,T,env)==BottomFormula()
        @test_throws MissingPremise empty_consume(bad,T,absent)
        @test_throws MissingPremise derive(good,absent) # context was discarded
        @test_throws MissingPremise derive(unwire(wire(good)),absent)
        @test derive(unwire(wire(good)),env)==derive(good,env)
        @test_throws MissingPremise derive(bad,Env(FormationContext(membership_formula(bad,T))))
        forall_in(D) do a,c
            t=apply_term(f,a;context=c)
            live=Env(c;nominal=(a.identity,))
            @test derive(t,live)==(membership_formula(t,T),)
            @test_throws ScopeFailure derive(t,Env(c))
            lowered=S._canonicalize_term(t,(a.identity,),c)
            @test derive(lowered,Env(;bound=(D,)))==(membership_formula(lowered,T),)
            @test_throws ScopeFailure derive(lowered,absent)
            shifted=shift_bound_variables(lowered,1)
            @test derive(shifted,Env(;bound=(E,D)))==(membership_formula(shifted,T),)
            @test_throws MissingPremise derive(shifted,Env(;bound=(D,E)))
            BottomFormula()
        end
    end
    @testset "candidate B" begin
        j=certify(good,env)
        @test j.syntax==bad
        @test j.assumptions==ctx.facts
        @test transform_b(j,p,q) isa Provisional
        @test_throws MissingPremise recertify(transform_b(j,p,q),env)
        @test recertify(Provisional(bad),env).syntax==good
        @test copy(j)===j
        @test deepcopy(j)===j
        @test use_b(j,env)==good
        @test_throws MissingPremise use_b(j,absent)
        @test_throws ScopeFailure use_b(certify(source,Env(FormationContext(membership_formula(captured,D));nominal=(captured.identity,))),absent)
        @test unwire(wire(j.syntax))==bad # wire has no envelope/certificate
        @test_throws MissingPremise derive(unwire(wire(j.syntax)),absent)
        @test use_b(certify(nested,env),env)==nested
        bound=S._make_map_application(f,BoundVariableTerm(0,ObjectKind),membership_formula(BoundVariableTerm(0,ObjectKind),D))
        b=certify(bound,Env(;bound=(D,)))
        shifted=shift_bound_variables(b.syntax,1)
        @test use_b(certify(shifted,Env(;bound=(E,D))),Env(;bound=(E,D)))==shifted
        @test_throws ScopeFailure use_b(b,absent)
    end
    @testset "candidate C" begin
        d=record(good,env)
        @test good==bad
        @test d.rule===:application
        @test_throws MissingPremise record(bad,absent)
        @test record(nested,env).premises[1].rule===:application
        @test_throws MissingPremise record(substitute_term(good,p,q),env)
        @test use_c(bad,record(bad,env),env)==good
        @test_throws MissingPremise use_c(bad,d,absent)
        @test unwire(wire(d.syntax))==bad
        @test empty_consume(use_c(bad,d,env),T,env)==BottomFormula()
    end
    @testset "shared adversarial matrix" begin
        cases=((good,T,env,true),(bad,T,absent,false),(bad,T,wrong,false),
            (nested,U,env,true),(nested,U,absent,false),(pair,product,env,true),
            (pair,product,Env(FormationContext(membership_formula(p,D))),false),
            (unwire(wire(bad)),T,absent,false),(unwire(wire(bad)),T,env,true),
            (substitute_parameter(good,p,q),T,env,false),
            (deepcopy(good),T,env,true),(Ref(bad)[],T,absent,false),
            ([bad][1],T,env,true),(Dict(:x=>bad)[:x],T,absent,false),
            ((bad,)[1],T,absent,false))
        for (t,dom,e,expected) in cases
            # Oracle is the explicit ground-premise truth table above, not a
            # production formation_context result. B/C reuse A's rule evaluator.
            @test accepts(()->empty_consume(t,dom,e))==expected
            @test accepts(()->empty_consume(use_b(certify(t,e),e),dom,e))==expected
            @test accepts(()->empty_consume(use_c(t,record(t,e),e),dom,e))==expected
        end
        for consume in ((t,e)->t, (t,e)->use_b(certify(t,e),e), (t,e)->use_c(t,record(t,e),e))
        for name in (:same,:different)
            forall_in(D;name) do a,c
                e=Env(c;nominal=(a.identity,))
                @test !accepts(()->derive(consume(source,e),e)) # same name cannot import old identity
                @test accepts(()->derive(consume(substitute_term(source,captured,a),e),e))
                BottomFormula()
            end
        end
        forall_in(E;name=:same) do a,c
            e=Env(c;nominal=(a.identity,))
            @test !accepts(()->derive(consume(substitute_term(source,captured,a),e),e))
            @test !accepts(()->derive(consume(source,Env(FormationContext(membership_formula(captured,D)))),e))
            BottomFormula()
        end
        @test accepts(()->family_consume(family,consume(bad,env),env))
        @test !accepts(()->family_consume(family,consume(bad,absent),absent))
        end
        # Failure does not publish a partial result or mutate the immutable env.
        result=Ref{Any}(:unchanged)
        @test_throws MissingPremise (result[]=empty_consume(pair,product,wrong))
        @test result[]===:unchanged
        @test wrong.facts==(membership_formula(p,E),)
        bound=S._make_map_application(f,BoundVariableTerm(0,ObjectKind),membership_formula(BoundVariableTerm(0,ObjectKind),D))
        @test_throws MissingPremise derive(substitute_bound(bound,p),absent)
        @test derive(substitute_bound(bound,p),env)==derive(good,env)
        quantifier=S._make_forall_in(D,ObjectKind,membership_formula(bound,T))
        instantiated=instantiate_bound(quantifier,p).element
        @test instantiated==good
        @test_throws MissingPremise derive(instantiated,absent)
        @test derive(instantiated,env)==derive(good,env)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    if !isempty(ARGS) && ARGS[1]=="--fresh"
        t=unwire(read(ARGS[2])); x=fixtures()
        @testset "fresh process syntax has no hidden authority" begin
            @test t==x.good
            @test_throws MissingPremise derive(t,x.absent)
            @test derive(t,x.env)==(membership_formula(t,x.T),)
        end
    else
        run()
        !isempty(ARGS) && write(ARGS[1],wire(fixtures().good))
    end
end
end # module
