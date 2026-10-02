# Independent observations of unrepaired behavior; not a passing repair regression.
# RETURN means a call returned, not that KernelCheckResult accepted a proof.
using SetSemantics, Test
function observe(label, thunk)
    try
        result = thunk()
        println(label, " => RETURN ", typeof(result), " | ", result)
        return result
    catch error
        println(label, " => THROW ", typeof(error), " | ", sprint(showerror,error))
        return error
    end
end
D = DeclaredConstantTerm("b13.D", SetKind)
T = DeclaredConstantTerm("b13.T", SetKind)
U = DeclaredConstantTerm("b13.U", SetKind)
E = DeclaredConstantTerm("b13.E", SetKind)
p = ParameterTerm("b13.p", ObjectKind)
q = ParameterTerm("b13.q", ObjectKind)
f = formal_total_map("b13.f",D,T)
g = formal_total_map("b13.g",T,U)
h = formal_total_map("b13.h",E,E)
qfact = membership_formula(q,E)
fixed = apply_term(h,q;context=FormationContext(qfact))
product = product_set(D,E)
saved=Ref{Any}(); captured=Ref{Any}(); nested=Ref{Any}(); paired=Ref{Any}()
forall_in(D;name=:same) do a,ctx
    captured[]=a
    saved[]=apply_term(f,a;context=ctx)
    nested[]=apply_term(g,saved[];context=ctx)
    paired[]=pair_term(product,a,fixed;context=ctx)
    println("source binder authority = ",ctx.facts)
    BottomFormula()
end
bad=substitute_term(saved[],captured[],p)
badpair=substitute_term(paired[],captured[],p)
badnested=substitute_term(nested[],captured[],p)
println("p kind/fields/facts = ",formal_kind(p)," / ",fieldnames(typeof(p))," / ",formation_context(p).facts)
println("bad kind/portable/argument/map/source/target/qualification/facts = ",formal_kind(bad)," / ",is_portable(bad)," / ",bad.argument," / ",bad.map," / ",bad.map.source_set," / ",bad.map.target_set," / ",bad.qualification," / ",formation_context(bad).facts)
observe("raw parameter empty",()->set_membership_formula(p,empty_set(D)))
observe("bad map canonical",()->canonicalize(bad))
result=observe("bad map empty",()->set_membership_formula(bad,empty_set(T)))
observe("erased canonical",()->canonicalize(result))
observe("erased digest",()->semantic_digest(result))
println("erased portable = ",is_portable(result))
println("pair first/second/qualifications/product/facts = ",badpair.first," / ",badpair.second," / ",badpair.first_qualification," / ",badpair.second_qualification," / ",badpair.product," / ",formation_context(badpair).facts)
observe("fixed component canonical with own context",()->canonicalize(fixed;context=FormationContext(qfact)))
observe("bad pair canonical with ONLY fixed context",()->canonicalize(badpair;context=FormationContext(qfact)))
observe("bad pair empty",()->set_membership_formula(badpair,empty_set(product)))
observe("bad nested canonical",()->canonicalize(badnested))
observe("bad nested empty",()->set_membership_formula(badnested,empty_set(U)))
observe("new outer map on bad child",()->apply_term(g,bad))
pt=product_set(T,E)
chain=observe("new pair on bad child",()->pair_term(pt,bad,fixed))
observe("new pair chain empty",()->set_membership_formula(chain,empty_set(pt)))
family=set_family(T,U) do _,_
    empty_set(U)
end
observe("bad index constant family",()->family_value(family,bad))
single=observe("bad singleton",()->singleton_set(T,bad))
observe("bad singleton canonical",()->canonicalize(single))
observe("bad singleton empty consumer",()->set_membership_formula(bad,empty_set(T)))
finite=observe("bad finite",()->finite_set(T,bad,bad))
observe("bad finite canonical",()->canonicalize(finite))
req=membership_formula(p,D)
good=apply_term(f,p;context=FormationContext(req))
println("good == bad / same fields = ",good==bad," / ",all(getfield(good,n)==getfield(bad,n) for n in fieldnames(typeof(good))))
observe("good no-context canonical",()->canonicalize(good))
observe("good with-context canonical",()->canonicalize(good;context=FormationContext(req)))
observe("good no-context empty",()->set_membership_formula(good,empty_set(T)))
observe("bad valid-context empty",()->set_membership_formula(bad,empty_set(T);context=FormationContext(req)))
observe("bad wrong-domain empty",()->set_membership_formula(bad,empty_set(T);context=FormationContext(membership_formula(p,E))))
observe("active binder positive",()->forall_in(D) do a,ctx
    set_membership_formula(apply_term(f,a;context=ctx),empty_set(T))
end)
observe("same-name old captured empty",()->forall_in(D;name=:same) do a,ctx
    println("binder identities distinct = ",a.identity !== captured[].identity)
    set_membership_formula(saved[],empty_set(T);context=ctx)
end)
observe("wrong-domain active replacement empty",()->forall_in(E;name=:same) do a,ctx
    stale=substitute_term(saved[],captured[],a)
    set_membership_formula(stale,empty_set(T);context=ctx)
end)
observe("Bottom certificate without hypotheses",()->check_certificate(ProofCertificate((HypothesisNode(1),),1);goal=result))
identity=ProofCertificate((HypothesisNode(1),ImplicationIntroNode(result,1)),2)
observe("erased identity checked proof",()->check_certificate(identity;goal=implies_formula(result,result)))# Additional consumption and authority controls, not repair qualification.
println("runtime formation_context methods = ",methods(formation_context))
println("bad map portability enum = ",portability(bad))
observe("bad syntactic digest",()->semantic_digest(bad))
goodpair=pair_term(product,p,fixed;context=FormationContext(req))
println("goodpair == badpair = ",goodpair==badpair)
observe("legitimate pair no-context empty",()->set_membership_formula(goodpair,empty_set(product)))
foreign=forall_in(D;name=:same) do a,ctx
    set_membership_formula(saved[],empty_set(T);context=ctx)
end
observe("same-name foreign canonical",()->canonicalize(foreign))
wrong=forall_in(E;name=:same) do a,ctx
    stale=substitute_term(saved[],captured[],a)
    set_membership_formula(stale,empty_set(T);context=ctx)
end
observe("wrong-domain erased canonical",()->canonicalize(wrong))
atom=membership_formula(bad,T)
println("raw invalid target kernel accepted = ",proof_accepted(check_certificate(
    ProofCertificate((HypothesisNode(1),),1);context=ProofContext((atom,)),goal=atom)))
root=TheorySnapshot()
println("root digest before = ",theory_digest(root))
observe("Bottom checked proof no premises",()->checked_proof(root,result,(),ProofCertificate((HypothesisNode(1),),1)))
target=implies_formula(result,result)
proof=checked_proof(root,target,(),identity)
println("tautology checked proof portable = ",is_portable(proof))
branch,theorem=declare_theorem(root,"b13.identity","Identity of erased Bottom",target,proof)
println("tautology theorem statement = ",statement(theorem))
bytes=encode_bundle(TheoryBundle(branch))
replayed=replay_bundle(bytes)
println("bundle replay byte equality = ",encode_bundle(replayed)==bytes)
println("root digest after = ",theory_digest(root))
if !isempty(ARGS)
    write(ARGS[1],bytes)
end

println("good/bad syntax digest equal = ",semantic_digest(good)==semantic_digest(bad))
observe("legitimate pair canonical with both prerequisite contexts",()->canonicalize(goodpair;context=FormationContext(req,qfact)))
observe("bad pair canonical with restored prerequisites",()->canonicalize(badpair;context=FormationContext(req,qfact)))
observe("wrong-kind substitute",()->substitute_term(saved[],captured[],ParameterTerm("b13.wrong-kind",SetKind)))
partial=formal_map("b13.partial",E,D,T)
observe("partial source-only apply",()->apply_term(partial,p;context=FormationContext(membership_formula(p,E))))
observe("escaped original map canonical",()->canonicalize(saved[]))
println("map / pair struct fields = ",fieldnames(MapApplicationTerm)," / ",fieldnames(PairTerm))