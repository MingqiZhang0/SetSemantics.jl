include("../../equality_transport.jl")

@testset "PC-002 kernel admission classical provenance and fresh replay" begin
    f=relation_fixture()
    a,b,c=(ParameterTerm("PC002.proof.$s",ObjectKind) for s in ("a","b","c"))
    inner=substitute_bound(f.conclusion.body,a)
    point=substitute_bound(inner.body,b)
    composite,sab=point.left.antecedent,point.left.consequent
    ctx=FormationContext((membership_formula(t,f.I) for t in (a,b,c))...)
    rab=relation_holds_formula(f.R,a,b;context=ctx)
    em=OrFormula(rab,not_formula(rab))
    @test !proof_accepted(check_certificate(ProofCertificate((HypothesisNode(1),),1);
        context=ProofContext((ctx.facts...,)),goal=em))
    # Minimal proposition-specific premise; both cases use existing Or rules.
    local_em=ProofCertificate((HypothesisNode(4),HypothesisNode(5),HypothesisNode(5),
        OrIntroLeftNode(2,em.right),OrIntroRightNode(em.left,3),OrElimNode(1,4,5)),6)
    @test proof_accepted(check_certificate(local_em;
        context=ProofContext((ctx.facts...,em)),goal=em))
    # Universal closure is needed for arbitrary a,b; this is neither a decision
    # procedure nor a global schema over propositions.
    classical=forall_in(f.I) do x, xc
        forall_in(f.I;context=xc) do y, yc
            p=relation_holds_formula(f.R,x,y;context=yc)
            OrFormula(p,not_formula(p))
        end
    end
    theory,axiom=declare_axiom(f.theory,"PC002.local_classical_R",
        "Explicit relation-membership excluded middle",classical)
    @test verification_class(axiom) === Assumed
    refs=(only(filter(r->r.label=="setoid.reflexivity",admission_assumption_refs(theory,f.carrier))),
        only(admission_assumption_refs(theory,f.rd)))
    premises=(AdmissionAssumptionPremise(refs[1]),AdmissionAssumptionPremise(refs[2]),
        TopLevelAxiomPremise(declaration_ref(axiom)))
    nodes=Any[]; emit(n)=(push!(nodes,n);length(nodes))
    instantiate(root,terms...)=foldl((r,t)->emit(ForAllElimNode(r,t)),terms;init=root)
    refl,respect,classical_root=emit(HypothesisNode(1)),emit(HypothesisNode(2)),emit(HypothesisNode(3))
    h=emit(HypothesisNode(4))
    inclusion=emit(AndElimLeftNode(h)); rest=emit(AndElimRightNode(h))
    reflexiveR=emit(AndElimLeftNode(rest)); transitiveS=emit(AndElimRightNode(rest))
    # Forward contexts: H,a,b,composite,c,witness-body,disjunction-case.
    witness=emit(HypothesisNode(9))
    rac=emit(AndElimLeftNode(witness)); disjunction=emit(AndElimRightNode(witness))
    cb=emit(HypothesisNode(10))
    transported=transport_nodes!(emit,respect,refl,a,c,b,rac,cb)
    first=emit(ImplicationElimNode(instantiate(inclusion,a,b),transported))
    difference=emit(HypothesisNode(10)); scb=emit(AndElimLeftNode(difference))
    sac=emit(ImplicationElimNode(instantiate(inclusion,a,c),rac))
    both=emit(AndIntroNode(sac,scb))
    second=emit(ImplicationElimNode(instantiate(transitiveS,a,c,b),both))
    forward_point=emit(OrElimNode(disjunction,first,second))
    composite_hyp=emit(HypothesisNode(7))
    forward=emit(ExistsElimNode(composite_hyp,c,forward_point))
    forward=emit(ImplicationIntroNode(composite,forward))
    # Reverse source branches: witness b for Rab, witness a for not Rab.
    em_root=instantiate(classical_root,a,b)
    caseR=emit(HypothesisNode(8)); s=emit(HypothesisNode(7))
    bodyB=substitute_bound(composite.body,b)
    bb=instantiate(refl,b)
    diagonal=emit(OrIntroLeftNode(bb,bodyB.right.right))
    pairB=emit(AndIntroNode(caseR,diagonal))
    branchR=emit(ExistsIntroNode(composite,b,pairB))
    caseNotR=emit(HypothesisNode(8))
    bodyA=substitute_bound(composite.body,a)
    differenceA=emit(AndIntroNode(s,caseNotR))
    choiceA=emit(OrIntroRightNode(bodyA.right.left,differenceA))
    aaR=instantiate(reflexiveR,a)
    pairA=emit(AndIntroNode(aaR,choiceA))
    branchNotR=emit(ExistsIntroNode(composite,a,pairA))
    reverse=emit(OrElimNode(em_root,branchR,branchNotR))
    reverse=emit(ImplicationIntroNode(sab,reverse))
    local_nodes=copy(nodes)
    local_nodes[em_root]=HypothesisNode(3)
    local_nodes[em_root-1]=HypothesisNode(3)
    local_context=ProofContext((setoid_law_formulas(f.I).reflexive,
        relation_respectfulness_formula(f.R),em,f.hypothesis,
        membership_formula(a,f.I),membership_formula(b,f.I)))
    @test proof_accepted(check_certificate(ProofCertificate(Tuple(local_nodes),reverse);
        context=local_context,goal=point.right))
    result=emit(AndIntroNode(forward,reverse))
    result=emit(ForAllIntroNode(inner,b,result))
    result=emit(ForAllIntroNode(f.conclusion,a,result))
    result=emit(ImplicationIntroNode(f.hypothesis,result))
    cert=ProofCertificate(Tuple(nodes),result)
    checked=checked_proof(theory,f.target,premises,cert)
    @test checked.target == f.target
    @test verification_class(checked) === KernelChecked
    @test_throws UnknownDeclarationReferenceError checked_proof(f.theory,f.target,premises,cert)
    @test_throws ArgumentError checked_proof(theory,f.target,premises[1:2],cert)
    theory,theorem=declare_theorem(theory,"PC002.proposition10","Proposition 10",f.target,checked)
    @test statement(theorem) == f.target
    @test axiom_dependencies(theory,theorem) == (declaration_ref(axiom),)
    @test Set(refs) ⊆ Set(admission_assumption_dependencies(theory,theorem))
    bytes=encode_bundle(TheoryBundle(theory)); restored=replay_bundle(bytes)
    restored_theorem=lookup(restored.theory,semantic_id(theorem))
    @test axiom_dependencies(restored.theory,restored_theorem) == (declaration_ref(axiom),)
    @test verification_class(lookup(restored.theory,semantic_id(axiom))) === Assumed
    @test statement(lookup(restored.theory,semantic_id(axiom))) == classical
    verify_replay(theory,theorem;expected_axiom=axiom)
    global PC002_ASSUMPTIONS=length(explain(theory,theorem).admission_assumptions)
    global PC002_NODES=length(nodes)
end
(tier1="PASS",authority="KERNEL_CHECKED",replay="PASS",kernel_targets=1,
    assumptions=3,admission_assumptions=PC002_ASSUMPTIONS,external_assumptions=1,
    proof_steps=4,kernel_steps=4,statement_steps=0)
