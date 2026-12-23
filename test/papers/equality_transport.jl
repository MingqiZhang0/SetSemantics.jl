"Test-only assembly using public kernel rules; no new proof authority."
function transport_nodes!(emit, respect, reflexivity, a, c, b, rac, cb)
    aa = emit(ForAllElimNode(reflexivity, a))
    law = respect
    for term in (a, a, c, b)
        law = emit(ForAllElimNode(law, term))
    end
    eqs = emit(AndIntroNode(aa, cb))
    equivalence = emit(ImplicationElimNode(law, eqs))
    direction = emit(AndElimLeftNode(equivalence))
    emit(ImplicationElimNode(direction, rac))
end

@testset "Independent admitted respectful relation transport" begin
    theory, carrier = assumed_set(TheorySnapshot(), "transport.carrier")
    theory, rd = assumed_relation(theory, "transport.relation", carrier)
    I, R = formal_symbol(carrier), formal_symbol(rd)
    z,x,y = (ParameterTerm("transport.$s",ObjectKind) for s in ("z","x","y"))
    target = forall_in(I) do a, ac
        forall_in(I;context=ac) do b, bc
            forall_in(I;context=bc) do c, cc
                ImpliesFormula(AndFormula(relation_holds_formula(R,a,b;context=cc),
                    element_equality_formula(I,b,c;formation_context=cc)),
                    relation_holds_formula(R,a,c;context=cc))
            end
        end
    end
    inner=substitute_bound(target.body,z); last=substitute_bound(inner.body,x)
    point=substitute_bound(last.body,y)
    refs=(only(filter(r->r.label=="setoid.reflexivity",admission_assumption_refs(theory,carrier))),
        only(admission_assumption_refs(theory,rd)))
    premises=Tuple(AdmissionAssumptionPremise(r) for r in refs)
    nodes=Any[]; emit(n)=(push!(nodes,n);length(nodes))
    refl,respect=emit(HypothesisNode(1)),emit(HypothesisNode(2))
    hyp=emit(HypothesisNode(6)) # two premises, three memberships, implication
    rac,cb=emit(AndElimLeftNode(hyp)),emit(AndElimRightNode(hyp))
    result=transport_nodes!(emit,respect,refl,z,x,y,rac,cb)
    result=emit(ImplicationIntroNode(point.antecedent,result))
    result=emit(ForAllIntroNode(last,y,result))
    result=emit(ForAllIntroNode(inner,x,result))
    result=emit(ForAllIntroNode(target,z,result))
    cert=ProofCertificate(Tuple(nodes),result)
    artifact=checked_proof(theory,target,premises,cert)
    @test verification_class(artifact) === KernelChecked
    @test artifact.target == target
    @test_throws ArgumentError checked_proof(theory,target,reverse(premises),cert)
    theory,theorem=declare_theorem(theory,"transport.theorem","Respectful transport",target,artifact)
    @test Set(refs) ⊆ Set(admission_assumption_dependencies(theory,theorem))
end
