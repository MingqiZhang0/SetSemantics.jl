@testset "PC-003 kernel admission and fresh replay" begin
    f = injection_fixture()
    x, y = ParameterTerm("PC003.proof.x",ObjectKind), ParameterTerm("PC003.proof.y",ObjectKind)
    inner = substitute_bound(f.conclusion.body,x)
    point = substitute_bound(inner.body,y)
    ctx = FormationContext(membership_formula(x,f.A),membership_formula(y,f.A))
    fx, fy = map_apply_term(f.f,x;context=ctx),map_apply_term(f.f,y;context=ctx)
    # Explicit local proof: use g's injectivity, then f's, discharge and generalize.
    cert = ProofCertificate((HypothesisNode(1),AndElimLeftNode(1),AndElimRightNode(1),
        HypothesisNode(4),ForAllElimNode(3,fx),ForAllElimNode(5,fy),
        ImplicationElimNode(6,4),ForAllElimNode(2,x),ForAllElimNode(8,y),
        ImplicationElimNode(9,7),ImplicationIntroNode(point.antecedent,10),
        ForAllIntroNode(inner,y,11),ForAllIntroNode(f.conclusion,x,12),
        ImplicationIntroNode(f.hypothesis,13)),14)
    checked = checked_proof(f.theory,f.target,(),cert)
    @test verification_class(checked) === KernelChecked
    @test checked.target == f.target
    @test isempty(checked.premises)
    @test !proof_accepted(check_certificate(cert;goal=ImpliesFormula(f.hypothesis,
        map_injective_formula(f.f))))
    @test_throws ArgumentError declare_theorem(TheorySnapshot(),"foreign","foreign",f.target,checked)
    theory, theorem = declare_theorem(f.theory,"PC003.injective_composition",
        "Injective maps compose",f.target,checked)
    @test verification_class(theorem) === KernelChecked
    @test statement(theorem) == f.target
    @test !isempty(explain(theory,theorem).admission_assumptions)
    verify_replay(theory,theorem)
    global PC003_ASSUMPTIONS = length(explain(theory,theorem).admission_assumptions)
end
(tier1="PASS", authority="KERNEL_CHECKED", replay="PASS", kernel_targets=1,
    assumptions=2, admission_assumptions=PC003_ASSUMPTIONS,
    proof_steps=4, kernel_steps=4, statement_steps=0)
