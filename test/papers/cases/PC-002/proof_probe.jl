@testset "PC-002 equality and classical branch proof probes" begin
    f = relation_fixture()
    a, b, c = (ParameterTerm("PC002.$name", ObjectKind) for name in ("a", "b", "c"))
    ctx = FormationContext((membership_formula(x, f.I) for x in (a,b,c))...)
    rac = relation_holds_formula(f.R, a, c; context=ctx)
    rab = relation_holds_formula(f.R, a, b; context=ctx)
    equality = element_equality_formula(f.I, c, b; formation_context=ctx)
    premises = (ctx.facts..., rac, equality)
    # A hypothesis certificate is not an equality-transport proof.
    copy_hypothesis = ProofCertificate((HypothesisNode(4),), 1)
    @test proof_accepted(check_certificate(copy_hypothesis;
        context=ProofContext(premises), goal=rac))
    @test !proof_accepted(check_certificate(copy_hypothesis;
        context=ProofContext(premises), goal=rab))
    excluded_middle = OrFormula(rab, ImpliesFormula(rab, BottomFormula()))
    @test !proof_accepted(check_certificate(copy_hypothesis;
        context=ProofContext(premises), goal=excluded_middle))
    # No axiom/import is silently inserted to bypass either stopping point.
end
(tier1="PARTIAL", authority="FORMALIZED_UNPROVED", replay="NOT_APPLICABLE",
    kernel_targets=0, assumptions=3, proof_steps=4, kernel_steps=0, statement_steps=1)
