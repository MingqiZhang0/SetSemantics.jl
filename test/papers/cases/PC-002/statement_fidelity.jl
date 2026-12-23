@testset "PC-002 relation equation statement fidelity" begin
    f = relation_fixture()
    @test is_closed(f.target) && is_portable(f.target)
    a, b, c = (BoundVariableTerm(i, ObjectKind) for i in (2, 1, 0))
    oracle_context = FormationContext((membership_formula(x, f.I) for x in (a,b,c))...)
    rel(r,x,y) = relation_formula(r,x,y; formation_context=oracle_context)
    # Independent raw atomic IR oracle: a,b are shifted under existential c.
    expected = AndFormula(rel(f.R, a, c),
        OrFormula(element_equality_formula(f.I, c, b; formation_context=oracle_context),
            AndFormula(rel(f.S, c, b),
                ImpliesFormula(rel(f.R, c, b), BottomFormula()))))
    point = f.conclusion.body.body
    @test point.left.antecedent isa ExistsInFormula
    @test point.left.antecedent.body == expected
    @test point.left.consequent == relation_formula(f.S,
        BoundVariableTerm(1, ObjectKind), BoundVariableTerm(0, ObjectKind);
        formation_context=FormationContext(membership_formula(BoundVariableTerm(1,ObjectKind),f.I),
            membership_formula(BoundVariableTerm(0,ObjectKind),f.I)))
    @test point.right.antecedent == point.left.consequent
    @test point.right.consequent == point.left.antecedent
    @test f.target.antecedent.left == f.inclusion
    @test f.target.antecedent.right.left == relation_reflexive_formula(f.R)
    @test f.target.antecedent.right.right == relation_transitive_formula(f.S)
    x = ParameterTerm("PC002.x", ObjectKind)
    reduced = substitute_bound(f.conclusion.body, x)
    @test reduced.body.left.antecedent.body.left.left == x
    @test reduced.body.left.antecedent.body.left.right == BoundVariableTerm(0, ObjectKind)
end
(tier0="PASS", target=relation_fixture().target)
