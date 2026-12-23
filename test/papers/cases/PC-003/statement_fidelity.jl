@testset "PC-003 injection composition statement fidelity" begin
    f = injection_fixture()
    @test is_closed(f.target) && is_portable(f.target)
    @test map_domain(f.f) == f.A && map_source(f.f) == f.A
    @test map_domain(f.g) == f.B && map_source(f.g) == f.B
    # PAPER_ORACLE_SOURCE_DEFECT correction (v0.2.2 continuation): the former
    # oracles built open-BV map chains (fx/fy/gfx/gfy) under a hand-made
    # FormationContext outside the owning traversal and compared against the
    # canonical formula. Independent verification (942d60c) showed that shape
    # defers session-locally on both v0.2.1 and v0.2.2 — FormationContext is
    # evidence, not lexical ownership — so the manufactured equalities could
    # never hold under the BIND-12/14 contract. The valid oracles below read
    # the canonical structure the actual owning traversal produced, and
    # reconstruct the hypothesis conjunct through a real binder traversal
    # (the same pattern as the `renamed` oracle for the conclusion).
    x, y = BoundVariableTerm(1, ObjectKind), BoundVariableTerm(0, ObjectKind)
    cbody = f.conclusion.body.body
    @test cbody isa ImpliesFormula
    cbody_ant = cbody.antecedent
    @test cbody_ant isa ElementEqualityFormula
    @test cbody_ant.context == f.C
    @test cbody_ant.left isa MapApplicationTerm
    @test cbody_ant.left.map == f.g
    @test cbody_ant.left.qualification ==
        membership_formula(cbody_ant.left.argument, f.B)
    @test cbody_ant.left.argument isa MapApplicationTerm
    @test cbody_ant.left.argument.map == f.f
    @test cbody_ant.left.argument.qualification == membership_formula(x, f.A)
    @test cbody_ant.left.argument.argument == x
    @test cbody_ant.right isa MapApplicationTerm
    @test cbody_ant.right.map == f.g
    @test cbody_ant.right.argument isa MapApplicationTerm
    @test cbody_ant.right.argument.map == f.f
    @test cbody_ant.right.argument.argument == y
    cbody_cons = cbody.consequent
    @test cbody_cons isa ElementEqualityFormula
    @test cbody_cons.context == f.A
    @test cbody_cons.left == x
    @test cbody_cons.right == y
    @test cbody_cons.left_qualification == membership_formula(x, f.A)
    @test cbody_cons.right_qualification == membership_formula(y, f.A)
    hbody = f.hypothesis.left.body.body
    @test hbody isa ImpliesFormula
    hbody_ant = hbody.antecedent
    @test hbody_ant isa ElementEqualityFormula
    @test hbody_ant.context == f.B
    @test hbody_ant.left isa MapApplicationTerm
    @test hbody_ant.left.map == f.f
    @test hbody_ant.left.argument == x
    @test hbody_ant.left.qualification == membership_formula(x, f.A)
    @test hbody_ant.right isa MapApplicationTerm
    @test hbody_ant.right.map == f.f
    @test hbody_ant.right.argument == y
    hbody_cons = hbody.consequent
    @test hbody_cons isa ElementEqualityFormula
    @test hbody_cons.context == f.A
    @test hbody_cons.left == x && hbody_cons.right == y
    hyp_left_rebuilt = forall_in(f.A) do a, ac
        forall_in(f.A; context=ac) do b, bc
            implies_formula(element_equality_formula(f.B,
                map_apply_term(f.f, a; context=bc),
                map_apply_term(f.f, b; context=bc); formation_context=bc),
                element_equality_formula(f.A, a, b; formation_context=bc))
        end
    end
    @test hyp_left_rebuilt == f.hypothesis.left
    @test f.conclusion.domain == f.A && f.conclusion.body.domain == f.A
    px = ParameterTerm("PC003.oracle.x", ObjectKind)
    inner = substitute_bound(f.conclusion.body, px)
    @test inner.body.consequent.left == px
    @test inner.body.consequent.right == BoundVariableTerm(0, ObjectKind)
    # Equal display names are harmless: binder identity controls lowering.
    renamed = forall_in(f.A; name=:same) do a, ac
        forall_in(f.A; name=:same, context=ac) do b, bc
            implies_formula(element_equality_formula(f.C,
                map_apply_term(f.g, map_apply_term(f.f,a; context=bc); context=bc),
                map_apply_term(f.g, map_apply_term(f.f,b; context=bc); context=bc);
                formation_context=bc),
                element_equality_formula(f.A,a,b; formation_context=bc))
        end
    end
    @test renamed == f.conclusion
end
(tier0="PASS", target=injection_fixture().target)
