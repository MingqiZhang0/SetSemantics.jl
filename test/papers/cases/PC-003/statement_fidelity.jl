@testset "PC-003 injection composition statement fidelity" begin
    f = injection_fixture()
    @test is_closed(f.target) && is_portable(f.target)
    @test map_domain(f.f) == f.A && map_source(f.f) == f.A
    @test map_domain(f.g) == f.B && map_source(f.g) == f.B
    x, y = BoundVariableTerm(1, ObjectKind), BoundVariableTerm(0, ObjectKind)
    ctx = FormationContext(membership_formula(x, f.A), membership_formula(y, f.A))
    fx, fy = map_apply_term(f.f, x; context=ctx), map_apply_term(f.f, y; context=ctx)
    gfx, gfy = map_apply_term(f.g, fx; context=ctx), map_apply_term(f.g, fy; context=ctx)
    expected = ImpliesFormula(element_equality_formula(f.C, gfx, gfy; formation_context=ctx),
        element_equality_formula(f.A, x, y; formation_context=ctx))
    @test f.conclusion.body.body == expected
    @test f.hypothesis.left.body.body == ImpliesFormula(
        element_equality_formula(f.B, fx, fy; formation_context=ctx),
        element_equality_formula(f.A, x, y; formation_context=ctx))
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
