function pc004_preimage_fixture()
    t0 = TheorySnapshot()
    t1, Xd = assumed_set(t0, "PC004.X")
    t2, Yd = assumed_set(t1, "PC004.Y")
    t3, Ad = assumed_set(t2, "PC004.A")
    t4, Bd = assumed_set(t3, "PC004.B")
    t5, Capd = assumed_set(t4, "PC004.A_cap_B")
    t6, fd = assumed_map(t5, "PC004.f", Xd, Yd)
    X, Y, A, B, Cap = formal_symbol(Xd), formal_symbol(Yd), formal_symbol(Ad), formal_symbol(Bd), formal_symbol(Capd)
    f = formal_symbol(fd)

    cap_def_formula = forall_in(Y; name=:y) do y, _
        iff_formula(
            membership_formula(y, Cap),
            and_formula(membership_formula(y, A), membership_formula(y, B)))
    end
    t7, cap_ax = declare_axiom(t6, "PC004.cap_def", "A_cap_B intersection definition", cap_def_formula)

    mono_target = implies_formula(
        forall_in(Y; name=:y) do y, _
            implies_formula(membership_formula(y, A), membership_formula(y, B))
        end,
        forall_in(X; name=:x) do x, xc
            fx = map_apply_term(f, x; context=xc)
            implies_formula(membership_formula(fx, A), membership_formula(fx, B))
        end)

    cap_sub_A_target = forall_in(Y; name=:y) do y, _
        implies_formula(membership_formula(y, Cap), membership_formula(y, A))
    end

    mono_cap_A_target = implies_formula(
        cap_sub_A_target,
        forall_in(X; name=:x) do x, xc
            fx = map_apply_term(f, x; context=xc)
            implies_formula(membership_formula(fx, Cap), membership_formula(fx, A))
        end)

    preimage_cap_target = forall_in(X; name=:x) do x, xc
        fx = map_apply_term(f, x; context=xc)
        iff_formula(
            membership_formula(fx, Cap),
            and_formula(membership_formula(fx, A), membership_formula(fx, B)))
    end

    chain_target = forall_in(X; name=:x) do x, xc
        fx = map_apply_term(f, x; context=xc)
        implies_formula(membership_formula(fx, Cap), membership_formula(fx, A))
    end

    return (theory=t7, X=X, Y=Y, A=A, B=B, Cap=Cap, f=f, cap_ax=cap_ax,
        mono_target=mono_target, cap_sub_A_target=cap_sub_A_target,
        mono_cap_A_target=mono_cap_A_target,
        target=preimage_cap_target, chain_target=chain_target)
end

@testset "PC-004 preimage intersection statement fidelity" begin
    fx = pc004_preimage_fixture()
    @test is_closed(fx.target) && is_portable(fx.target)
    @test is_closed(fx.mono_target) && is_portable(fx.mono_target)
    @test is_closed(fx.chain_target) && is_portable(fx.chain_target)
    @test map_domain(fx.f) == fx.X && map_target(fx.f) == fx.Y
    # Independent canonical IR oracle: iff_formula(P, Q) lowers to AndFormula(Implies(P, Q), Implies(Q, P))
    @test fx.target isa ForAllInFormula
    @test fx.target.domain == fx.X
    @test fx.target.body isa AndFormula
    @test fx.target.body.left isa ImpliesFormula
    @test fx.target.body.left.antecedent isa MembershipFormula
    @test fx.target.body.left.antecedent.element isa MapApplicationTerm
    @test fx.target.body.left.antecedent.element.map == fx.f
    @test fx.target.body.left.antecedent.element.argument == BoundVariableTerm(0, ObjectKind)
    @test fx.target.body.left.antecedent.set == fx.Cap
    @test fx.target.body.left.consequent isa AndFormula
    @test fx.target.body.left.consequent.left.set == fx.A
    @test fx.target.body.left.consequent.right.set == fx.B
end
(tier0="PASS", target=pc004_preimage_fixture().target)
