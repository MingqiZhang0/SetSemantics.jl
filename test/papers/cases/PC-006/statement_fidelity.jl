function pc006_intersection_fixture()
    t0 = TheorySnapshot()
    t1, Id = assumed_set(t0, "PC006.I")
    t2, Ud = assumed_set(t1, "PC006.U")
    c_mp = relation_candidate(t2, "PC006.MP", "PC006.MP", Id, Ud)
    t3, MPd = admit_mathematical(t2, c_mp, Tuple(assume_obligation(t2, c_mp, l) for (l, _) in required_obligations(t2, c_mp)))
    c_mq = relation_candidate(t3, "PC006.MQ", "PC006.MQ", Id, Ud)
    t4, MQd = admit_mathematical(t3, c_mq, Tuple(assume_obligation(t3, c_mq, l) for (l, _) in required_obligations(t3, c_mq)))
    I, U = formal_symbol(Id), formal_symbol(Ud)
    MP, MQ = formal_symbol(MPd), formal_symbol(MQd)

    nonempty_I_f = exists_in(I; name=:i) do i, ic
        element_equality_formula(I, i, i; formation_context=ic)
    end
    incl_f = forall_in(I; name=:i) do i, ic
        forall_in(U; name=:x, context=ic) do x, xc
            implies_formula(relation_holds_formula(MP, i, x; context=xc),
                relation_holds_formula(MQ, i, x; context=xc))
        end
    end
    t5, nonempty_ax = declare_axiom(t4, "PC006.I_nonempty", "I is nonempty", nonempty_I_f)
    t6, incl_ax = declare_axiom(t5, "PC006.P_sub_Q", "Pointwise family inclusion", incl_f)

    mono_target = forall_in(U; name=:x) do x, xc
        implies_formula(
            forall_in(I; name=:i, context=xc) do i, ic
                relation_holds_formula(MP, i, x; context=ic)
            end,
            forall_in(I; name=:i, context=xc) do i, ic
                relation_holds_formula(MQ, i, x; context=ic)
            end)
    end

    witness_elim_target = forall_in(U; name=:x) do x, xc
        implies_formula(
            forall_in(I; name=:i, context=xc) do i, ic
                relation_holds_formula(MP, i, x; context=ic)
            end,
            exists_in(I; name=:i, context=xc) do i, ic
                relation_holds_formula(MP, i, x; context=ic)
            end)
    end

    return (theory=t6, I=I, U=U, MP=MP, MQ=MQ,
        nonempty_ax=nonempty_ax, incl_ax=incl_ax,
        mono_target=mono_target, target=witness_elim_target)
end

@testset "PC-006 indexed intersection statement fidelity" begin
    fx = pc006_intersection_fixture()
    @test is_closed(fx.mono_target) && is_portable(fx.mono_target)
    @test is_closed(fx.target) && is_portable(fx.target)
    @test fx.target isa ForAllInFormula
    @test fx.target.domain == fx.U
    @test fx.target.body isa ImpliesFormula
    @test fx.target.body.antecedent isa ForAllInFormula
    @test fx.target.body.antecedent.domain == fx.I
    @test fx.target.body.consequent isa ExistsInFormula
    @test fx.target.body.consequent.domain == fx.I
end
(tier0="PASS", target=pc006_intersection_fixture().target)
