function pc005_quotient_fixture()
    t0 = TheorySnapshot()
    t1, Ad = assumed_set(t0, "PC005.A")
    t2, Qd = assumed_set(t1, "PC005.Q")
    t3, Bd = assumed_set(t2, "PC005.B")
    t4, Rd = assumed_relation(t3, "PC005.R", Ad)
    t5, fd = assumed_map(t4, "PC005.f", Ad, Bd)
    t6, pid = assumed_map(t5, "PC005.pi", Ad, Qd)
    t7, g1d = assumed_map(t6, "PC005.g1", Qd, Bd)
    t8, g2d = assumed_map(t7, "PC005.g2", Qd, Bd)

    A, Q, B = formal_symbol(Ad), formal_symbol(Qd), formal_symbol(Bd)
    R = formal_symbol(Rd)
    f = formal_symbol(fd)
    pi_m = formal_symbol(pid)
    g1 = formal_symbol(g1d)
    g2 = formal_symbol(g2d)

    sym_R_f = forall_in(A; name=:x) do x, xc
        forall_in(A; name=:y, context=xc) do y, yc
            implies_formula(relation_holds_formula(R, x, y; context=yc),
                relation_holds_formula(R, y, x; context=yc))
        end
    end
    trans_R_f = forall_in(A; name=:x) do x, xc
        forall_in(A; name=:y, context=xc) do y, yc
            forall_in(A; name=:z, context=yc) do z, zc
                implies_formula(relation_holds_formula(R, x, y; context=zc),
                    implies_formula(relation_holds_formula(R, y, z; context=zc),
                        relation_holds_formula(R, x, z; context=zc)))
            end
        end
    end
    surj_pi_f = forall_in(Q; name=:q) do q, qc
        exists_in(A; name=:x, context=qc) do x, xc
            element_equality_formula(Q, map_apply_term(pi_m, x; context=xc), q; formation_context=xc)
        end
    end
    fac_g1_f = forall_in(A; name=:x) do x, xc
        element_equality_formula(B,
            map_apply_term(g1, map_apply_term(pi_m, x; context=xc); context=xc),
            map_apply_term(f, x; context=xc); formation_context=xc)
    end
    fac_g2_f = forall_in(A; name=:x) do x, xc
        element_equality_formula(B,
            map_apply_term(g2, map_apply_term(pi_m, x; context=xc); context=xc),
            map_apply_term(f, x; context=xc); formation_context=xc)
    end

    t9, sym_ax = declare_axiom(t8, "PC005.R_sym", "R symmetric", sym_R_f)
    t10, trans_ax = declare_axiom(t9, "PC005.R_trans", "R transitive", trans_R_f)
    t11, surj_ax = declare_axiom(t10, "PC005.pi_surj", "pi surjective", surj_pi_f)
    t12, fac1_ax = declare_axiom(t11, "PC005.fac_g1", "g1 factors f", fac_g1_f)
    t13, fac2_ax = declare_axiom(t12, "PC005.fac_g2", "g2 factors f", fac_g2_f)

    # Extract map respectfulness and B setoid symmetry/transitivity obligations as axioms for kernel transport
    g1_resp_f = forall_in(Q; name=:u) do u, uc
        forall_in(Q; name=:v, context=uc) do v, vc
            implies_formula(element_equality_formula(Q, u, v; formation_context=vc),
                element_equality_formula(B, map_apply_term(g1, u; context=vc),
                    map_apply_term(g1, v; context=vc); formation_context=vc))
        end
    end
    g2_resp_f = forall_in(Q; name=:u) do u, uc
        forall_in(Q; name=:v, context=uc) do v, vc
            implies_formula(element_equality_formula(Q, u, v; formation_context=vc),
                element_equality_formula(B, map_apply_term(g2, u; context=vc),
                    map_apply_term(g2, v; context=vc); formation_context=vc))
        end
    end
    B_sym_f = forall_in(B; name=:u) do u, uc
        forall_in(B; name=:v, context=uc) do v, vc
            implies_formula(element_equality_formula(B, u, v; formation_context=vc),
                element_equality_formula(B, v, u; formation_context=vc))
        end
    end
    B_trans_f = forall_in(B; name=:u) do u, uc
        forall_in(B; name=:v, context=uc) do v, vc
            forall_in(B; name=:w, context=vc) do w, wc
                implies_formula(element_equality_formula(B, u, v; formation_context=wc),
                    implies_formula(element_equality_formula(B, v, w; formation_context=wc),
                        element_equality_formula(B, u, w; formation_context=wc)))
            end
        end
    end
    t14, g1_resp_ax = declare_axiom(t13, "PC005.g1_resp", "g1 respects Q equality", g1_resp_f)
    t15, g2_resp_ax = declare_axiom(t14, "PC005.g2_resp", "g2 respects Q equality", g2_resp_f)
    t16, B_sym_ax = declare_axiom(t15, "PC005.B_sym", "B equality symmetric", B_sym_f)
    t17, B_trans_ax = declare_axiom(t16, "PC005.B_trans", "B equality transitive", B_trans_f)

    rep_indep_target = forall_in(A; name=:x) do x, xc
        forall_in(A; name=:y, context=xc) do y, yc
            implies_formula(relation_holds_formula(R, x, y; context=yc),
                forall_in(A; name=:z, context=yc) do z, zc
                    iff_formula(relation_holds_formula(R, z, x; context=zc),
                        relation_holds_formula(R, z, y; context=zc))
                end)
        end
    end

    descent_unique_target = forall_in(Q; name=:q) do q, qc
        element_equality_formula(B, map_apply_term(g1, q; context=qc),
            map_apply_term(g2, q; context=qc); formation_context=qc)
    end

    return (theory=t17, A=A, Q=Q, B=B, R=R, f=f, pi_m=pi_m, g1=g1, g2=g2,
        sym_ax=sym_ax, trans_ax=trans_ax, surj_ax=surj_ax, fac1_ax=fac1_ax, fac2_ax=fac2_ax,
        g1_resp_ax=g1_resp_ax, g2_resp_ax=g2_resp_ax, B_sym_ax=B_sym_ax, B_trans_ax=B_trans_ax,
        rep_indep_target=rep_indep_target, target=descent_unique_target)
end

@testset "PC-005 equivalence and quotient descent statement fidelity" begin
    fx = pc005_quotient_fixture()
    @test is_closed(fx.rep_indep_target) && is_portable(fx.rep_indep_target)
    @test is_closed(fx.target) && is_portable(fx.target)
    @test fx.target isa ForAllInFormula
    @test fx.target.domain == fx.Q
    @test fx.target.body isa ElementEqualityFormula
    @test fx.target.body.context == fx.B
    @test fx.target.body.left.map == fx.g1
    @test fx.target.body.right.map == fx.g2
end
(tier0="PASS", target=pc005_quotient_fixture().target)
