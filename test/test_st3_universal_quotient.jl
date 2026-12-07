using Test
using SetSemantics
using Algebra

const SS = SetSemantics

function _admit_alg_carrier(t::TheorySnapshot, key::String, name::String)
    return algebraic_carrier(t, key, name)
end

function _admit_equiv_relation(t::TheorySnapshot, A::AlgebraicCarrier, rel_key::String)
    rc = relation_candidate(t, rel_key, rel_key, A.decl, A.decl)
    obs = Tuple(assume_obligation(t, rc, lbl) for (lbl, _) in required_obligations(t, rc))
    t1, r_decl = admit_mathematical(t, rc, obs)
    r_sym = formal_symbol(r_decl)
    rel_schema = forall_in(A.symbol; name=:x, kind=ObjectKind) do x, ctx_x
        forall_in(A.symbol; name=:y, kind=ObjectKind, context=ctx_x) do y, ctx_xy
            relation_formula(r_sym, x, y; formation_context=ctx_xy)
        end
    end
    t2, refl_ax = declare_axiom(t1, "$(rel_key)_refl", "$(rel_key) Refl",
        SS._quotient_reflexivity_formula(A.symbol, ObjectKind, rel_schema))
    t3, sym_ax = declare_axiom(t2, "$(rel_key)_sym", "$(rel_key) Sym",
        SS._quotient_symmetry_formula(A.symbol, ObjectKind, rel_schema))
    t4, trans_ax = declare_axiom(t3, "$(rel_key)_trans", "$(rel_key) Trans",
        SS._quotient_transitivity_formula(A.symbol, ObjectKind, rel_schema))
    t5, compat_ax = declare_axiom(t4, "$(rel_key)_compat", "$(rel_key) EqCompat",
        SS._quotient_eq_compat_formula(A.symbol, ObjectKind, rel_schema))
    return t5, (rel_schema=rel_schema, refl_ev=refl_ax, sym_ev=sym_ax, trans_ev=trans_ax, eq_compat_ev=compat_ax)
end

@testset "JMC-ST3: Universal Quotient Algebras & Mathematical Descent" begin

    @testset "Case B: Finite Setoid Model A={0,1,2,3} mod 2" begin
        # Concrete semantic check: equivalence classes are unique as sets,
        # while representatives inside a class are NOT unique (0 != 2 in Z, but [0] = [2]).
        A_elems = (0, 1, 2, 3)
        E_mod2(x, y) = mod(x - y, 2) == 0
        classes = unique([Set(x for x in A_elems if E_mod2(x, a)) for a in A_elems])
        @test length(classes) == 2
        @test Set([0, 2]) in classes
        @test Set([1, 3]) in classes
        # Distinct representatives 0 != 2 map to the exact same equivalence class
        @test 0 != 2
        @test Set(x for x in A_elems if E_mod2(x, 0)) == Set(x for x in A_elems if E_mod2(x, 2))

        # Formal SetSemantics quotient carrier for the mod-2 equivalence relation
        t0 = TheorySnapshot(SemanticSetCore())
        t1, A = _admit_alg_carrier(t0, "st3.Z4", "Z4")
        t2, ed = _admit_equiv_relation(t1, A, "st3.mod2")
        t3, Q, q_proj, ss_res = construct_quotient_carrier(
            t2, A, ed.rel_schema, ed.refl_ev, ed.sym_ev, ed.trans_ev, ed.eq_compat_ev;
            key="st3.Z4_mod2", name="Z4/mod2", proj_key="st3.q_mod2", proj_name="q_mod2")
        @test carrier_provenance_kind(Q.decl) === :foundation_constructed
        @test carrier_equality_interpretation(Q.decl) == "eq.foundation.extensional.v1"
        @test q_proj isa QuotientProjection
    end

    @testset "Case D: Mathematical Descent (Strict & Setoid Codomains)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, A = _admit_alg_carrier(t0, "st3.desc.A", "A")
        t2, B_setoid = _admit_alg_carrier(t1, "st3.desc.B_setoid", "B_setoid")
        t3, edA = _admit_equiv_relation(t2, A, "st3.desc.EA")
        t4, Q, q_proj, _ = construct_quotient_carrier(
            t3, A, edA.rel_schema, edA.refl_ev, edA.sym_ev, edA.trans_ev, edA.eq_compat_ev;
            key="st3.desc.Q", name="A/EA")

        # 1. Setoid codomain B_setoid: yields relational descent D : Q ↝ B_setoid (NO MapDeclaration)
        mc1 = map_candidate(t4, "st3.desc.f1", "f1", A.decl, A.decl, B_setoid.decl)
        obs1 = Tuple(assume_obligation(t4, mc1, lbl) for (lbl, _) in required_obligations(t4, mc1))
        t5, f1_decl = admit_mathematical(t4, mc1, obs1)
        f1_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t5, f1_decl)))
        f1_op = qualify_unary_operation(t5, A, B_setoid, f1_decl, f1_resp)
        t6, compat1 = declare_axiom(t5, "st3.desc.compat1", "f1 compat",
            descent_compatibility_formula(A, B_setoid, edA.rel_schema, f1_op.op_sym))

        d1 = construct_quotient_descent(t6, q_proj, f1_op, compat1;
            key="st3.desc.D1", name="D1", elevate_strict=true)
        @test d1.descent_rel isa RelationalOperation
        @test d1.factoring_thm isa Theorem
        @test d1.strict_map === nothing  # Non-trivial setoid codomain NOT elevated!

        # 2. Strict codomain Q2 (constructed quotient carrier has eq.foundation.extensional.v1):
        #    automatically elevates to MapDeclaration f̄ : Q → Q2 with KernelChecked f̄(q(a)) = f(a)!
        t7, edB = _admit_equiv_relation(d1.theory, B_setoid, "st3.desc.EB")
        t8, Q_strict, _, _ = construct_quotient_carrier(
            t7, B_setoid, edB.rel_schema, edB.refl_ev, edB.sym_ev, edB.trans_ev, edB.eq_compat_ev;
            key="st3.desc.Q_strict", name="B/EB")
        mc2 = map_candidate(t8, "st3.desc.f2", "f2", A.decl, A.decl, Q_strict.decl)
        obs2 = Tuple(assume_obligation(t8, mc2, lbl) for (lbl, _) in required_obligations(t8, mc2))
        t9, f2_decl = admit_mathematical(t8, mc2, obs2)
        f2_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t9, f2_decl)))
        f2_op = qualify_unary_operation(t9, A, Q_strict, f2_decl, f2_resp)
        t10, compat2 = declare_axiom(t9, "st3.desc.compat2", "f2 compat",
            descent_compatibility_formula(A, Q_strict, edA.rel_schema, f2_op.op_sym))

        d2 = construct_quotient_descent(t10, q_proj, f2_op, compat2;
            key="st3.desc.D2", name="D2", elevate_strict=true)
        @test d2.descent_rel isa RelationalOperation
        @test d2.strict_map isa UnaryOperation
        @test d2.strict_factoring_thm isa Theorem
    end

    @testset "Case E: Automatic Quotient-Valued Map f : A → B/=_B" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, A = _admit_alg_carrier(t0, "st3.qval.A", "A")
        t2, B = _admit_alg_carrier(t1, "st3.qval.B", "B") # non-trivial setoid!
        mc = map_candidate(t2, "st3.qval.g", "g", A.decl, A.decl, B.decl)
        obs = Tuple(assume_obligation(t2, mc, lbl) for (lbl, _) in required_obligations(t2, mc))
        t3, g_decl = admit_mathematical(t2, mc, obs)
        g_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t3, g_decl)))
        g_op = qualify_unary_operation(t3, A, B, g_decl, g_resp)
        t4, R = operation_to_relational(t3, g_op; key="st3.qval.R", name="R")

        qv = construct_automatic_quotient_valued_map(t4, R; key="st3.qval.auto", name="AutoQVal")
        @test carrier_provenance_kind(qv.quotient_carrier.decl) === :foundation_constructed
        @test carrier_equality_interpretation(qv.quotient_carrier.decl) == "eq.foundation.extensional.v1"
        @test qv.map_op isa UnaryOperation
        @test qv.map_op.target_carrier.decl == qv.quotient_carrier.decl
    end

    @testset "Case F, H, I: User-Defined Involutive Algebra, Quotient Inheritance, Recursion & Logic Boundary" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S = _admit_alg_carrier(t0, "st3.inv.S", "S")
        mc = map_candidate(t1, "st3.inv.sigma", "sigma", S.decl, S.decl, S.decl)
        obs = Tuple(assume_obligation(t1, mc, lbl) for (lbl, _) in required_obligations(t1, mc))
        t2, sig_decl = admit_mathematical(t1, mc, obs)
        sig_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t2, sig_decl)))
        sig_uop = qualify_unary_operation(t2, S, S, sig_decl, sig_resp)
        t3, sig_rel = operation_to_relational(t2, sig_uop; key="st3.inv.sigma_rel", name="sigma")

        # Pure equational law: σ(σ(x)) = x
        x = alg_var("x", S)
        lhs_inv = alg_app(sig_rel, alg_app(sig_rel, x))
        rhs_inv = x
        t4, inv_law = declare_equational_law(t3, "st3.inv.law", "involution", lhs_inv, rhs_inv)

        # Conditional / quasi-identity: σ(x) = x ⇒ x = x (non-empty conditions -> must NOT be inherited!)
        t5, cond_law = declare_equational_law(t4, "st3.inv.cond", "cond_law", x, x;
            conditions=[alg_app(sig_rel, x) => x])

        spec = generative_theory_spec(t5, [S], [sig_rel], [inv_law, cond_law])

        # Equivalence relation & congruence for σ
        t6, ed = _admit_equiv_relation(t5, S, "st3.inv.E")
        rel_schemas = Dict(S.decl.semantic_key => ed.rel_schema)
        t7, cong_ax = declare_axiom(t6, "st3.inv.cong", "sigma cong",
            congruence_obligation_formula(sig_rel, rel_schemas))

        # Construct universal quotient algebra Q = S / E
        t8, qalg = construct_quotient_algebra(
            t7, spec,
            Dict(S.decl.semantic_key => ed),
            Dict(operation_key(sig_rel) => cong_ax);
            key_prefix="st3.inv.Q", name="QuotientInvolutive")

        @test length(qalg.inherited_laws) == 1
        @test qalg.inherited_laws[1].name == "involution"
        @test qalg.inherited_laws[1].evidence isa Theorem
        @test length(qalg.skipped_conditional_laws) == 1
        @test qalg.skipped_conditional_laws[1].name == "cond_law"

        # Prove a new non-trivial theorem in the inherited quotient theory: σ̄(σ̄(σ̄(q))) = σ̄(q)
        Q_car = qalg.quotient_spec.carriers[1]
        q_sig = qalg.quotient_spec.operations[1]
        qv = alg_var("q", Q_car)
        q_lhs3 = alg_app(q_sig, alg_app(q_sig, alg_app(q_sig, qv)))
        q_rhs3 = alg_app(q_sig, qv)
        trace3 = search_equational_proof(qalg.quotient_spec, q_lhs3, q_rhs3; max_depth=3)
        @test trace3 !== nothing
        t8, thm3 = compile_equational_proof(qalg.quotient_spec, trace3;
            key="st3.inv.Q.sigma3", name="Quotient sigma^3 = sigma")
        @test thm3 isa Theorem

        # Case I negative check: explicit attempt to inherit conditional law MUST throw
        @test_throws ArgumentError inherit_quotient_equational_identity(t8, qalg, cond_law)

        # Concrete countermodel for quasi-identity failure in quotients (Z vs Z/2Z for 2x=0 => x=0)
        @test all(x -> (2 * x == 0 ? x == 0 : true), -5:5)       # holds in Z
        @test !all(x -> (mod(2 * x, 2) == 0 ? mod(x, 2) == 0 : true), 0:1) # fails in Z/2Z at x=1

        # Case H: Recursive quotient (S/E)/E' using the newly constructed quotient algebra!
        t9, ed2 = _admit_equiv_relation(t8, Q_car, "st3.inv.E2")
        rel_schemas2 = Dict(Q_car.decl.semantic_key => ed2.rel_schema)
        t10, cong2 = declare_axiom(t9, "st3.inv.cong2", "q_sigma cong",
            congruence_obligation_formula(q_sig, rel_schemas2))
        t11, qalg2 = construct_quotient_algebra(
            t10, qalg.quotient_spec,
            Dict(Q_car.decl.semantic_key => ed2),
            Dict(operation_key(q_sig) => cong2);
            key_prefix="st3.inv.Q2", name="DoubleQuotientInvolutive")
        @test length(qalg2.inherited_laws) == 1
        @test qalg2.inherited_laws[1].evidence isa Theorem
        @test carrier_provenance_kind(qalg2.quotient_spec.carriers[1].decl) === :foundation_constructed
    end

    @testset "Case G: Multi-Sorted Heterogeneous Quotient Algebra" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, S1 = _admit_alg_carrier(t0, "st3.ms.S1", "S1")
        t2, S2 = _admit_alg_carrier(t1, "st3.ms.S2", "S2")
        mc = map_candidate(t2, "st3.ms.h", "h", S1.decl, S1.decl, S2.decl)
        obs = Tuple(assume_obligation(t2, mc, lbl) for (lbl, _) in required_obligations(t2, mc))
        t3, h_decl = admit_mathematical(t2, mc, obs)
        h_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t3, h_decl)))
        h_uop = qualify_unary_operation(t3, S1, S2, h_decl, h_resp)
        t4, h_rel = operation_to_relational(t3, h_uop; key="st3.ms.h_rel", name="h")

        t5, ed1 = _admit_equiv_relation(t4, S1, "st3.ms.E1")
        t6, ed2 = _admit_equiv_relation(t5, S2, "st3.ms.E2")
        rel_schemas = Dict(S1.decl.semantic_key => ed1.rel_schema, S2.decl.semantic_key => ed2.rel_schema)
        t7, cong_h = declare_axiom(t6, "st3.ms.cong_h", "h cong",
            congruence_obligation_formula(h_rel, rel_schemas))

        ms_spec = generative_theory_spec(t7, [S1, S2], [h_rel], EquationalLaw[])
        t8, ms_qalg = construct_quotient_algebra(
            t7, ms_spec,
            Dict(S1.decl.semantic_key => ed1, S2.decl.semantic_key => ed2),
            Dict(operation_key(h_rel) => cong_h);
            key_prefix="st3.ms.Q", name="TwoSortQuotient")

        @test length(ms_qalg.quotient_spec.carriers) == 2
        @test length(ms_qalg.quotient_spec.operations) == 1
        q_h = ms_qalg.quotient_spec.operations[1]
        @test q_h.signature.input_sorts[1].decl == ms_qalg.quotient_spec.carriers[1].decl
        @test q_h.signature.output_sort.decl == ms_qalg.quotient_spec.carriers[2].decl
    end
end
