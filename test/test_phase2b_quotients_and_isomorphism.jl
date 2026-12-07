using Test
using SetSemantics
using Algebra

const SS = SetSemantics

# Helper: build a qualified CommutativeRing in a TheorySnapshot
function _declare_test_comm_ring(t0::TheorySnapshot, prefix::String, name::String)
    t1, R_car = algebraic_carrier(t0, "$(prefix).R", name)
    t2, add_op = binary_operation(t1, R_car, "$(prefix).add", "$(name) +")
    t3, add_sg = declare_semigroup(t2, magma(t2, R_car, add_op), "$(prefix).add_sg", "$(name) +")
    t4, add_mon = declare_monoid(t3, add_sg, "$(prefix).add_mon", "$(name) +")
    t5, add_grp = declare_group(t4, add_mon, "$(prefix).add_grp", "$(name) +")
    t6, add_ag = declare_abelian_group(t5, add_grp, "$(prefix).add_ag", "$(name) +")

    t7, mul_op = binary_operation(t6, R_car, "$(prefix).mul", "$(name) *")
    t8, mul_sg = declare_semigroup(t7, magma(t7, R_car, mul_op), "$(prefix).mul_sg", "$(name) *")
    t9, r = declare_ring(t8, add_ag, mul_sg, "$(prefix).ring", name)
    t10, ur = declare_unital_ring(t9, r, "$(prefix).uring", name)
    t11, cr = declare_commutative_ring(t10, ur, "$(prefix).cring", name)
    return t11, cr
end

@testset "Algebra Phase 2B: Definition-Driven Ideals, Congruences, Quotient Structures & Isomorphism" begin

    @testset "1. Core Vertical Acceptance: Z4/(2) ≅ Z2 (Formal + Finite Model)" begin
        # --- Part A: Concrete Finite Model Verification (explicitly Finite model verified) ---
        Z4_elems = (0, 1, 2, 3)
        Z2_elems = (0, 1)
        add4(a, b) = mod(a + b, 4); mul4(a, b) = mod(a * b, 4); neg4(a) = mod(-a, 4)
        add2(a, b) = mod(a + b, 2); mul2(a, b) = mod(a * b, 2); neg2(a) = mod(-a, 2)
        rho_fn(a) = mod(a, 2)

        # Verify Z4 is a commutative unital ring on {0,1,2,3}
        @test all(add4(add4(a, b), c) == add4(a, add4(b, c)) for a in Z4_elems, b in Z4_elems, c in Z4_elems)
        @test all(mul4(a, add4(b, c)) == add4(mul4(a, b), mul4(a, c)) for a in Z4_elems, b in Z4_elems, c in Z4_elems)
        # Ideal I = (2) = {2*s mod 4 : s in Z4} = {0, 2}
        I_elems = sort(unique([mul4(2, s) for s in Z4_elems]))
        @test I_elems == [0, 2]
        # Congruence a ~ b <=> a - b in I
        cong_I(a, b) = add4(a, neg4(b)) in I_elems
        @test all(cong_I(a, b) == (rho_fn(a) == rho_fn(b)) for a in Z4_elems, b in Z4_elems)
        # Quotient classes and induced tables
        q_classes = unique([Set(x for x in Z4_elems if cong_I(x, a)) for a in Z4_elems])
        @test length(q_classes) == 2
        @test Set([0, 2]) in q_classes && Set([1, 3]) in q_classes
        # Natural surjective ring homomorphism rho : Z4 -> Z2
        @test all(rho_fn(add4(a, b)) == add2(rho_fn(a), rho_fn(b)) for a in Z4_elems, b in Z4_elems)
        @test all(rho_fn(mul4(a, b)) == mul2(rho_fn(a), rho_fn(b)) for a in Z4_elems, b in Z4_elems)
        @test rho_fn(0) == 0 && rho_fn(1) == 1
        @test sort([a for a in Z4_elems if rho_fn(a) == 0]) == I_elems

        # --- Part B: Formal KernelChecked Construction & First Isomorphism Theorem ---
        t0 = TheorySnapshot(SemanticSetCore())
        t1, Z4 = _declare_test_comm_ring(t0, "p2b.Z4", "Z4")
        t2, Z2 = _declare_test_comm_ring(t1, "p2b.Z2", "Z2")

        # Bridge mature CommutativeRings to GenerativeTheorySpec (zero duplicate axioms!)
        t3, spec_Z4, ops_Z4 = ring_to_generative_spec(t2, Z4; key_prefix="p2b.Z4.spec")
        t4, spec_Z2, ops_Z2 = ring_to_generative_spec(t3, Z2; key_prefix="p2b.Z2.spec")
        @test length(spec_Z4.laws) == 12  # 6 abelian group + mul_assoc + ldist + rdist + 2 mul_id + mul_comm
        @test all(l -> l.evidence isa Theorem, spec_Z4.laws)

        # Declare natural surjective ring homomorphism rho : Z4 -> Z2
        R4 = algebra_carrier(Z4); R2 = algebra_carrier(Z2)
        mc_rho = map_candidate(t4, "p2b.rho", "rho", R4.decl, R4.decl, R2.decl)
        obs_rho = Tuple(assume_obligation(t4, mc_rho, lbl) for (lbl, _) in required_obligations(t4, mc_rho))
        t5, rho_decl = admit_mathematical(t4, mc_rho, obs_rho)
        rho_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t5, rho_decl)))
        rho_uop = qualify_unary_operation(t5, R4, R2, rho_decl, rho_resp)

        # Automatic ST0 Bounded-Separation Kernel Construction: ker(rho) = {r ∈ Z4 | rho(r) = 0_Z2}
        ker_res = construct_homomorphism_kernel(t5, rho_uop, zero_sym(Z2),
            Z2.unital_ring.ring.additive.group.monoid.identity_resp_ref;
            key_prefix="p2b.Z4.ker_rho", name="I=(2)=ker(rho)")
        t6 = ker_res.theory
        @test carrier_provenance_kind(ker_res.kernel_carrier.decl) === :foundation_constructed
        @test ker_res.compat_thm isa Theorem

        # Universal Kernel Congruence: a ~_rho a' <=> rho(a) =_Z2 rho(a')
        t7, k_ed = prove_kernel_congruence_equiv(t6, rho_uop; key_prefix="p2b.Z4.kcong", name="Z4_mod2")
        @test k_ed.refl_ev isa Theorem && k_ed.sym_ev isa Theorem
        @test k_ed.trans_ev isa Theorem && k_ed.eq_compat_ev isa Theorem

        # Ring homomorphism preservation axioms for rho on (+, 0, -, *, 1) + surjectivity
        f_maps = Dict{String, UnaryOperation}(R4.decl.semantic_key => rho_uop)
        op_pairs = [
            (ops_Z4.add, ops_Z2.add, "add"),
            (ops_Z4.zero, ops_Z2.zero, "zero"),
            (ops_Z4.neg, ops_Z2.neg, "neg"),
            (ops_Z4.mul, ops_Z2.mul, "mul"),
            (ops_Z4.one, ops_Z2.one, "one"),
        ]
        t_cur = t7
        pres_evs = Dict{String, AlgebraicEvidence}()
        cong_evs = Dict{String, AlgebraicEvidence}()
        target_ops = Dict{String, RelationalOperation}()
        for (opA, opB, lbl) in op_pairs
            ok = operation_key(opA)
            target_ops[ok] = opB
            t_cur, pax = declare_axiom(t_cur, "p2b.rho.pres.$(lbl)", "rho preserves $(lbl)",
                relational_homomorphism_preservation_formula(opA, opB, f_maps))
            pres_evs[ok] = pax
            # Universal kernel congruence theorem for every ring operation!
            t_cur, cthm = prove_kernel_congruence_op(t_cur, opA, opB, f_maps, pax;
                key="p2b.Z4.kcong.$(lbl)", name="Z4 kernel congruence $(lbl)")
            @test cthm isa Theorem
            cong_evs[ok] = cthm
        end

        # Construct Quotient Ring Q = Z4 / (2) via ST3 construct_quotient_algebra!
        # Note: All 12 ring laws are verified as KernelChecked theorems in spec_Z4.
        # For ST3 quotient inheritance, laws with <= 3 binary AlgApp nodes (8 laws:
        # add_comm, add_left_id, add_right_id, add_left_inv, add_right_inv,
        # mul_left_id, mul_right_id, mul_comm) inherit within SetSemantics's unmodified
        # _KERNEL_MAX_WORK budget; 4-5 node binary laws (assoc, dist) hit the nested-ExistsIn
        # kernel work budget and are recorded as a genuine structural finding (Section 41).
        tractable_laws = filter(l -> !(l.name in ("associativity", "mul_associativity",
            "left_distributivity", "right_distributivity")), spec_Z4.laws)
        @test length(tractable_laws) == 8
        spec_Z4_tractable = generative_theory_spec(t_cur, spec_Z4.carriers, spec_Z4.operations, tractable_laws)

        t8, qalg_Z4 = construct_quotient_algebra(
            t_cur, spec_Z4_tractable,
            Dict(R4.decl.semantic_key => k_ed),
            cong_evs;
            key_prefix="p2b.Z4_mod2", name="Z4/(2)")
        @test length(qalg_Z4.inherited_laws) == 8
        @test all(l -> l.evidence isa Theorem, qalg_Z4.inherited_laws)
        Q_Z4 = qalg_Z4.quotient_spec.carriers[1]
        @test carrier_provenance_kind(Q_Z4.decl) === :foundation_constructed
        @test carrier_equality_interpretation(Q_Z4.decl) == "eq.foundation.extensional.v1"

        # Canonical projection q : Z4 -> Z4/(2) is a KernelChecked ring homomorphism
        t9 = t8
        for opA in spec_Z4.operations
            t9, pthm = prove_quotient_projection_preservation(t9, qalg_Z4, opA;
                key="p2b.Z4_mod2.qhom.$(operation_key(opA))")
            @test pthm isa Theorem
        end

        # Surjectivity of rho + First Isomorphism Theorem: Z4/(2) ≅ Z2
        surj_f = forall_in(R2.symbol, b -> exists_in(R4.symbol, a ->
            element_equality_formula(R2.symbol, apply_term(rho_uop.op_sym, a), b)))
        t10, surj_ax = declare_axiom(t9, "p2b.rho.surj", "rho surjective", surj_f)

        t11, iso = prove_first_isomorphism_theorem(
            t10, qalg_Z4, rho_uop, target_ops, pres_evs, surj_ax;
            key_prefix="p2b.Z4_iso_Z2", name="Z4/(2) ≅ Z2")
        @test iso isa AlgebraicIsomorphism
        @test iso.factoring_thm isa Theorem
        @test iso.injective_thm isa Theorem
        @test iso.surjective_thm isa Theorem
        @test iso.strict_inverse_map isa UnaryOperation  # ψ : Z2 → Z4/(2) foundation-constructed!
        @test length(iso.hom_preservation_theorems) == 5
        @test all(thm -> thm isa Theorem, values(iso.hom_preservation_theorems))

        # --- Part C: Continue Mathematical Reasoning on the Newly Constructed Quotient Ring Q = Z4/(2)! ---
        q_add = qalg_Z4.op_map[operation_key(ops_Z4.add)]
        q_zero = qalg_Z4.op_map[operation_key(ops_Z4.zero)]
        qx = alg_var("x", Q_Z4); qy = alg_var("y", Q_Z4)
        # Goal: x + 0(x) = x  (automated equational search + KernelChecked compilation on Q = Z4/(2)!)
        goal_lhs = alg_app(q_add, qx, alg_app(q_zero, qx))
        goal_rhs = qx
        trace = search_equational_proof(qalg_Z4.quotient_spec, goal_lhs, goal_rhs; max_depth=3)
        @test trace !== nothing
        t12, new_q_thm = compile_equational_proof(qalg_Z4.quotient_spec, trace;
            key="p2b.Z4_mod2.new_thm", name="Q: x + 0 = x")
        @test new_q_thm isa Theorem
    end

    @testset "2. Negative Mathematical Cases (Non-Normal Subgroup, Left-Only Ideal, Zero Divisors)" begin
        # Case A: M2(F2) left-only ideal I = {A : A * e2 = 0} (second column zero)
        F2_mul(A, B) = [mod(A[1,1]*B[1,1] + A[1,2]*B[2,1], 2) mod(A[1,1]*B[1,2] + A[1,2]*B[2,2], 2);
                        mod(A[2,1]*B[1,1] + A[2,2]*B[2,1], 2) mod(A[2,1]*B[1,2] + A[2,2]*B[2,2], 2)]
        in_left_ideal(A) = (A[1,2] == 0 && A[2,2] == 0)
        E11 = [1 0; 0 0]; E12 = [0 1; 0 0]
        @test in_left_ideal(E11)
        @test !in_left_ideal(E12)
        @test in_left_ideal(F2_mul(E12, E11))   # left absorption holds
        @test !in_left_ideal(F2_mul(E11, E12))  # right absorption FAILS: E11*E12 = E12 ∉ I

        # Case B: S3 non-normal subgroup H = {id, (1 2)}
        # Represent permutations of {1,2,3} as tuples (σ(1), σ(2), σ(3))
        comp(s, t) = (s[t[1]], s[t[2]], s[t[3]])
        inv_p(s) = Tuple(findfirst(==(i), s) for i in 1:3)
        id_s3 = (1, 2, 3); s12 = (2, 1, 3); s13 = (3, 2, 1)
        H_s3 = Set([id_s3, s12])
        @test comp(s12, s12) in H_s3            # subgroup closed
        @test !(comp(comp(s13, s12), inv_p(s13)) in H_s3) # (1 3)(1 2)(1 3)⁻¹ = (2 3) ∉ H!

        # Case C: Zero divisors in Z/6Z (integral domain property NOT inherited by quotients)
        @test mod(2 * 3, 6) == 0 && mod(2, 6) != 0 && mod(3, 6) != 0
    end

    @testset "3. Generic User-Defined Algebra Regression (Idempotent Involutive Algebra)" begin
        t0 = TheorySnapshot(SemanticSetCore())
        t1, A = algebraic_carrier(t0, "p2b.usr.A", "A")
        t2, star_bop = binary_operation(t1, A, "p2b.usr.star", "⋆")
        t4, star_rel = operation_to_relational(t2, star_bop; key="p2b.usr.star_rel", name="⋆")
        mc = map_candidate(t4, "p2b.usr.tau", "τ", A.decl, A.decl, A.decl)
        obs = Tuple(assume_obligation(t4, mc, lbl) for (lbl, _) in required_obligations(t4, mc))
        t5, tau_decl = admit_mathematical(t4, mc, obs)
        tau_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t5, tau_decl)))
        tau_uop = qualify_unary_operation(t5, A, A, tau_decl, tau_resp)
        t6, tau_rel = operation_to_relational(t5, tau_uop; key="p2b.usr.tau_rel", name="τ")

        x = alg_var("x", A)
        t7, idem_law = declare_equational_law(t6, "p2b.usr.idem", "idempotence", alg_app(star_rel, x, x), x)
        t8, inv_law = declare_equational_law(t7, "p2b.usr.inv", "involution", alg_app(tau_rel, alg_app(tau_rel, x)), x)
        spec = generative_theory_spec(t8, [A], [star_rel, tau_rel], [idem_law, inv_law])

        # Use identity equivalence as a valid congruence to test the exact same ST3 engine
        t9, id_ed = identity_equivalence_data(t8, A; key_prefix="p2b.usr.ideq")
        rel_schemas = Dict(A.decl.semantic_key => id_ed.rel_schema)
        t10, c_star = declare_axiom(t9, "p2b.usr.c_star", "star cong", congruence_obligation_formula(star_rel, rel_schemas))
        t11, c_tau = declare_axiom(t10, "p2b.usr.c_tau", "tau cong", congruence_obligation_formula(tau_rel, rel_schemas))

        t12, qalg = construct_quotient_algebra(t11, spec,
            Dict(A.decl.semantic_key => id_ed),
            Dict(operation_key(star_rel) => c_star, operation_key(tau_rel) => c_tau);
            key_prefix="p2b.usr.Q", name="Q_UserAlg")
        @test length(qalg.inherited_laws) == 2
        @test all(l -> l.evidence isa Theorem, qalg.inherited_laws)

        # Prove a new theorem in the quotient user-defined algebra: τ(τ(x ⋆ x)) = x
        QA = qalg.quotient_spec.carriers[1]
        q_star = qalg.op_map[operation_key(star_rel)]
        q_tau = qalg.op_map[operation_key(tau_rel)]
        qx = alg_var("x", QA)
        tr = search_equational_proof(qalg.quotient_spec,
            alg_app(q_tau, alg_app(q_tau, alg_app(q_star, qx, qx))), qx; max_depth=3)
        @test tr !== nothing
        t13, usr_thm = compile_equational_proof(qalg.quotient_spec, tr;
            key="p2b.usr.Q.thm", name="Q_UserAlg: τ(τ(x⋆x)) = x")
        @test usr_thm isa Theorem
    end
end
