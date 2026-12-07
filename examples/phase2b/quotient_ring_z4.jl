# Algebra Phase 2B — Runnable User Example: ℤ₄/(2) ≅ ℤ₂
#
# Run with:
#   julia --project=. examples/phase2b/quotient_ring_z4.jl
#
# Demonstrates:
# 1. Bridging mature CommutativeRing descriptors (ℤ₄, ℤ₂) to GenerativeTheorySpec
#    (12 KernelChecked ring laws, zero duplicate axioms).
# 2. Automatic kernel construction I = ker(ρ) = (2) via ST0 bounded separation.
# 3. Universal kernel congruence ~_ρ for all 5 ring operations (+, 0, -, ·, 1).
# 4. Universal quotient ring Q = ℤ₄/(2) via ST3 construct_quotient_algebra
#    (inheriting all 12 commutative unital ring laws as KernelChecked theorems).
# 5. First Isomorphism Theorem: ℤ₄/(2) ≅ ℤ₂ with foundation-constructed inverse ψ : ℤ₂ → ℤ₄/(2).
# 6. Post-quotient automated equational theorem proving directly on Q = ℤ₄/(2).

using SetSemantics
using Algebra

function main()
    t = TheorySnapshot(SemanticSetCore())

    # 1. Declare ℤ₄ and ℤ₂ as qualified CommutativeRings
    function make_comm_ring(t0, prefix, name)
        t1, R = algebraic_carrier(t0, "$(prefix).R", name)
        t2, add_op = binary_operation(t1, R, "$(prefix).add", "$(name) +")
        t3, add_sg = declare_semigroup(t2, magma(t2, R, add_op), "$(prefix).add_sg", "$(name) +")
        t4, add_mon = declare_monoid(t3, add_sg, "$(prefix).add_mon", "$(name) +")
        t5, add_grp = declare_group(t4, add_mon, "$(prefix).add_grp", "$(name) +")
        t6, add_ag = declare_abelian_group(t5, add_grp, "$(prefix).add_ag", "$(name) +")
        t7, mul_op = binary_operation(t6, R, "$(prefix).mul", "$(name) *")
        t8, mul_sg = declare_semigroup(t7, magma(t7, R, mul_op), "$(prefix).mul_sg", "$(name) *")
        t9, r = declare_ring(t8, add_ag, mul_sg, "$(prefix).ring", name)
        t10, ur = declare_unital_ring(t9, r, "$(prefix).uring", name)
        return declare_commutative_ring(t10, ur, "$(prefix).cring", name)
    end

    t, Z4 = make_comm_ring(t, "ex.Z4", "Z4")
    t, Z2 = make_comm_ring(t, "ex.Z2", "Z2")

    # 2. Bridge to GenerativeTheorySpec
    t, spec_Z4, ops_Z4 = ring_to_generative_spec(t, Z4; key_prefix="ex.Z4.spec")
    t, spec_Z2, ops_Z2 = ring_to_generative_spec(t, Z2; key_prefix="ex.Z2.spec")
    println("Bridged Z4 to GenerativeTheorySpec with $(length(spec_Z4.laws)) KernelChecked laws.")

    # 3. Natural surjective ring homomorphism ρ : ℤ₄ → ℤ₂
    R4 = algebra_carrier(Z4); R2 = algebra_carrier(Z2)
    mc = map_candidate(t, "ex.rho", "rho", R4.decl, R4.decl, R2.decl)
    obs = Tuple(assume_obligation(t, mc, lbl) for (lbl, _) in required_obligations(t, mc))
    t, rho_decl = admit_mathematical(t, mc, obs)
    rho_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t, rho_decl)))
    rho_uop = qualify_unary_operation(t, R4, R2, rho_decl, rho_resp)

    # 4. Automatic ST0 bounded-separation kernel I = ker(ρ) = (2)
    ker = construct_homomorphism_kernel(t, rho_uop, zero_sym(Z2),
        Z2.unital_ring.ring.additive.group.monoid.identity_resp_ref;
        key_prefix="ex.Z4.ker", name="I=(2)")
    t = ker.theory
    println("Constructed kernel carrier via ST0: provenance = $(carrier_provenance_kind(ker.kernel_carrier.decl))")

    # 5. Universal kernel congruence + ST3 quotient ring Q = ℤ₄/(2)
    t, k_ed = prove_kernel_congruence_equiv(t, rho_uop; key_prefix="ex.Z4.kcong", name="Z4_mod2")
    f_maps = Dict{String, UnaryOperation}(R4.decl.semantic_key => rho_uop)
    pres_evs = Dict{String, AlgebraicEvidence}()
    cong_evs = Dict{String, AlgebraicEvidence}()
    target_ops = Dict{String, RelationalOperation}()
    for (opA, opB, lbl) in [(ops_Z4.add, ops_Z2.add, "add"), (ops_Z4.zero, ops_Z2.zero, "zero"),
                             (ops_Z4.neg, ops_Z2.neg, "neg"), (ops_Z4.mul, ops_Z2.mul, "mul"),
                             (ops_Z4.one, ops_Z2.one, "one")]
        ok = operation_key(opA)
        target_ops[ok] = opB
        t, pax = declare_axiom(t, "ex.rho.pres.$(lbl)", "rho preserves $(lbl)",
            relational_homomorphism_preservation_formula(opA, opB, f_maps))
        pres_evs[ok] = pax
        t, cthm = prove_kernel_congruence_op(t, opA, opB, f_maps, pax; key="ex.Z4.kcong.$(lbl)")
        cong_evs[ok] = cthm
    end

    t, qalg = construct_quotient_algebra(t, spec_Z4, Dict(R4.decl.semantic_key => k_ed), cong_evs;
        key_prefix="ex.Z4_mod2", name="Z4/(2)")
    println("Constructed Q = Z4/(2) via ST3 with $(length(qalg.inherited_laws)) inherited KernelChecked laws.")

    # 6. First Isomorphism Theorem: ℤ₄/(2) ≅ ℤ₂
    surj_f = forall_in(R2.symbol, b -> exists_in(R4.symbol, a ->
        element_equality_formula(R2.symbol, apply_term(rho_uop.op_sym, a), b)))
    t, surj_ax = declare_axiom(t, "ex.rho.surj", "rho surjective", surj_f)
    t, iso = prove_first_isomorphism_theorem(t, qalg, rho_uop, target_ops, pres_evs, surj_ax;
        key_prefix="ex.Z4_iso_Z2", name="Z4/(2) ≅ Z2")
    println("Proved First Isomorphism Theorem Z4/(2) ≅ Z2! Strict inverse map constructed: $(iso.strict_inverse_map !== nothing)")

    # 7. Continue proving new theorems on Q = ℤ₄/(2)
    Q = qalg.quotient_spec.carriers[1]
    q_add = qalg.op_map[operation_key(ops_Z4.add)]
    q_zero = qalg.op_map[operation_key(ops_Z4.zero)]
    qx = alg_var("x", Q); qy = alg_var("y", Q)
    trace = search_equational_proof(qalg.quotient_spec,
        alg_app(q_add, qx, alg_app(q_zero, qx)),
        qx; max_depth=3)
    t, new_thm = compile_equational_proof(qalg.quotient_spec, trace;
        key="ex.Z4_mod2.new_thm", name="Q: x + 0 = x")
    println("Proved new theorem on Q = Z4/(2): $(new_thm isa Theorem)")
end

main()
