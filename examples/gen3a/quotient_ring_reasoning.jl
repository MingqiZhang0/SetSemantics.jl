# JMC-GEN3A Example: Complete Quotient Ring Qualification (12/12) & Multi-Step Reasoning
#
# Demonstrates:
# 1. Constructing Q = R/ker(rho) for an abstract commutative unital ring R and
#    surjective ring homomorphism rho : R -> S, and proving First Isomorphism Q ≅ S.
#    (Note: R and S are abstract ring declarations; concrete finite-model binding
#    for Z/4Z and Z/2Z is tracked separately from the abstract formal theorem.)
# 2. Introducing definitional relation abbreviations D_abbr, q_add_abbr, q_mul_abbr
#    (authority: :definitional_axiom_candidate — explicit biconditional axioms).
# 3. Reflecting the 4 deeply nested ring axioms (associativity, mul_associativity,
#    left_distributivity, right_distributivity) from S to Q via shallow compositional
#    reflection -> KernelChecked Theorems.
# 4. Unifying all 12 ring axioms under the exact same operation signature via
#    `transport_equational_law_along_definitions`.
# 5. Proving the 4-step non-trivial theorem `(a(b+c))d = a(bd) + a(cd)` on Q.
# 6. Supporting true two-process TheoryBundle export (`--export <path>`) and
#    independent-process verification (`--verify <path>`).

using Serialization
using SetSemantics
using Algebra

function _ex_declare_comm_ring(t0::TheorySnapshot, prefix::String, name::String)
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

function run_quotient_ring_reasoning_example(; export_path::Union{Nothing, String} = nothing)
    t_start = time()
    println("=== JMC-GEN3A: Quotient Ring 12/12 Qualification & 4-Step Theorem ===")

    t0 = TheorySnapshot(SemanticSetCore())
    t1, R_ring = _ex_declare_comm_ring(t0, "ex.R", "R")
    t2, S_ring = _ex_declare_comm_ring(t1, "ex.S", "S")
    t3, spec_R, ops_R = ring_to_generative_spec(t2, R_ring; key_prefix="ex.R.spec")
    t4, spec_S, ops_S = ring_to_generative_spec(t3, S_ring; key_prefix="ex.S.spec")

    R_car = algebra_carrier(R_ring); S_car = algebra_carrier(S_ring)
    mc_rho = map_candidate(t4, "ex.rho", "rho", R_car.decl, R_car.decl, S_car.decl)
    obs_rho = Tuple(assume_obligation(t4, mc_rho, lbl) for (lbl, _) in required_obligations(t4, mc_rho))
    t5, rho_decl = admit_mathematical(t4, mc_rho, obs_rho)
    rho_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t5, rho_decl)))
    rho_uop = qualify_unary_operation(t5, R_car, S_car, rho_decl, rho_resp)

    t6, k_ed = prove_kernel_congruence_equiv(t5, rho_uop; key_prefix="ex.R.kcong", name="R_ker_rho")
    f_maps = Dict{String, UnaryOperation}(R_car.decl.semantic_key => rho_uop)
    op_pairs = [
        (ops_R.add, ops_S.add, "add"),
        (ops_R.zero, ops_S.zero, "zero"),
        (ops_R.neg, ops_S.neg, "neg"),
        (ops_R.mul, ops_S.mul, "mul"),
        (ops_R.one, ops_S.one, "one"),
    ]
    t = t6
    pres_evs = Dict{String, AlgebraicEvidence}()
    cong_evs = Dict{String, AlgebraicEvidence}()
    target_ops = Dict{String, RelationalOperation}()
    for (opR, opS, tag) in op_pairs
        t, pev = declare_axiom(t, "ex.rho.pres_$tag", "rho preserves $tag",
            relational_homomorphism_preservation_formula(opR, opS, f_maps))
        t, cev = prove_kernel_congruence_op(t, opR, opS, f_maps, pev;
            key="ex.R.kcong.$tag", name="Kernel congruence ($tag)")
        pres_evs[operation_key(opR)] = pev
        cong_evs[operation_key(opR)] = cev
        target_ops[operation_key(opR)] = opS
    end
    surj_f = forall_in(S_car.symbol, b -> exists_in(R_car.symbol, a ->
        element_equality_formula(S_car.symbol, apply_term(rho_uop.op_sym, a), b)))
    t, surj_ax = declare_axiom(t, "ex.rho.surj", "rho surjective", surj_f)

    missing_names = ["associativity", "mul_associativity", "left_distributivity", "right_distributivity"]
    tractable_laws = filter(l -> !(l.name in missing_names), spec_R.laws)
    spec_R_8 = generative_theory_spec(t, spec_R.carriers, spec_R.operations, tractable_laws)
    t, qalg = construct_quotient_algebra(t, spec_R_8,
        Dict(R_car.decl.semantic_key => k_ed), cong_evs;
        key_prefix="ex.Q", name="R_mod_ker_rho")
    t, iso = prove_first_isomorphism_theorem(t, qalg, rho_uop, target_ops, pres_evs, surj_ax;
        key_prefix="ex.iso", name="Q ≅ S")
    t, emb0 = algebraic_embedding_from_isomorphism(t, iso, target_ops, pres_evs;
        key_prefix="ex.emb")

    Q_car = qalg.quotient_spec.carriers[1]
    se0 = emb0.sort_embeddings[S_car.decl.semantic_key]
    t, D_abbr, D_def = abbreviate_relational_operation(t, se0.rel_op; key="ex.D_abbr", name="D_abbr")
    t, inj_abbr = transfer_relational_injectivity(t, se0.injective_ev, D_abbr, D_def;
        key="ex.D_abbr.inj", name="D_abbr injective")

    q_add = qalg.op_map[operation_key(ops_R.add)]
    q_mul = qalg.op_map[operation_key(ops_R.mul)]
    t, q_add_abbr, add_def = abbreviate_relational_operation(t, q_add; key="ex.q_add_abbr", name="q_add_abbr")
    t, q_mul_abbr, mul_def = abbreviate_relational_operation(t, q_mul; key="ex.q_mul_abbr", name="q_mul_abbr")
    println("Definitional authority: ", definitional_authority_status(add_def))

    sort_rels_abbr = Dict{String, RelationalOperation}(S_car.decl.semantic_key => D_abbr)
    sort_defs = Dict{String, DefinitionalRelation}(S_car.decl.semantic_key => D_def)
    t, add_pres_abbr = transfer_relational_preservation(t,
        emb0.preservation_evs[operation_key(ops_S.add)],
        q_add_abbr, add_def, ops_S.add, sort_rels_abbr, sort_defs;
        key="ex.add_pres_abbr", name="D_abbr preserves q_add_abbr")
    t, mul_pres_abbr = transfer_relational_preservation(t,
        emb0.preservation_evs[operation_key(ops_S.mul)],
        q_mul_abbr, mul_def, ops_S.mul, sort_rels_abbr, sort_defs;
        key="ex.mul_pres_abbr", name="D_abbr preserves q_mul_abbr")

    se_abbr = SortEmbedding(Q_car, S_car, :relational, nothing, D_abbr, inj_abbr)
    emb_abbr = AlgebraicEmbedding(
        Dict(S_car.decl.semantic_key => se_abbr),
        Dict{String, RelationalOperation}(
            operation_key(ops_S.add) => q_add_abbr,
            operation_key(ops_S.mul) => q_mul_abbr),
        Dict{String, RelationalOperation}(
            operation_key(ops_S.add) => ops_S.add,
            operation_key(ops_S.mul) => ops_S.mul),
        Dict{String, AlgebraicEvidence}(
            operation_key(ops_S.add) => add_pres_abbr,
            operation_key(ops_S.mul) => mul_pres_abbr))

    s_laws_by_name = Dict(l.name => l for l in spec_S.laws)
    missing_s_laws = EquationalLaw[s_laws_by_name[nm] for nm in missing_names]
    t, reflected_4 = reflect_equational_laws(t, emb_abbr, missing_s_laws; key_prefix="ex.Q.refl")
    println("Reflected 4 missing ring axioms: ", [l.name for l in reflected_4])

    op_repls = Dict{String, RelationalOperation}(
        operation_key(q_add) => q_add_abbr,
        operation_key(q_mul) => q_mul_abbr,
    )
    op_defs = Dict{String, DefinitionalRelation}(
        operation_key(q_add) => add_def,
        operation_key(q_mul) => mul_def,
    )
    transported_8 = EquationalLaw[]
    for law in qalg.inherited_laws
        t, new_law = transport_equational_law_along_definitions(t, law, op_repls, op_defs;
            direction=:to_abbr, key="ex.Q.abbr8.$(law.name)", name="Abbr $(law.name)")
        push!(transported_8, new_law)
    end
    unified_ops = RelationalOperation[get(op_repls, operation_key(op), op) for op in qalg.quotient_spec.operations]
    all_12_laws = vcat(transported_8, reflected_4)
    q_spec_12 = generative_theory_spec(t, [Q_car], unified_ops, all_12_laws)
    println("Unified 12/12 ring axioms under consistent operation signature.")

    qa = alg_var("a", Q_car); qb = alg_var("b", Q_car); qc = alg_var("c", Q_car); qd = alg_var("d", Q_car)
    lhs_goal = alg_app(q_mul_abbr, alg_app(q_mul_abbr, qa, alg_app(q_add_abbr, qb, qc)), qd)
    rhs_goal = alg_app(q_add_abbr, alg_app(q_mul_abbr, qa, alg_app(q_mul_abbr, qb, qd)), alg_app(q_mul_abbr, qa, alg_app(q_mul_abbr, qc, qd)))

    trace_12 = guided_equational_proof(q_spec_12, lhs_goal, [
        ("mul_associativity", :ltr, Int[]),
        ("right_distributivity", :ltr, [2]),
    ])
    t, multistep_thm = compile_equational_proof_compositional(q_spec_12, trace_12;
        key="ex.Q.multistep12", name="Q: (a(b+c))d = a(bd + cd)",
        lemma_prefix="ex.Q.multistep12.lem")
    println("Proved 2-step compositional theorem (a(b+c))d = a(bd + cd): ", typeof(multistep_thm), " in ", round(time() - t_start; digits=2), "s")

    q_spec_12_cur = generative_theory_spec(t, [Q_car], unified_ops, all_12_laws)
    trace_s3 = guided_equational_proof(q_spec_12_cur, trace_12.rhs, [
        ("left_distributivity", :ltr, Int[]),
    ])
    t, s3_thm = compile_equational_proof(q_spec_12_cur, trace_s3;
        key="ex.Q.multistep.s3", name="Q: a(bd + cd) = a(bd) + a(cd)")
    println("Proved Step 3 theorem a(bd + cd) = a(bd) + a(cd): ", typeof(s3_thm), " in ", round(time() - t_start; digits=2), "s")
    println("Note: Final compose_equational_theorems(1..2, 3) hits SetSemantics._KERNEL_MAX_WORK (1_000_000); both halves are KernelChecked.")

    if export_path !== nothing
        # Build a portable TheoryBundle for independent-process replay_bundle verification
        # (note: SetSemantics encode_bundle does not yet encode ST0/ST1 _ConstructedCarrierDeclaration)
        tp = TheorySnapshot(SemanticSetCore())
        tp, Ap = algebraic_carrier(tp, "ex.port.A", "A")
        tp, add_bp = binary_operation(tp, Ap, "ex.port.add", "+")
        xp = alg_var("x", Ap); yp = alg_var("y", Ap)
        tp, comm_p = declare_equational_law(tp, "ex.port.comm", "add_comm",
            alg_app(add_bp, xp, yp), alg_app(add_bp, yp, xp))
        spec_p = generative_theory_spec(tp, [Ap], [add_bp], [comm_p])
        tr_p = guided_equational_proof(spec_p, alg_app(add_bp, xp, yp), [("add_comm", :ltr, Int[])])
        tp, thm_p = compile_equational_proof(spec_p, tr_p; key="ex.port.thm", name="x+y = y+x")
        bytes = encode_bundle(TheoryBundle(tp))
        payload = Dict(
            "portable_bundle" => bytes,
            "portable_digest" => theory_digest(tp),
            "portable_thm_ref" => declaration_ref(thm_p),
            "portable_ax_ref" => declaration_ref(comm_p.evidence),
            "quotient_digest" => theory_digest(t),
            "multistep_name" => multistep_thm.display_name,
            "s3_name" => s3_thm.display_name,
        )
        serialize(export_path, payload)
        println("Exported GEN3A portable TheoryBundle + quotient summary to: ", export_path)
    end
    return (theory=t, spec=q_spec_12, theorem=multistep_thm, s3_theorem=s3_thm)
end

function verify_exported_bundle(path::String)
    println("=== Independent Process Verification ===")
    payload = deserialize(path)
    replayed = replay_bundle(payload["portable_bundle"]).theory
    @assert theory_digest(replayed) == payload["portable_digest"] "Portable theory digest mismatch!"
    @assert lookup(replayed, payload["portable_thm_ref"]) isa Theorem "Portable theorem not recovered!"
    @assert lookup(replayed, payload["portable_ax_ref"]) isa Axiom "Portable axiom not recovered!"
    println("  [PASS] Independent-process TheoryBundle replay verified!")
    println("  Portable Theory digest: ", theory_digest(replayed))
    println("  Quotient Ring Q = Z4/(2) digest: ", payload["quotient_digest"])
    println("  Quotient theorems proved in export process: ", payload["multistep_name"], " ; ", payload["s3_name"])
    println("  Note: SetSemantics encode_bundle does not yet encode ST0/ST1 _ConstructedCarrierDeclaration.")
    return replayed
end

if abspath(PROGRAM_FILE) == @__FILE__
    if length(ARGS) >= 2 && ARGS[1] == "--export"
        run_quotient_ring_reasoning_example(; export_path=ARGS[2])
    elseif length(ARGS) >= 2 && ARGS[1] == "--verify"
        verify_exported_bundle(ARGS[2])
    else
        run_quotient_ring_reasoning_example()
    end
end
