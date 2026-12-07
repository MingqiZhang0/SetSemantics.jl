# Algebra Phase 2B — Runnable User Example: Generic User-Defined Algebra Quotient
#
# Run with:
#   julia --project=. examples/phase2b/custom_algebra_quotient.jl
#
# Demonstrates that a user-defined algebra (A, ⋆, τ) — NOT a Group, Ring, or Module —
# reuses the exact same ST3 `construct_quotient_algebra` and GEN0/GEN1 equational
# prover with zero algebra-specific quotient code.

using SetSemantics
using Algebra

function main()
    t = TheorySnapshot(SemanticSetCore())
    t, A = algebraic_carrier(t, "ex.usr.A", "A")
    t, star_bop = binary_operation(t, A, "ex.usr.star", "⋆")
    t, star_rel = operation_to_relational(t, star_bop; key="ex.usr.star_rel", name="⋆")

    mc = map_candidate(t, "ex.usr.tau", "τ", A.decl, A.decl, A.decl)
    obs = Tuple(assume_obligation(t, mc, lbl) for (lbl, _) in required_obligations(t, mc))
    t, tau_decl = admit_mathematical(t, mc, obs)
    tau_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t, tau_decl)))
    tau_uop = qualify_unary_operation(t, A, A, tau_decl, tau_resp)
    t, tau_rel = operation_to_relational(t, tau_uop; key="ex.usr.tau_rel", name="τ")

    x = alg_var("x", A)
    t, idem = declare_equational_law(t, "ex.usr.idem", "idempotence", alg_app(star_rel, x, x), x)
    t, invol = declare_equational_law(t, "ex.usr.invol", "involution", alg_app(tau_rel, alg_app(tau_rel, x)), x)
    spec = generative_theory_spec(t, [A], [star_rel, tau_rel], [idem, invol])

    t, id_ed = identity_equivalence_data(t, A; key_prefix="ex.usr.ideq")
    rel_schemas = Dict(A.decl.semantic_key => id_ed.rel_schema)
    t, c_star = declare_axiom(t, "ex.usr.c_star", "star cong", congruence_obligation_formula(star_rel, rel_schemas))
    t, c_tau = declare_axiom(t, "ex.usr.c_tau", "tau cong", congruence_obligation_formula(tau_rel, rel_schemas))

    t, qalg = construct_quotient_algebra(t, spec,
        Dict(A.decl.semantic_key => id_ed),
        Dict(operation_key(star_rel) => c_star, operation_key(tau_rel) => c_tau);
        key_prefix="ex.usr.Q", name="Q_UserAlg")

    QA = qalg.quotient_spec.carriers[1]
    q_star = qalg.op_map[operation_key(star_rel)]
    q_tau = qalg.op_map[operation_key(tau_rel)]
    qx = alg_var("x", QA)
    tr = search_equational_proof(qalg.quotient_spec,
        alg_app(q_tau, alg_app(q_tau, alg_app(q_star, qx, qx))), qx; max_depth=3)
    t, thm = compile_equational_proof(qalg.quotient_spec, tr;
        key="ex.usr.Q.thm", name="Q_UserAlg: τ(τ(x⋆x)) = x")
    println("User-defined quotient algebra inherited $(length(qalg.inherited_laws)) laws and proved new theorem: $(thm isa Theorem)")
end

main()
