# JMC-GEN3A Example 1: Generic Equational Reflection
#
# Demonstrates reflecting pure equational identities (and quasi-identities)
# from a target algebra B to a source algebra A along an injective
# operation-preserving embedding (both UnaryOperation and RelationalOperation).

using SetSemantics
using Algebra

function run_equational_reflection_example()
    th = TheorySnapshot(SemanticSetCore())
    th, A = algebraic_carrier(th, "ex.refl.A", "A")
    th, B = algebraic_carrier(th, "ex.refl.B", "B")
    th, opA_b = binary_operation(th, A, "ex.refl.opA", "⋆_A")
    th, opA = operation_to_relational(th, opA_b; key="ex.refl.opA_rel", name="⋆_A")
    th, opB_b = binary_operation(th, B, "ex.refl.opB", "⋆_B")
    th, opB = operation_to_relational(th, opB_b; key="ex.refl.opB_rel", name="⋆_B")

    # Associativity verified in B
    xb = alg_var("x", B); yb = alg_var("y", B); zb = alg_var("z", B)
    th, assoc_B = declare_equational_law(th, "ex.refl.assoc_B", "assoc",
        alg_app(opB, alg_app(opB, xb, yb), zb),
        alg_app(opB, xb, alg_app(opB, yb, zb)))

    # Injective homomorphism f : A -> B
    mc_f = map_candidate(th, "ex.refl.f", "f", A.decl, A.decl, B.decl)
    obs_f = Tuple(assume_obligation(th, mc_f, lbl) for (lbl, _) in required_obligations(th, mc_f))
    th, f_decl = admit_mathematical(th, mc_f, obs_f)
    f_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(th, f_decl)))
    f_uop = qualify_unary_operation(th, A, B, f_decl, f_resp)

    th, inj_f = declare_axiom(th, "ex.refl.f_inj", "f injective",
        injective_map_formula(A.symbol, B.symbol, f_uop.op_sym))
    f_maps = Dict{String, UnaryOperation}(A.decl.semantic_key => f_uop)
    th, pres_f = declare_axiom(th, "ex.refl.f_pres", "f preserves ⋆",
        relational_homomorphism_preservation_formula(opA, opB, f_maps))

    se = sort_embedding(th, f_uop, inj_f)
    emb = algebraic_embedding(th, [se], [(opA, opB)],
        Dict{String, AlgebraicEvidence}(operation_key(opB) => pres_f))

    th, assoc_A_thm = reflect_equational_identity(th, emb, assoc_B;
        key="ex.refl.assoc_A", name="Reflected associativity in A")
    println("Reflected associativity in A: ", assoc_A_thm.semantic_key, " (", typeof(assoc_A_thm), ")")
    return (th, assoc_A_thm)
end

if abspath(PROGRAM_FILE) == @__FILE__
    run_equational_reflection_example()
end
