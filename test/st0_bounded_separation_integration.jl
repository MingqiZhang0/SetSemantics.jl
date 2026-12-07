using Test
using SetSemantics
using Algebra

@testset "JMC-ST0: Bounded Separation & Constructed Carrier Integration" begin
    # =========================================================================
    # Case B (ST0-F Primary Vertical Experiment):
    # User defines algebra A = (S, {op}, {op(op(x)) = x}) and non-identity
    # endomorphism φ : S → S preserving op.
    # NO algebraic_carrier call for B! B is constructed by Bounded Separation.
    # =========================================================================
    t0 = TheorySnapshot()
    t1, S = algebraic_carrier(t0, "st0.S", "S")
    @test carrier_provenance_kind(S) === :assumed_set

    t2, op = unary_operation(t1, S, S, "st0.op", "op")
    t3, phi = unary_operation(t2, S, S, "st0.phi", "phi")

    # Law 1: op(op(x)) =_S x (involution)
    xS = alg_var("x", S)
    t4, law_inv = declare_equational_law(t3, "st0.op_inv", "op involution",
        alg_app(op, alg_app(op, xS)), xS)

    # Axiom 2: φ preserves op: ∀x∈S, φ(op(x)) =_S op(φ(x))
    pres_f = forall_in(S.symbol, x ->
        element_equality_formula(S.symbol,
            apply_term(phi.op_sym, apply_term(op.op_sym, x)),
            apply_term(op.op_sym, apply_term(phi.op_sym, x))))
    t5, pres_ax = declare_axiom(t4, "st0.phi_pres", "phi preserves op", pres_f)

    spec_A = generative_theory_spec(t5,
        AlgebraicCarrier[S], UniversalOperation[op], [law_inv])

    # Step 1: Automatically prove setoid compatibility of P(x) := φ(x) =_S x
    t6, compat_thm = prove_fixed_point_predicate_compatibility(t5, S, phi)
    @test compat_thm isa Theorem

    # Step 2: Construct B = {x ∈ S : φ(x) =_S x} via Bounded Separation (NO algebraic_carrier!)
    bs = construct_bounded_separation_subcarrier(
        t6, S,
        (x, ctx) -> fixed_point_predicate(S, phi, x; context=ctx),
        compat_thm,
        "st0.FixPhi", "Fix(phi)")
    t7 = bs.theory
    B = bs.sub_carrier
    inc_B = bs.inclusion

    @test carrier_provenance_kind(B) === :foundation_constructed
    @test B.decl isa SetSemantics._ConstructedCarrierDeclaration
    @test inc_B isa SubcarrierInclusion
    @test inc_B.sub_carrier == B
    @test inc_B.parent_carrier == S

    # Step 3: Automatically prove fixed-point closure of op on constructed B
    carrier_maps = Dict{String, UnaryOperation}(S.decl.semantic_key => phi)
    inclusions = Dict{String, SubcarrierInclusion}(S.decl.semantic_key => inc_B)
    sound_evs = Dict{String, AlgebraicEvidence}(S.decl.semantic_key => bs.soundness_axiom)
    comp_evs = Dict{String, AlgebraicEvidence}(S.decl.semantic_key => bs.completeness_axiom)

    t8, cl_thm = prove_fixed_point_closure(
        t7, op, carrier_maps, pres_ax, inclusions, sound_evs, comp_evs)
    @test cl_thm isa Theorem

    # Step 4 & 5: Construct induced relational subalgebra over constructed carrier B
    #             AND automatically inherit op_B(op_B(b)) =_B b!
    cl_evs = Dict{String, AlgebraicEvidence}(operation_key(op) => cl_thm)
    t9, sub_B = construct_relational_subalgebra(t8, spec_A, inclusions, cl_evs;
        key_prefix="st0.fix", inherit_laws=true)
    @test sub_B.status === :full_equational_theory_inherited
    @test length(sub_B.sub_spec.operations) == 1
    @test length(sub_B.sub_spec.laws) == 1
    @test sub_B.sub_spec.laws[1].evidence isa Theorem
    op_B = sub_B.op_map[operation_key(op)]
    @test op_B isa RelationalOperation

    # Step 6: Feed generated sub_spec into prove_equational_goal to prove a NEW theorem:
    #         op_B(op_B(op_B(b))) =_B op_B(b)
    bv = alg_var("b", B)
    lhs_new = alg_app(op_B, alg_app(op_B, alg_app(op_B, bv)))
    rhs_new = alg_app(op_B, bv)
    drv = prove_equational_goal(sub_B.sub_spec, lhs_new, rhs_new;
        compositional=true,
        key="st0.op_B_cube", name="op_B^3(b) = op_B(b)")
    @test drv.status === :kernel_checked
    @test drv.theorem isa Theorem
    t10 = drv.theory

    # =========================================================================
    # Case D (Recursive Separation): C = {b ∈ B : ψ(b) =_B b} over constructed B
    # =========================================================================
    t11, psi = unary_operation(t10, B, B, "st0.psi", "psi")
    t12, compat_psi = prove_fixed_point_predicate_compatibility(t11, B, psi)
    bs_C = construct_bounded_separation_subcarrier(
        t12, B,
        (b, ctx) -> fixed_point_predicate(B, psi, b; context=ctx),
        compat_psi,
        "st0.FixPsi", "Fix(psi)")
    @test carrier_provenance_kind(bs_C.sub_carrier) === :foundation_constructed
    @test bs_C.inclusion.parent_carrier == B
    @test bs_C.inclusion.sub_carrier == bs_C.sub_carrier

    # =========================================================================
    # Case C (Equalizer): E = {x ∈ S : phi(x) =_S op(x)}
    # =========================================================================
    t13, eq_compat = prove_equalizer_predicate_compatibility(t12, S, phi, op)
    bs_E = construct_bounded_separation_subcarrier(
        t13, S,
        (x, ctx) -> equalizer_predicate(S, phi, op, x; context=ctx),
        eq_compat,
        "st0.EqPhiOp", "Eq(phi, op)")
    @test carrier_provenance_kind(bs_E.sub_carrier) === :foundation_constructed
    @test bs_E.inclusion.parent_carrier == S

    # =========================================================================
    # Replay & Negative Verification in Algebra
    # =========================================================================
    # Formal TheoryBundle export rejects constructed carrier (no silent downgrade)
    @test_throws Exception encode_artifact(theory_bundle(t7))

    # Isolated replay recovers identical carrier and Algebra can re-qualify it
    encoded = SetSemantics._encode_bounded_separation_replay_artifact(bs.raw_result)
    prov = SetSemantics._st0_set_theory_provider()
    replayed = SetSemantics._replay_bounded_separation(t6, encoded, prov.capabilities, prov.issuers)
    B_replayed = qualified_carrier_from_declaration(replayed.theory, replayed.carrier)
    @test B_replayed.decl.digest == B.decl.digest
    @test carrier_provenance_kind(B_replayed) === :foundation_constructed

    # Unadmitted constructed carrier rejected by Algebra
    @test_throws Exception qualified_carrier_from_declaration(t6, B.decl)
end
