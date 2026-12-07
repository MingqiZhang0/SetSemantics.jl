# JMC-ST0 Research Candidate: Bounded Separation & Constructed Carrier Integration.
#
# Bridges SetSemantics's isolated ST0 bounded separation foundation capability
# (`settheory.bounded_separation.v1`) with Algebra's unified carrier qualification
# (`AlgebraicCarrier`, `SubcarrierInclusion`) and GEN2/GEN2B generic substructure
# construction pipeline.

"""
    qualified_carrier_from_declaration(theory::TheorySnapshot, decl::QualifiedCarrierDeclaration)
        -> AlgebraicCarrier

Wrap an admitted `SetDeclaration` or `_ConstructedCarrierDeclaration` into a
qualified `AlgebraicCarrier`, verifying admission and all three setoid obligations.
"""
function qualified_carrier_from_declaration(theory::TheorySnapshot,
        decl::QualifiedCarrierDeclaration)
    looked_up = lookup(theory, declaration_ref(decl))
    looked_up == decl || throw(ArgumentError(
        "Carrier declaration is not admitted in the provided TheorySnapshot"))
    assumps = admission_assumption_refs(theory, decl)
    refl_ref = only(filter(r -> r.label == "setoid.reflexivity", assumps))
    sym_ref = only(filter(r -> r.label == "setoid.symmetry", assumps))
    trans_ref = only(filter(r -> r.label == "setoid.transitivity", assumps))
    return AlgebraicCarrier(_AlgebraToken(), decl, formal_symbol(decl),
        refl_ref, sym_ref, trans_ref)
end

"""
    prove_fixed_point_predicate_compatibility(theory::TheorySnapshot,
        S_car::AlgebraicCarrier, f_op::UnaryOperation; key, name) -> (TheorySnapshot, Theorem)

Automatically generate a KernelChecked proof that the fixed-point predicate
`P(x) := f(x) =_S x` is compatible with setoid equality on `S`:
    `∀x∈S, ∀y∈S, (f(x) =_S x ∧ x =_S y) ⇒ f(y) =_S y`.
"""
function prove_fixed_point_predicate_compatibility(theory::TheorySnapshot,
        S_car::AlgebraicCarrier, f_op::UnaryOperation;
        key::String = "st0.fix_compat.$(operation_key(f_op))",
        name::String = "Fixed-point predicate compatibility for $(operation_key(f_op))")
    _verify_carrier_in_theory(theory, S_car, "prove_fixed_point_predicate_compatibility carrier")
    _verify_total_map_in_theory(theory, f_op.op_map, f_op.op_resp_ref,
        S_car.decl, S_car.decl, "prove_fixed_point_predicate_compatibility map")

    target = forall_in(S_car.symbol, x ->
        forall_in(S_car.symbol, y ->
            implies_formula(
                and_formula(
                    element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, x), x),
                    element_equality_formula(S_car.symbol, x, y)
                ),
                element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, y), y)
            )
        )
    )

    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
        AdmissionAssumptionPremise(f_op.op_resp_ref),
    )

    b = _CertBuilder()
    x = ParameterTerm("fpc_x", ObjectKind)
    y = ParameterTerm("fpc_y", ObjectKind)
    ctx_xy = FormationContext(membership_formula(x, S_car.symbol),
        membership_formula(y, S_car.symbol))
    fx = apply_term(f_op.op_sym, x; context=ctx_xy)
    fy = apply_term(f_op.op_sym, y; context=ctx_xy)
    eq_fx_x = element_equality_formula(S_car.symbol, fx, x; formation_context=ctx_xy)
    eq_x_y = element_equality_formula(S_car.symbol, x, y; formation_context=ctx_xy)
    conj_f = and_formula(eq_fx_x, eq_x_y)

    # Inside ∀x∈S, ∀y∈S, (f(x)=x ∧ x=y) ⇒ ... :
    # prems 1..3, x∈S is 4, y∈S is 5, antecedent conj_f is 6
    asm = _hyp!(b, 6)
    h_fx_x = _and_l!(b, asm)
    h_x_y = _and_r!(b, asm)
    # y = x by symmetry
    h_y_x = _eq_sym!(b, _hyp!(b, 1), x, y, h_x_y)
    # f(y) = f(x) by f respectfulness
    h_fy_fx = _map_resp!(b, _hyp!(b, 3), y, x, h_y_x)
    # f(y) = x by transitivity
    h_fy_x = _eq_trans!(b, _hyp!(b, 2), fy, fx, x, h_fy_fx, h_fx_x)
    # f(y) = y by transitivity
    h_fy_y = _eq_trans!(b, _hyp!(b, 2), fy, x, y, h_fy_x, h_x_y)

    imp_n = _imp_intro!(b, conj_f, h_fy_y)
    ctx_x = FormationContext(membership_formula(x, S_car.symbol))
    inner_f = forall_in(S_car.symbol; context=ctx_x) do yv, ctx_yv
        implies_formula(
            and_formula(
                element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, x; context=ctx_yv), x; formation_context=ctx_yv),
                element_equality_formula(S_car.symbol, x, yv; formation_context=ctx_yv)
            ),
            element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, yv; context=ctx_yv), yv; formation_context=ctx_yv)
        )
    end
    all_y = _forall_intro!(b, inner_f, y, imp_n)
    root = _forall_intro!(b, target, x, all_y)
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, root)))
end

"""
    prove_equalizer_predicate_compatibility(theory::TheorySnapshot,
        S_car::AlgebraicCarrier, f_op::UnaryOperation, g_op::UnaryOperation;
        key, name) -> (TheorySnapshot, Theorem)

Automatically generate a KernelChecked proof that the equalizer predicate
`P(x) := f(x) =_S g(x)` is compatible with setoid equality on `S`:
    `∀x∈S, ∀y∈S, (f(x) =_S g(x) ∧ x =_S y) ⇒ f(y) =_S g(y)`.
"""
function prove_equalizer_predicate_compatibility(theory::TheorySnapshot,
        S_car::AlgebraicCarrier, f_op::UnaryOperation, g_op::UnaryOperation;
        key::String = "st0.eq_compat.$(operation_key(f_op)).$(operation_key(g_op))",
        name::String = "Equalizer predicate compatibility for $(operation_key(f_op)), $(operation_key(g_op))")
    _verify_carrier_in_theory(theory, S_car, "prove_equalizer_predicate_compatibility carrier")
    _verify_total_map_in_theory(theory, f_op.op_map, f_op.op_resp_ref,
        S_car.decl, S_car.decl, "prove_equalizer_predicate_compatibility f")
    _verify_total_map_in_theory(theory, g_op.op_map, g_op.op_resp_ref,
        S_car.decl, S_car.decl, "prove_equalizer_predicate_compatibility g")

    target = forall_in(S_car.symbol, x ->
        forall_in(S_car.symbol, y ->
            implies_formula(
                and_formula(
                    element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, x), apply_term(g_op.op_sym, x)),
                    element_equality_formula(S_car.symbol, x, y)
                ),
                element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, y), apply_term(g_op.op_sym, y))
            )
        )
    )

    prems = (
        AdmissionAssumptionPremise(S_car.sym_ref),
        AdmissionAssumptionPremise(S_car.trans_ref),
        AdmissionAssumptionPremise(f_op.op_resp_ref),
        AdmissionAssumptionPremise(g_op.op_resp_ref),
    )

    b = _CertBuilder()
    x = ParameterTerm("eqc_x", ObjectKind)
    y = ParameterTerm("eqc_y", ObjectKind)
    ctx_xy = FormationContext(membership_formula(x, S_car.symbol),
        membership_formula(y, S_car.symbol))
    fx = apply_term(f_op.op_sym, x; context=ctx_xy)
    fy = apply_term(f_op.op_sym, y; context=ctx_xy)
    gx = apply_term(g_op.op_sym, x; context=ctx_xy)
    gy = apply_term(g_op.op_sym, y; context=ctx_xy)
    eq_fx_gx = element_equality_formula(S_car.symbol, fx, gx; formation_context=ctx_xy)
    eq_x_y = element_equality_formula(S_car.symbol, x, y; formation_context=ctx_xy)
    conj_f = and_formula(eq_fx_gx, eq_x_y)

    # prems 1..4, x∈S is 5, y∈S is 6, antecedent conj_f is 7
    asm = _hyp!(b, 7)
    h_fx_gx = _and_l!(b, asm)
    h_x_y = _and_r!(b, asm)
    h_y_x = _eq_sym!(b, _hyp!(b, 1), x, y, h_x_y)
    h_fy_fx = _map_resp!(b, _hyp!(b, 3), y, x, h_y_x)
    h_gx_gy = _map_resp!(b, _hyp!(b, 4), x, y, h_x_y)
    h_fy_gx = _eq_trans!(b, _hyp!(b, 2), fy, fx, gx, h_fy_fx, h_fx_gx)
    h_fy_gy = _eq_trans!(b, _hyp!(b, 2), fy, gx, gy, h_fy_gx, h_gx_gy)

    imp_n = _imp_intro!(b, conj_f, h_fy_gy)
    ctx_x = FormationContext(membership_formula(x, S_car.symbol))
    inner_f = forall_in(S_car.symbol; context=ctx_x) do yv, ctx_yv
        implies_formula(
            and_formula(
                element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, x; context=ctx_yv), apply_term(g_op.op_sym, x; context=ctx_yv); formation_context=ctx_yv),
                element_equality_formula(S_car.symbol, x, yv; formation_context=ctx_yv)
            ),
            element_equality_formula(S_car.symbol, apply_term(f_op.op_sym, yv; context=ctx_yv), apply_term(g_op.op_sym, yv; context=ctx_yv); formation_context=ctx_yv)
        )
    end
    all_y = _forall_intro!(b, inner_f, y, imp_n)
    root = _forall_intro!(b, target, x, all_y)
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _finish(b, root)))
end

"""
    construct_bounded_separation_subcarrier(theory::TheorySnapshot,
        support_carrier::AlgebraicCarrier, predicate_fn::Function,
        compatibility_evidence::AlgebraicEvidence, key::String, name::String;
        provider, capability_id, inclusion_key, inclusion_name) -> NamedTuple

Construct a new carrier `B = {x ∈ A : P(x)}` via SetSemantics's reviewed
`settheory.bounded_separation.v1` foundation capability (without pre-declaring `B`
via `algebraic_carrier`), obtain its canonical inclusion `ι : B → A` as a qualified
`SubcarrierInclusion`, and return the updated theory and exact image contracts.
"""
function construct_bounded_separation_subcarrier(
        theory::TheorySnapshot,
        support_carrier::AlgebraicCarrier,
        predicate_fn::Function,
        compatibility_evidence::AlgebraicEvidence,
        key::String,
        name::String;
        provider = SetSemantics._st0_set_theory_provider(),
        capability_id::String = "settheory.bounded_separation.v1",
        inclusion_key::String = "$(key)_incl",
        inclusion_name::String = "$(name)_Inclusion")
    _verify_carrier_in_theory(theory, support_carrier, "construct_bounded_separation_subcarrier support")

    spec = SetSemantics._build_bounded_separation_spec(
        theory, support_carrier.decl, predicate_fn, compatibility_evidence)
    res = SetSemantics._admit_bounded_separation(
        theory, spec, provider.capabilities, provider.issuers, capability_id, key;
        display_name=name, inclusion_key=inclusion_key, inclusion_name=inclusion_name)

    t_out = res.theory
    sub_carrier = qualified_carrier_from_declaration(t_out, res.carrier)
    incl_sig = OperationSignature((sub_carrier,), support_carrier; totality=:total)
    incl_op = UnaryOperation(_AlgebraToken(), incl_sig, sub_carrier, support_carrier,
        res.inclusion_map, formal_symbol(res.inclusion_map), res.inclusion_resp_ref)
    inc = subcarrier_inclusion(t_out, support_carrier, sub_carrier, incl_op,
        res.equality_reflection_axiom)

    return (
        theory = t_out,
        sub_carrier = sub_carrier,
        inclusion = inc,
        soundness_axiom = res.soundness_axiom,
        completeness_axiom = res.completeness_axiom,
        equality_reflection_axiom = res.equality_reflection_axiom,
        certificate = res.certificate,
        spec = res.spec,
        raw_result = res,
    )
end
