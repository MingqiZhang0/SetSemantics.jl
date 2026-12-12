# Algebra Phase 4A — Formal KernelChecked Module Theorems & ST0/ST1 Longitudinal Constructions.
#
# Reuses Phase 2A (`LeftModule`, `RightModule`, `Bimodule`, `ModuleHomomorphism`,
# `prove_module_zero_scalar` MT1, `prove_module_zero_vector` MT2),
# Phase 1B (`prove_homomorphism_preserves_identity`, `prove_homomorphism_preserves_inverse`,
# `prove_homomorphism_composition`), Phase 2B (`construct_homomorphism_kernel`),
# and ST1 (`construct_cartesian_product_carrier`).
#
# Every theorem here is verified by `SetSemantics.checked_proof` (`KernelChecked`).
# No finite-model checks or computational results are ever upgraded to `KernelChecked`.

# ---------------------------------------------------------------------------
# T1 & T2: Module Homomorphism Preserves Zero & Additive Inverse
# ---------------------------------------------------------------------------

"""
    prove_module_hom_preserves_zero(theory::TheorySnapshot, mh::ModuleHomomorphism,
        add_N_lcancel::Theorem; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: for any `ModuleHomomorphism` `f : M → N`, `f(0_M) =_N 0_N`.
Reuses `prove_homomorphism_preserves_identity` on `mh.additive_hom`.
"""
function prove_module_hom_preserves_zero(
        theory::TheorySnapshot,
        mh::ModuleHomomorphism,
        add_N_lcancel::Theorem;
        key::String = "$(mh.additive_hom.map_decl.semantic_key).mod_preserves_zero",
        name::String = "Module homomorphism preserves zero")
    _verify_module_homomorphism_in_theory(theory, mh, "prove_module_hom_preserves_zero")
    return prove_homomorphism_preserves_identity(theory, mh.additive_hom, add_N_lcancel; key=key, name=name)
end

"""
    prove_module_hom_preserves_neg(theory::TheorySnapshot, mh::ModuleHomomorphism,
        pres_zero_thm::Theorem, inv_uniq_N::Theorem; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: for any `ModuleHomomorphism` `f : M → N`, `f(-m) =_N -f(m)`.
Reuses `prove_homomorphism_preserves_inverse` on `mh.additive_hom`.
"""
function prove_module_hom_preserves_neg(
        theory::TheorySnapshot,
        mh::ModuleHomomorphism,
        pres_zero_thm::Theorem,
        inv_uniq_N::Theorem;
        key::String = "$(mh.additive_hom.map_decl.semantic_key).mod_preserves_neg",
        name::String = "Module homomorphism preserves negation")
    _verify_module_homomorphism_in_theory(theory, mh, "prove_module_hom_preserves_neg")
    return prove_homomorphism_preserves_inverse(theory, mh.additive_hom, pres_zero_thm, inv_uniq_N; key=key, name=name)
end

# ---------------------------------------------------------------------------
# T3: Composition of Module Homomorphisms Preserves Scalar Action
# ---------------------------------------------------------------------------

"""
    prove_module_hom_composition_scalar(theory::TheorySnapshot,
        mh_f::ModuleHomomorphism, mh_g::ModuleHomomorphism,
        h_map::MapDeclaration, h_resp_ref::AdmissionAssumptionRef,
        comp_ev::AlgebraicEvidence; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: if `f : M → N` and `g : N → P` are `LeftModule` homomorphisms
over the same ring `R`, and `h : M → P` satisfies `∀m∈M, h(m) =_P g(f(m))`, then `h`
preserves scalar multiplication: `scalar_preservation_formula(M.action, P.action, h_sym)`.
"""
function prove_module_hom_composition_scalar(
        theory::TheorySnapshot,
        mh_f::ModuleHomomorphism,
        mh_g::ModuleHomomorphism,
        h_map::MapDeclaration,
        h_resp_ref::AdmissionAssumptionRef,
        comp_ev::AlgebraicEvidence;
        key::String = "$(h_map.semantic_key).comp_preserves_scalar",
        name::String = "Module homomorphism composition preserves scalar action")
    _verify_module_homomorphism_in_theory(theory, mh_f, "prove_module_hom_composition_scalar f")
    _verify_module_homomorphism_in_theory(theory, mh_g, "prove_module_hom_composition_scalar g")
    M = mh_f.domain_module
    N = mh_f.codomain_module
    P = mh_g.codomain_module
    structure_identity(N) == structure_identity(mh_g.domain_module) ||
        throw(ArgumentError("Composition intermediate module mismatch"))

    R_car = algebra_carrier(M.scalar_ring)
    M_car = algebra_carrier(M.additive)
    N_car = algebra_carrier(N.additive)
    P_car = algebra_carrier(P.additive)
    _verify_total_map_in_theory(theory, h_map, h_resp_ref, M_car.decl, P_car.decl, "h")

    f_sym = mh_f.additive_hom.map_sym
    g_sym = mh_g.additive_hom.map_sym
    h_sym = formal_symbol(h_map)
    comp_formula = map_composition_formula(M_car.symbol, P_car.symbol, f_sym, g_sym, h_sym)
    _verify_evidence(theory, comp_ev, comp_formula, "h = g ∘ f composition")

    actM = M.action; actN = N.action; actP = P.action
    PM = actM.presentation.product_carrier.symbol
    PN = actN.presentation.product_carrier.symbol
    PP = actP.presentation.product_carrier.symbol
    m1 = actM.presentation.proj1_sym; m2 = actM.presentation.proj2_sym; smulM = actM.op_sym
    n1 = actN.presentation.proj1_sym; n2 = actN.presentation.proj2_sym; smulN = actN.op_sym
    p1 = actP.presentation.proj1_sym; p2 = actP.presentation.proj2_sym; smulP = actP.op_sym

    target = scalar_preservation_formula(actM, actP, h_sym)

    pM_p = ParameterTerm("mcs_pM", ObjectKind)
    pP_p = ParameterTerm("mcs_pP", ObjectKind)
    pN_w = ParameterTerm("mcs_pN", ObjectKind)

    ctx = FormationContext(
        membership_formula(pM_p, PM),
        membership_formula(pP_p, PP),
        membership_formula(pN_w, PN),
    )

    m1_pM = apply_term(m1, pM_p; context=ctx)
    m2_pM = apply_term(m2, pM_p; context=ctx)
    smulM_pM = apply_term(smulM, pM_p; context=ctx)
    f_m2 = apply_term(f_sym, m2_pM; context=ctx)
    f_smulM = apply_term(f_sym, smulM_pM; context=ctx)
    g_f_smulM = apply_term(g_sym, f_smulM; context=ctx)
    h_smulM = apply_term(h_sym, smulM_pM; context=ctx)
    h_m2 = apply_term(h_sym, m2_pM; context=ctx)
    g_f_m2 = apply_term(g_sym, f_m2; context=ctx)

    n1_pN = apply_term(n1, pN_w; context=ctx)
    n2_pN = apply_term(n2, pN_w; context=ctx)
    smulN_pN = apply_term(smulN, pN_w; context=ctx)
    g_smulN = apply_term(g_sym, smulN_pN; context=ctx)
    g_n2 = apply_term(g_sym, n2_pN; context=ctx)

    p1_pP = apply_term(p1, pP_p; context=ctx)
    p2_pP = apply_term(p2, pP_p; context=ctx)
    smulP_pP = apply_term(smulP, pP_p; context=ctx)

    f1 = target
    f2 = substitute_bound(f1.body, pM_p)
    f_imp = substitute_bound(f2.body, pP_p)

    # Premises:
    # 1: actN.pair_exists, 2: mh_f.preserves_scalar, 3: mh_g.preserves_scalar,
    # 4: comp_ev, 5: g_resp, 6: R.sym, 7: R.trans, 8: P.sym, 9: P.trans
    # Bound: 10:pM, 11:pP, 12:(p1(pP)=m1(pM) ∧ p2(pP)=h(m2(pM))), 13:pN, 14:(n1(pN)=m1(pM) ∧ n2(pN)=f(m2(pM)))
    b = _CertBuilder()
    h_exN = _hyp!(b, 1); h_fscal = _hyp!(b, 2); h_gscal = _hyp!(b, 3)
    h_comp = _hyp!(b, 4); h_gresp = _hyp!(b, 5)
    h_symR = _hyp!(b, 6); h_transR = _hyp!(b, 7); h_symP = _hyp!(b, 8); h_transP = _hyp!(b, 9)

    h_ant = _hyp!(b, 12)
    p1_m1 = _and_l!(b, h_ant)
    p2_hm2 = _and_r!(b, h_ant)

    ex_pN = _forall_elim!(b, _forall_elim!(b, h_exN, m1_pM), f_m2)
    hpN = _hyp!(b, 14)
    n1_m1 = _and_l!(b, hpN)
    n2_fm2 = _and_r!(b, hpN)

    # 1. h(smulM(pM)) =_P g(f(smulM(pM)))
    h_smulM_eq = _forall_elim!(b, h_comp, smulM_pM)

    # 2. f(smulM(pM)) =_N smulN(pN)  ->  g(f(smulM(pM))) =_P g(smulN(pN))
    f_smul_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_fscal, pM_p), pN_w),
        _and_intro!(b, n1_m1, n2_fm2))
    gf_gsmulN = _map_resp!(b, h_gresp, f_smulM, smulN_pN, f_smul_eq)

    # 3. g(smulN(pN)) =_P smulP(pP): need p1(pP) =_R n1(pN) and p2(pP) =_P g(n2(pN))
    p1_n1 = _eq_chain!(b, h_transR, h_symR, [(p1_pP, m1_pM, p1_m1), (m1_pM, n1_pN, :sym, n1_m1)])
    hm2_gfm2 = _forall_elim!(b, h_comp, m2_pM)
    gn2_gfm2 = _map_resp!(b, h_gresp, n2_pN, f_m2, n2_fm2)
    p2_gn2 = _eq_chain!(b, h_transP, h_symP, [
        (p2_pP, h_m2, p2_hm2),
        (h_m2, g_f_m2, hm2_gfm2),
        (g_f_m2, g_n2, :sym, gn2_gfm2),
    ])
    gsmulN_smulP = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_gscal, pN_w), pP_p),
        _and_intro!(b, p1_n1, p2_gn2))

    # Chain: h(smulM(pM)) = g(f(smulM(pM))) = g(smulN(pN)) = smulP(pP)
    final_eq = _eq_chain!(b, h_transP, h_symP, [
        (h_smulM, g_f_smulM, h_smulM_eq),
        (g_f_smulM, g_smulN, gf_gsmulN),
        (g_smulN, smulP_pP, gsmulN_smulP),
    ])

    el_pN = _exists_elim!(b, ex_pN, pN_w, final_eq)
    node = _fa_i!(b, f1, pM_p, _fa_i!(b, f2, pP_p, _imp_i!(b, f_imp.antecedent, el_pN)))

    prems = (
        TopLevelAxiomPremise(declaration_ref(actN.presentation.pair_exists)),
        _premise_for(mh_f.preserves_scalar),
        _premise_for(mh_g.preserves_scalar),
        _premise_for(comp_ev),
        AdmissionAssumptionPremise(mh_g.additive_hom.map_resp_ref),
        AdmissionAssumptionPremise(R_car.sym_ref),
        AdmissionAssumptionPremise(R_car.trans_ref),
        AdmissionAssumptionPremise(P_car.sym_ref),
        AdmissionAssumptionPremise(P_car.trans_ref),
    )
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end

# ---------------------------------------------------------------------------
# T4: Kernel of a Module Homomorphism is Closed Under Scalar Multiplication
# ---------------------------------------------------------------------------

"""
    module_kernel_scalar_closed_formula(mh::ModuleHomomorphism) -> FormalFormula

Formula: `∀p∈P_{R×M}, f(p2(p)) =_N 0_N(f(p2(p))) ⇒ f(smul_M(p)) =_N 0_N(f(smul_M(p)))`.
"""
function module_kernel_scalar_closed_formula(mh::ModuleHomomorphism)
    N = mh.codomain_module
    SN = algebra_carrier(N.additive).symbol
    actM = mh.domain_module.action
    PM = actM.presentation.product_carrier.symbol
    m2 = actM.presentation.proj2_sym; smulM = actM.op_sym
    f_sym = mh.additive_hom.map_sym
    zN = N.additive.group.monoid.identity_sym
    return forall_in(PM, p ->
        implies_formula(
            element_equality_formula(SN, apply_term(f_sym, apply_term(m2, p)),
                apply_term(zN, apply_term(f_sym, apply_term(m2, p)))),
            element_equality_formula(SN, apply_term(f_sym, apply_term(smulM, p)),
                apply_term(zN, apply_term(f_sym, apply_term(smulM, p))))
        )
    )
end

"""
    prove_module_kernel_scalar_closed(theory::TheorySnapshot, mh::ModuleHomomorphism,
        zero_vec_N::Theorem; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: if `f(m) =_N 0_N`, then `f(r · m) =_N 0_N` in any `LeftModule`
homomorphism `f : M → N`, reusing MT2 (`r · 0_N =_N 0_N`).
"""
function prove_module_kernel_scalar_closed(
        theory::TheorySnapshot,
        mh::ModuleHomomorphism,
        zero_vec_N::Theorem;
        key::String = "$(mh.additive_hom.map_decl.semantic_key).kernel_scalar_closed",
        name::String = "Module homomorphism kernel is closed under scalar action")
    _verify_module_homomorphism_in_theory(theory, mh, "prove_module_kernel_scalar_closed")
    M = mh.domain_module; N = mh.codomain_module
    R_car = algebra_carrier(M.scalar_ring); N_car = algebra_carrier(N.additive)
    actM = M.action; actN = N.action
    PM = actM.presentation.product_carrier.symbol
    PN = actN.presentation.product_carrier.symbol
    m1 = actM.presentation.proj1_sym; m2 = actM.presentation.proj2_sym; smulM = actM.op_sym
    n1 = actN.presentation.proj1_sym; n2 = actN.presentation.proj2_sym; smulN = actN.op_sym
    f_sym = mh.additive_hom.map_sym
    zN = N.additive.group.monoid.identity_sym
    _verify_evidence(theory, zero_vec_N, left_action_zero_vector_formula(zN, actN), "N zero vector action (MT2)")

    target = module_kernel_scalar_closed_formula(mh)

    pM_p = ParameterTerm("ksc_pM", ObjectKind)
    pN_w = ParameterTerm("ksc_pN", ObjectKind)
    ctx = FormationContext(membership_formula(pM_p, PM), membership_formula(pN_w, PN))

    m1_pM = apply_term(m1, pM_p; context=ctx)
    m2_pM = apply_term(m2, pM_p; context=ctx)
    smulM_pM = apply_term(smulM, pM_p; context=ctx)
    f_m2 = apply_term(f_sym, m2_pM; context=ctx)
    f_smulM = apply_term(f_sym, smulM_pM; context=ctx)
    zN_fm2 = apply_term(zN, f_m2; context=ctx)
    zN_fsmulM = apply_term(zN, f_smulM; context=ctx)

    n1_pN = apply_term(n1, pN_w; context=ctx)
    n2_pN = apply_term(n2, pN_w; context=ctx)
    smulN_pN = apply_term(smulN, pN_w; context=ctx)
    zN_n2 = apply_term(zN, n2_pN; context=ctx)

    f_imp = substitute_bound(target.body, pM_p)

    # Premises:
    # 1: actN.pair_exists, 2: mh.preserves_scalar, 3: zero_vec_N, 4: N.zero_const,
    # 5: N.trans
    # Bound: 6:pM, 7:(f(m2)=0(f(m2))), 8:pN, 9:(n1(pN)=m1(pM) ∧ n2(pN)=f(m2(pM)))
    b = _CertBuilder()
    h_exN = _hyp!(b, 1); h_fscal = _hyp!(b, 2); h_zvN = _hyp!(b, 3)
    h_zcN = _hyp!(b, 4); h_transN = _hyp!(b, 5)

    fm2_zN = _hyp!(b, 7)
    ex_pN = _forall_elim!(b, _forall_elim!(b, h_exN, m1_pM), f_m2)
    hpN = _hyp!(b, 9)
    n1_m1 = _and_l!(b, hpN)
    n2_fm2 = _and_r!(b, hpN)

    # 1. f(smulM(pM)) =_N smulN(pN)
    fsmul_smulN = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_fscal, pM_p), pN_w),
        _and_intro!(b, n1_m1, n2_fm2))

    # 2. n2(pN) =_N 0_N(n2(pN))
    zN_fm2_n2 = _forall_elim!(b, _forall_elim!(b, h_zcN, f_m2), n2_pN)
    n2_zNn2 = _eq_trans!(b, h_transN, n2_pN, f_m2, zN_n2, n2_fm2,
        _eq_trans!(b, h_transN, f_m2, zN_fm2, zN_n2, fm2_zN, zN_fm2_n2))

    # 3. MT2(pN) => smulN(pN) =_N 0_N(n2(pN))
    smulN_zNn2 = _imp_elim!(b, _forall_elim!(b, h_zvN, pN_w), n2_zNn2)

    # 4. 0_N(n2(pN)) =_N 0_N(f(smulM(pM)))
    zNn2_zNfsmul = _forall_elim!(b, _forall_elim!(b, h_zcN, n2_pN), f_smulM)

    final_eq = _eq_trans!(b, h_transN, f_smulM, smulN_pN, zN_fsmulM, fsmul_smulN,
        _eq_trans!(b, h_transN, smulN_pN, zN_n2, zN_fsmulM, smulN_zNn2, zNn2_zNfsmul))

    el_pN = _exists_elim!(b, ex_pN, pN_w, final_eq)
    node = _fa_i!(b, target, pM_p, _imp_i!(b, f_imp.antecedent, el_pN))

    prems = (
        TopLevelAxiomPremise(declaration_ref(actN.presentation.pair_exists)),
        _premise_for(mh.preserves_scalar),
        TheoremPremise(declaration_ref(zero_vec_N)),
        _premise_for(N.additive.group.monoid.identity_constant),
        AdmissionAssumptionPremise(N_car.trans_ref),
    )
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end

# ---------------------------------------------------------------------------
# T5: Kernel of a Module Homomorphism is Closed Under Addition
# ---------------------------------------------------------------------------

"""
    module_kernel_add_closed_formula(mh::ModuleHomomorphism) -> FormalFormula

Formula: `∀p∈P_{M×M}, (f(p1(p)) =_N 0_N(f(p1(p))) ∧ f(p2(p)) =_N 0_N(f(p2(p)))) ⇒ f(add_M(p)) =_N 0_N(f(add_M(p)))`.
"""
function module_kernel_add_closed_formula(mh::ModuleHomomorphism)
    M = mh.domain_module; N = mh.codomain_module
    SN = algebra_carrier(N.additive).symbol
    addM = operation(M.additive)
    PM = addM.presentation.product_carrier.symbol
    a1 = addM.presentation.proj1_sym; a2 = addM.presentation.proj2_sym; addM_sym = addM.op_sym
    f_sym = mh.additive_hom.map_sym
    zN = N.additive.group.monoid.identity_sym
    return forall_in(PM, p ->
        implies_formula(
            and_formula(
                element_equality_formula(SN, apply_term(f_sym, apply_term(a1, p)),
                    apply_term(zN, apply_term(f_sym, apply_term(a1, p)))),
                element_equality_formula(SN, apply_term(f_sym, apply_term(a2, p)),
                    apply_term(zN, apply_term(f_sym, apply_term(a2, p))))
            ),
            element_equality_formula(SN, apply_term(f_sym, apply_term(addM_sym, p)),
                apply_term(zN, apply_term(f_sym, apply_term(addM_sym, p))))
        )
    )
end

"""
    prove_module_kernel_add_closed(theory::TheorySnapshot, mh::ModuleHomomorphism; key, name)
        -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: `ker(f)` is closed under addition for any `ModuleHomomorphism`.
"""
function prove_module_kernel_add_closed(
        theory::TheorySnapshot,
        mh::ModuleHomomorphism;
        key::String = "$(mh.additive_hom.map_decl.semantic_key).kernel_add_closed",
        name::String = "Module homomorphism kernel is closed under addition")
    _verify_module_homomorphism_in_theory(theory, mh, "prove_module_kernel_add_closed")
    M = mh.domain_module; N = mh.codomain_module
    N_car = algebra_carrier(N.additive)
    addM = operation(M.additive); addN = operation(N.additive)
    PM = addM.presentation.product_carrier.symbol
    PN = addN.presentation.product_carrier.symbol
    a1 = addM.presentation.proj1_sym; a2 = addM.presentation.proj2_sym; addM_sym = addM.op_sym
    b1 = addN.presentation.proj1_sym; b2 = addN.presentation.proj2_sym; addN_sym = addN.op_sym
    f_sym = mh.additive_hom.map_sym
    zN = N.additive.group.monoid.identity_sym

    target = module_kernel_add_closed_formula(mh)

    pM_p = ParameterTerm("kac_pM", ObjectKind)
    pN_w = ParameterTerm("kac_pN", ObjectKind)
    ctx = FormationContext(membership_formula(pM_p, PM), membership_formula(pN_w, PN))

    a1_p = apply_term(a1, pM_p; context=ctx); a2_p = apply_term(a2, pM_p; context=ctx)
    addM_p = apply_term(addM_sym, pM_p; context=ctx)
    fa1 = apply_term(f_sym, a1_p; context=ctx); fa2 = apply_term(f_sym, a2_p; context=ctx)
    faddM = apply_term(f_sym, addM_p; context=ctx)
    b1_p = apply_term(b1, pN_w; context=ctx); b2_p = apply_term(b2, pN_w; context=ctx)
    addN_p = apply_term(addN_sym, pN_w; context=ctx)
    zN_fa1 = apply_term(zN, fa1; context=ctx); zN_fa2 = apply_term(zN, fa2; context=ctx)
    zN_b2 = apply_term(zN, b2_p; context=ctx); zN_faddM = apply_term(zN, faddM; context=ctx)

    f_imp = substitute_bound(target.body, pM_p)

    # Premises:
    # 1: addN.pair_exists, 2: mh.additive_hom.preserves_multiplication, 3: N.left_id,
    # 4: N.zero_const, 5: N.trans
    # Bound: 6:pM, 7:(fa1=zN(fa1) ∧ fa2=zN(fa2)), 8:pN, 9:(b1=fa1 ∧ b2=fa2)
    b = _CertBuilder()
    h_exN = _hyp!(b, 1); h_padd = _hyp!(b, 2); h_lidN = _hyp!(b, 3)
    h_zcN = _hyp!(b, 4); h_transN = _hyp!(b, 5)

    fa1_z = _and_l!(b, _hyp!(b, 7))
    fa2_z = _and_r!(b, _hyp!(b, 7))
    ex_pN = _forall_elim!(b, _forall_elim!(b, h_exN, fa1), fa2)
    hpN = _hyp!(b, 9)
    b1_fa1 = _and_l!(b, hpN); b2_fa2 = _and_r!(b, hpN)

    # 1. f(addM(pM)) =_N addN(pN)
    faddM_addN = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_padd, pM_p), pN_w),
        _and_intro!(b, b1_fa1, b2_fa2))

    # 2. b1(pN) =_N 0_N(b2(pN)) => addN(pN) =_N b2(pN)
    zfa1_zb2 = _forall_elim!(b, _forall_elim!(b, h_zcN, fa1), b2_p)
    b1_zb2 = _eq_trans!(b, h_transN, b1_p, fa1, zN_b2, b1_fa1,
        _eq_trans!(b, h_transN, fa1, zN_fa1, zN_b2, fa1_z, zfa1_zb2))
    addN_b2 = _imp_elim!(b, _forall_elim!(b, h_lidN, pN_w), b1_zb2)

    # 3. faddM =_N addN =_N b2 =_N fa2 =_N zN(fa2) =_N zN(faddM)
    zfa2_zfaddM = _forall_elim!(b, _forall_elim!(b, h_zcN, fa2), faddM)
    fa2_zfaddM = _eq_trans!(b, h_transN, fa2, zN_fa2, zN_faddM, fa2_z, zfa2_zfaddM)
    b2_zfaddM = _eq_trans!(b, h_transN, b2_p, fa2, zN_faddM, b2_fa2, fa2_zfaddM)
    addN_zfaddM = _eq_trans!(b, h_transN, addN_p, b2_p, zN_faddM, addN_b2, b2_zfaddM)
    final_eq = _eq_trans!(b, h_transN, faddM, addN_p, zN_faddM, faddM_addN, addN_zfaddM)

    el_pN = _exists_elim!(b, ex_pN, pN_w, final_eq)
    node = _fa_i!(b, target, pM_p, _imp_i!(b, f_imp.antecedent, el_pN))

    prems = (
        TopLevelAxiomPremise(declaration_ref(addN.presentation.pair_exists)),
        _premise_for(mh.additive_hom.preserves_multiplication),
        _premise_for(N.additive.group.monoid.left_identity),
        _premise_for(N.additive.group.monoid.identity_constant),
        AdmissionAssumptionPremise(N_car.trans_ref),
    )
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end

# ---------------------------------------------------------------------------
# T6: Module Over a Zero Ring (0_R = 1_R) is Trivial (∀m∈M, m =_M 0_M(m))
# ---------------------------------------------------------------------------

function zero_ring_hypothesis_formula(R::UnitalRing)
    SR = algebra_carrier(R).symbol
    zR = zero_sym(R); oR = one_sym(R)
    return forall_in(SR, r -> element_equality_formula(SR, apply_term(oR, r), apply_term(zR, r)))
end

function trivial_module_formula(lm::LeftModule)
    SM = algebra_carrier(lm.additive).symbol
    zM = lm.additive.group.monoid.identity_sym
    return forall_in(SM, m -> element_equality_formula(SM, m, apply_term(zM, m)))
end

"""
    prove_zero_ring_module_trivial(theory::TheorySnapshot, lm::LeftModule,
        zero_ring_ev::AlgebraicEvidence, zero_scalar_thm::Theorem; key, name)
        -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: in ANY unital `LeftModule` `M` over a zero ring (`∀r∈R, 1_R(r) =_R 0_R(r)`),
every element is zero: `∀m∈M, m =_M 0_M(m)`.
Uses `lm.action_unit` (`1_R · m = m`) and MT1 `zero_scalar_thm` (`0_R · m = 0_M`).
"""
function prove_zero_ring_module_trivial(
        theory::TheorySnapshot,
        lm::LeftModule,
        zero_ring_ev::AlgebraicEvidence,
        zero_scalar_thm::Theorem;
        key::String = "$(operation_key(lm.action)).zero_ring_trivial",
        name::String = "Unital LeftModule over zero ring is trivial (m = 0_M)")
    _verify_left_module_in_theory(theory, lm, "prove_zero_ring_module_trivial")
    R = lm.scalar_ring
    R_car = algebra_carrier(R); M_car = algebra_carrier(lm.additive)
    act = lm.action
    SR = R_car.symbol; SM = M_car.symbol
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    zR = zero_sym(R); oR = one_sym(R); zM = lm.additive.group.monoid.identity_sym

    _verify_evidence(theory, zero_ring_ev, zero_ring_hypothesis_formula(R), "zero ring 1_R = 0_R")
    _verify_evidence(theory, zero_scalar_thm, left_action_zero_scalar_formula(zR, zM, act), "MT1 zero scalar")

    target = trivial_module_formula(lm)

    m_p = ParameterTerm("zrt_m", ObjectKind)
    r_w = ParameterTerm("zrt_r", ObjectKind)
    p_w = ParameterTerm("zrt_p", ObjectKind)
    ctx = FormationContext(
        membership_formula(m_p, SM),
        membership_formula(r_w, SR),
        membership_formula(p_w, Pact),
    )

    oRr = apply_term(oR, r_w; context=ctx)
    zRr = apply_term(zR, r_w; context=ctx)
    c1p = apply_term(c1, p_w; context=ctx)
    c2p = apply_term(c2, p_w; context=ctx)
    smulp = apply_term(smul, p_w; context=ctx)
    zMc2p = apply_term(zM, c2p; context=ctx)
    zMm = apply_term(zM, m_p; context=ctx)

    # Premises:
    # 1: R.nonempty, 2: act.pair_exists, 3: lm.action_unit, 4: zero_scalar_thm,
    # 5: zero_ring_ev, 6: M.zero_const, 7: R.trans, 8: M.sym, 9: M.trans
    # Bound: 10:m, 11:r_w, 12:(r_w=r_w), 13:p_w, 14:(c1(p)=1_R(r) ∧ c2(p)=m)
    b = _CertBuilder()
    h_Rne = _hyp!(b, 1); h_exP = _hyp!(b, 2); h_aunit = _hyp!(b, 3); h_zscal = _hyp!(b, 4)
    h_zring = _hyp!(b, 5); h_zcM = _hyp!(b, 6); h_transR = _hyp!(b, 7)
    h_symM = _hyp!(b, 8); h_transM = _hyp!(b, 9)

    ex_p = _forall_elim!(b, _forall_elim!(b, h_exP, oRr), m_p)
    hp = _hyp!(b, 14)
    c1_oRr = _and_l!(b, hp)
    c2_m = _and_r!(b, hp)

    # 1. action_unit(p, r) => smul(p) =_M c2(p)
    smul_c2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_aunit, p_w), r_w), c1_oRr)

    # 2. c1(p) =_R 1_R(r) =_R 0_R(r) => MT1(p, r) => smul(p) =_M 0_M(c2(p))
    oRr_zRr = _forall_elim!(b, h_zring, r_w)
    c1_zRr = _eq_trans!(b, h_transR, c1p, oRr, zRr, c1_oRr, oRr_zRr)
    smul_zMc2 = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, h_zscal, p_w), r_w), c1_zRr)

    # 3. 0_M(c2(p)) =_M 0_M(m)
    zMc2_zMm = _forall_elim!(b, _forall_elim!(b, h_zcM, c2p), m_p)

    # Chain: m = c2(p) = smul(p) = 0_M(c2(p)) = 0_M(m)
    m_zMm = _eq_chain!(b, h_transM, h_symM, [
        (m_p, c2p, :sym, c2_m),
        (c2p, smulp, :sym, smul_c2),
        (smulp, zMc2p, smul_zMc2),
        (zMc2p, zMm, zMc2_zMm),
    ])

    el_p = _exists_elim!(b, ex_p, p_w, m_zMm)
    el_r = _exists_elim!(b, h_Rne, r_w, el_p)
    node = _fa_i!(b, target, m_p, el_r)

    prems = (
        _premise_for(R.ring.additive.group.monoid.nonempty),
        TopLevelAxiomPremise(declaration_ref(act.presentation.pair_exists)),
        _premise_for(lm.action_unit),
        TheoremPremise(declaration_ref(zero_scalar_thm)),
        _premise_for(zero_ring_ev),
        _premise_for(lm.additive.group.monoid.identity_constant),
        AdmissionAssumptionPremise(R_car.trans_ref),
        AdmissionAssumptionPremise(M_car.sym_ref),
        AdmissionAssumptionPremise(M_car.trans_ref),
    )
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(b, node)))
end

# ---------------------------------------------------------------------------
# Formal Longitudinal Path 1: ST0 Kernel Subcarrier + KernelChecked Closure Theorems
# ---------------------------------------------------------------------------

"""
    construct_formal_module_kernel(theory::TheorySnapshot, mh::ModuleHomomorphism,
        zero_vec_N::Theorem; key_prefix, name) -> NamedTuple

Longitudinal formal module kernel construction:
1. Constructs `ker(f) = {m ∈ M | f(m) =_N 0_N}` via ST0 bounded separation
   (`construct_homomorphism_kernel`), obtaining a genuine formal carrier & inclusion `ι : ker(f) → M`.
2. Proves `KernelChecked` additive closure (`prove_module_kernel_add_closed`).
3. Proves `KernelChecked` scalar-action closure (`prove_module_kernel_scalar_closed`).
"""
function construct_formal_module_kernel(
        theory::TheorySnapshot,
        mh::ModuleHomomorphism,
        zero_vec_N::Theorem;
        key_prefix::String = "p4a.fker.$(mh.additive_hom.map_decl.semantic_key)",
        name::String = "ker($(mh.additive_hom.map_decl.display_name))")
    _verify_module_homomorphism_in_theory(theory, mh, "construct_formal_module_kernel")
    M_car = algebra_carrier(mh.domain_module.additive)
    N_car = algebra_carrier(mh.codomain_module.additive)
    f_op = qualify_unary_operation(theory, M_car, N_car, mh.additive_hom.map_decl, mh.additive_hom.map_resp_ref)
    zN_mon = mh.codomain_module.additive.group.monoid
    kres = construct_homomorphism_kernel(theory, f_op, zN_mon.identity_sym, zN_mon.identity_resp_ref;
        key_prefix=key_prefix, name=name)
    t = kres.theory
    t, add_closed_thm = prove_module_kernel_add_closed(t, mh;
        key="$(key_prefix).add_closed", name="$(name) additive closure")
    t, scal_closed_thm = prove_module_kernel_scalar_closed(t, mh, zero_vec_N;
        key="$(key_prefix).scal_closed", name="$(name) scalar closure")
    return (
        theory = t,
        kernel_carrier = kres.kernel_carrier,
        inclusion = kres.inclusion,
        compat_thm = kres.compat_thm,
        add_closed_thm = add_closed_thm,
        scalar_closed_thm = scal_closed_thm,
    )
end

# ---------------------------------------------------------------------------
# Formal Longitudinal Path 2: ST1 Formal Free Module Carrier R² = R × R
# ---------------------------------------------------------------------------

"""
    construct_formal_free_rank2_carrier(theory::TheorySnapshot, R::UnitalRing;
        key, name) -> NamedTuple

Constructs the genuine formal carrier `R² = R × R` via ST1 `construct_cartesian_product_carrier`,
obtaining canonical projections `π₁, π₂ : R² → R`, `pair_exists`, `pair_unique`, and a
`KernelChecked` coordinate-uniqueness theorem `∀u,v∈R², (π₁(u)=π₁(v) ∧ π₂(u)=π₂(v)) ⇒ u = v`.
"""
function construct_formal_free_rank2_carrier(
        theory::TheorySnapshot,
        R::UnitalRing;
        key::String = "p4a.free2.$(algebra_carrier(R).decl.semantic_key)",
        name::String = "$(algebra_carrier(R).decl.display_name)^2")
    _verify_unital_ring_in_theory(theory, R, "construct_formal_free_rank2_carrier")
    R_car = algebra_carrier(R)
    pres = construct_cartesian_product_carrier(theory, R_car, R_car, key, name)
    t = pres.theory
    P = pres.product_carrier
    pi1 = formal_symbol(pres.proj1)
    pi2 = formal_symbol(pres.proj2)

    # Prove coordinate uniqueness directly from ST1 pair_unique_axiom
    target = forall_in(P.symbol; name=:u, kind=ObjectKind) do u, ctx1
        forall_in(P.symbol; name=:v, kind=ObjectKind, context=ctx1) do v, ctx2
            implies_formula(
                and_formula(
                    element_equality_formula(R_car.symbol, apply_term(pi1, u; context=ctx2), apply_term(pi1, v; context=ctx2); formation_context=ctx2),
                    element_equality_formula(R_car.symbol, apply_term(pi2, u; context=ctx2), apply_term(pi2, v; context=ctx2); formation_context=ctx2)
                ),
                element_equality_formula(P.symbol, u, v; formation_context=ctx2)
            )
        end
    end
    b = _CertBuilder()
    u_p = ParameterTerm("f2u_u", ObjectKind); v_p = ParameterTerm("f2u_v", ObjectKind)
    f1 = target; f2 = substitute_bound(f1.body, u_p); f_imp = substitute_bound(f2.body, v_p)
    # Premise 1: pair_unique_axiom (which is literally target!)
    h_pu = _hyp!(b, 1)
    node = _fa_i!(b, f1, u_p, _fa_i!(b, f2, v_p, _imp_i!(b, f_imp.antecedent,
        _imp_e!(b, _fa_e!(b, _fa_e!(b, h_pu, u_p), v_p), _hyp!(b, 4)))))
    t, coord_uniq_thm = declare_theorem(t, "$(key).coord_unique", "$(name) coordinate uniqueness",
        target, checked_proof(t, target, (TopLevelAxiomPremise(declaration_ref(pres.pair_unique_axiom)),), _finish(b, node)))

    return (
        theory = t,
        carrier = P,
        proj1 = pres.proj1,
        proj2 = pres.proj2,
        pair_exists = pres.pair_exists_axiom,
        pair_unique = pres.pair_unique_axiom,
        coord_unique_thm = coord_uniq_thm,
        raw_st1 = pres,
    )
end
