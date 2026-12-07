# Algebra Phase 2B — Part VI: Submodules, Module Congruences & Multi-Sorted Quotient Modules.
#
# Preserves scalar ring R via the identity equivalence `=_R` on the scalar sort while
# quotienting the module carrier M by `m ~_N m' := m - m' ∈ N`.
# Delegates all quotient construction and law inheritance to ST3 `construct_quotient_algebra`.

"""
    submodule_scalar_closure_formula(M::LeftModule, N_car::AlgebraicCarrier, incl_sym::FormalTerm)

Formula: `∀r∈R, ∀n∈N, ∀p∈P_{R×M}, (p1(p) =_R r ∧ p2(p) =_M ι(n)) ⇒ ∃n'∈N, ι(n') =_M smul(p)`.
"""
function submodule_scalar_closure_formula(M::LeftModule, N_car::AlgebraicCarrier, incl_sym::FormalTerm)
    SR = algebra_carrier(M.scalar_ring).symbol
    SM = algebra_carrier(M.additive).symbol
    act = M.action
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(SR, r ->
        forall_in(N_car.symbol, n ->
            forall_in(Pact, p ->
                implies_formula(
                    and_formula(
                        element_equality_formula(SR, apply_term(c1, p), r),
                        element_equality_formula(SM, apply_term(c2, p), apply_term(incl_sym, n))),
                    exists_in(N_car.symbol, np ->
                        element_equality_formula(SM, apply_term(incl_sym, np), apply_term(smul, p)))))))
end

struct Submodule
    parent_module::LeftModule
    additive_subgroup::SubgroupStructure
    scalar_closure::AlgebraicEvidence

    function Submodule(::_AlgebraToken, parent_module::LeftModule,
            additive_subgroup::SubgroupStructure, scalar_closure::AlgebraicEvidence)
        return new(parent_module, additive_subgroup, scalar_closure)
    end
end

function submodule(theory::TheorySnapshot, M::LeftModule,
        add_sg::SubgroupStructure, scalar_ev::AlgebraicEvidence)
    _verify_left_module_in_theory(theory, M, "Submodule parent module")
    _verify_subgroup_in_theory(theory, add_sg, "Submodule additive subgroup")
    structure_identity(add_sg.parent_group) == structure_identity(forget_to_group(M.additive)) ||
        throw(ArgumentError("Submodule additive subgroup parent group does not match M.additive"))
    _verify_evidence(theory, scalar_ev,
        submodule_scalar_closure_formula(M, add_sg.carrier, add_sg.inclusion_sym),
        "Submodule scalar closure")
    return Submodule(_AlgebraToken(), M, add_sg, scalar_ev)
end

"""
    identity_equivalence_data(theory::TheorySnapshot, S::AlgebraicCarrier; key_prefix)
        -> (TheorySnapshot, NamedTuple)

Construct the identity equivalence relation `x =_S y` with `KernelChecked` refl, sym,
trans, and eq_compat theorems. Used for fixed sorts (e.g. scalar ring `R` in a
multi-sorted quotient module `M / N`).
"""
function identity_equivalence_data(theory::TheorySnapshot, S::AlgebraicCarrier;
        key_prefix::String = "p2b.ideq.$(S.decl.semantic_key)")
    sig = OperationSignature((S,), S)
    rel_schema = build_relation_schema(sig, (x, y) -> element_equality_formula(S.symbol, x, y))

    # Refl
    rt = SetSemantics._quotient_reflexivity_formula(S.symbol, ObjectKind, rel_schema)
    b1 = _CertBuilder(); x1 = ParameterTerm("ie_x", ObjectKind)
    n1 = _fa_i!(b1, rt, x1, _eq_refl!(b1, _hyp!(b1, 1), x1))
    t1, refl_thm = declare_theorem(theory, "$(key_prefix).refl", "IdEq Refl",
        rt, checked_proof(theory, rt, (AdmissionAssumptionPremise(S.refl_ref),), _finish(b1, n1)))

    # Sym
    st = SetSemantics._quotient_symmetry_formula(S.symbol, ObjectKind, rel_schema)
    b2 = _CertBuilder(); sx = ParameterTerm("ies_x", ObjectKind); sy = ParameterTerm("ies_y", ObjectKind)
    f2a = st; f2b = substitute_bound(f2a.body, sx); imp2 = substitute_bound(f2b.body, sy)
    n2 = _fa_i!(b2, f2a, sx, _fa_i!(b2, f2b, sy, _imp_i!(b2, imp2.antecedent,
        _eq_sym!(b2, _hyp!(b2, 1), sx, sy, _hyp!(b2, 4)))))
    t2, sym_thm = declare_theorem(t1, "$(key_prefix).sym", "IdEq Sym",
        st, checked_proof(t1, st, (AdmissionAssumptionPremise(S.sym_ref),), _finish(b2, n2)))

    # Trans
    tt = SetSemantics._quotient_transitivity_formula(S.symbol, ObjectKind, rel_schema)
    b3 = _CertBuilder()
    tx = ParameterTerm("iet_x", ObjectKind); ty = ParameterTerm("iet_y", ObjectKind); tz = ParameterTerm("iet_z", ObjectKind)
    f3a = tt; f3b = substitute_bound(f3a.body, tx); f3c = substitute_bound(f3b.body, ty); imp3 = substitute_bound(f3c.body, tz)
    n3 = _fa_i!(b3, f3a, tx, _fa_i!(b3, f3b, ty, _fa_i!(b3, f3c, tz, _imp_i!(b3, imp3.antecedent,
        _eq_trans!(b3, _hyp!(b3, 1), tx, ty, tz, _and_l!(b3, _hyp!(b3, 5)), _and_r!(b3, _hyp!(b3, 5)))))))
    t3, trans_thm = declare_theorem(t2, "$(key_prefix).trans", "IdEq Trans",
        tt, checked_proof(t2, tt, (AdmissionAssumptionPremise(S.trans_ref),), _finish(b3, n3)))

    # EqCompat: ∀x,y∈S, x=_S y ⇒ x=_S y
    et = SetSemantics._quotient_eq_compat_formula(S.symbol, ObjectKind, rel_schema)
    b4 = _CertBuilder(); ex = ParameterTerm("iee_x", ObjectKind); ey = ParameterTerm("iee_y", ObjectKind)
    f4a = et; f4b = substitute_bound(f4a.body, ex); imp4 = substitute_bound(f4b.body, ey)
    n4 = _fa_i!(b4, f4a, ex, _fa_i!(b4, f4b, ey, _imp_i!(b4, imp4.antecedent, _hyp!(b4, 3))))
    t4, eqc_thm = declare_theorem(t3, "$(key_prefix).eq_compat", "IdEq EqCompat",
        et, checked_proof(t3, et, (), _finish(b4, n4)))

    return t4, (rel_schema=rel_schema, refl_ev=refl_thm, sym_ev=sym_thm, trans_ev=trans_thm, eq_compat_ev=eqc_thm)
end

"""
    left_module_to_generative_spec(theory::TheorySnapshot, M::LeftModule; key_prefix)
        -> (TheorySnapshot, GenerativeTheorySpec, NamedTuple)

Extract a multi-sorted `GenerativeTheorySpec` with carriers `[R, M]` from a
qualified `LeftModule`, converting `M`'s additive group ops (`+_M, 0_M, -_M`) and
the heterogeneous scalar action `α : R × M → M` to `RelationalOperation`s.
"""
function left_module_to_generative_spec(theory::TheorySnapshot, M::LeftModule;
        key_prefix::String = "p2b.lmod.$(algebra_carrier(M.additive).decl.semantic_key)")
    _verify_left_module_in_theory(theory, M, "left_module_to_generative_spec")
    R_car = algebra_carrier(M.scalar_ring)
    M_car = algebra_carrier(M.additive)
    t, add_spec, add_info = abelian_group_to_generative_spec(theory, M.additive;
        key_prefix="$(key_prefix).add")
    t, act_rel = operation_to_relational(t, M.action;
        key="$(key_prefix).smul", name="smul")

    spec = generative_theory_spec(t, [R_car, M_car],
        UniversalOperation[add_info.mul, add_info.e, add_info.inv, act_rel],
        add_spec.laws)
    info = (add=add_info.mul, zero=add_info.e, neg=add_info.inv, smul=act_rel)
    return t, spec, info
end

struct QualifiedQuotientModule
    parent_module::LeftModule
    submodule::Submodule
    parent_spec::GenerativeTheorySpec
    parent_ops::NamedTuple
    quotient_algebra::QualifiedQuotientAlgebra
    module_projection::QuotientProjection
    scalar_projection::QuotientProjection
    proj_hom_theorems::Dict{String, Theorem}
end

"""
    quotient_module(theory::TheorySnapshot, M::LeftModule, N::Submodule,
        m_equiv_data, add_cong_ev, neg_cong_ev, smul_cong_ev; key_prefix, name)
        -> (TheorySnapshot, QualifiedQuotientModule)

Construct the multi-sorted quotient module `M / N` via ST3 `construct_quotient_algebra`,
preserving the scalar ring `R` via the identity equivalence `=_R` and automatically
proving that the canonical projection `q_M : M → M/N` is `R`-linear (`KernelChecked`).
"""
function quotient_module(
        theory::TheorySnapshot,
        M::LeftModule,
        N::Submodule,
        m_equiv_data::NamedTuple,
        add_cong_ev::AlgebraicEvidence,
        neg_cong_ev::AlgebraicEvidence,
        smul_cong_ev::AlgebraicEvidence;
        key_prefix::String = "p2b.qmod.$(algebra_carrier(M.additive).decl.semantic_key)",
        name::String = "QuotientModule($(algebra_carrier(M.additive).decl.display_name))")
    R_car = algebra_carrier(M.scalar_ring)
    M_car = algebra_carrier(M.additive)
    rk = R_car.decl.semantic_key
    mk = M_car.decl.semantic_key

    t, pspec, pops = left_module_to_generative_spec(theory, M; key_prefix="$(key_prefix).src")
    t, r_ed = identity_equivalence_data(t, R_car; key_prefix="$(key_prefix).R_ideq")
    t, zero_cong_thm = _prove_constant_op_congruence(t, M_car, m_equiv_data.rel_schema, pops.zero,
        M.additive.group.monoid.identity_sym, M.additive.group.monoid.identity_constant,
        m_equiv_data.eq_compat_ev;
        key="$(key_prefix).cong.zero", name="$(name) Zero Congruence")

    equiv_data = Dict{String, NamedTuple}(rk => r_ed, mk => m_equiv_data)
    cong_evs = Dict{String, AlgebraicEvidence}(
        operation_key(pops.add) => add_cong_ev,
        operation_key(pops.zero) => zero_cong_thm,
        operation_key(pops.neg) => neg_cong_ev,
        operation_key(pops.smul) => smul_cong_ev,
    )
    t, qalg = construct_quotient_algebra(t, pspec, equiv_data, cong_evs;
        key_prefix="$(key_prefix).st3", name=name)

    proj_hom = Dict{String, Theorem}()
    for op in pspec.operations
        ok = operation_key(op)
        t, pthm = prove_quotient_projection_preservation(t, qalg, op;
            key="$(key_prefix).qhom.$(ok)", name="$(name) Projection preserves $(ok)")
        proj_hom[ok] = pthm
    end
    qmod = QualifiedQuotientModule(M, N, pspec, pops, qalg, qalg.projections[mk], qalg.projections[rk], proj_hom)
    return t, qmod
end
