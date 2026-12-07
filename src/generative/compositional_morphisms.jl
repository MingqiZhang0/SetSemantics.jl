# JMC-ST2 Research Candidate: Compositional Morphisms & Functional-Relation Map Formation.
#
# Covers:
#   - ST2-D: Universal relational map composition `S ∘ R : A ↝ C`
#   - ST2-C bridge: Elevating a unary `RelationalOperation` to a foundation-constructed
#     `MapDeclaration` via `settheory.functional_relation_map.v1` (strict codomain only)
#   - ST2-E: Composite maps, domain restriction maps, Cartesian product pairing maps,
#     relational/strict inverse maps, and induced subalgebra map elevation
#   - ST2-F: Quotient-valued map contract `R_Q : A → Q` from setoid-functional `R : A ↝ B`

const _fa_e! = _forall_elim!
const _fa_i! = _forall_intro!
const _ex_e! = _exists_elim!
const _ex_i! = _exists_intro!
const _imp_e! = _imp_elim!
const _imp_i! = _imp_intro!
const _and_i! = _and_intro!
_st2_ev_prem(ev::Theorem) = TheoremPremise(declaration_ref(ev))
_st2_ev_prem(ev::Axiom) = TopLevelAxiomPremise(declaration_ref(ev))

# ---------------------------------------------------------------------------
# ST2-D: Universal Relational Map Composition (S ∘ R)
# ---------------------------------------------------------------------------

"""
    composed_relation_schema(S::RelationalOperation, R::RelationalOperation) -> FormalFormula

For unary relational operations `R : A ↝ B` and `S : B ↝ C`, build the closed schema:
`∀a∈A, ∀c∈C, ∃b∈B, R(a, b) ∧ S(b, c)`.
"""
function composed_relation_schema(S::RelationalOperation, R::RelationalOperation)
    arity(R.signature) == 1 || throw(ArgumentError("compose_relational_operations requires unary R"))
    arity(S.signature) == 1 || throw(ArgumentError("compose_relational_operations requires unary S"))
    A = R.signature.input_sorts[1]
    B = R.signature.output_sort
    B_S = S.signature.input_sorts[1]
    C = S.signature.output_sort
    B.symbol == B_S.symbol || throw(ArgumentError(
        "relational composition middle carrier mismatch: R codomain $(B.symbol) != S domain $(B_S.symbol)"))
    comp_sig = OperationSignature((A,), C)
    return build_relation_schema(comp_sig, (a, c) ->
        exists_in(B.symbol, b ->
            and_formula(
                instantiate_relation_schema(R.rel_schema, FormalTerm[a], b),
                instantiate_relation_schema(S.rel_schema, FormalTerm[b], c))))
end

"""
    compose_relational_operations(theory::TheorySnapshot,
        S::RelationalOperation, R::RelationalOperation,
        key::String, name::String) -> (TheorySnapshot, RelationalOperation)

Compose unary relational operations `R : A ↝ B` and `S : B ↝ C` into
`S ∘ R : A ↝ C`, proving totality, functionality (modulo `=_C`), and
input respectfulness as `KernelChecked` theorems.
"""
function compose_relational_operations(
        theory::TheorySnapshot,
        S::RelationalOperation,
        R::RelationalOperation,
        key::String,
        name::String)
    arity(R.signature) == 1 || throw(ArgumentError("compose_relational_operations requires unary R"))
    arity(S.signature) == 1 || throw(ArgumentError("compose_relational_operations requires unary S"))
    A = R.signature.input_sorts[1]
    B = R.signature.output_sort
    B_S = S.signature.input_sorts[1]
    C = S.signature.output_sort
    B.symbol == B_S.symbol || throw(ArgumentError(
        "relational composition middle carrier mismatch: R codomain $(B.symbol) != S domain $(B_S.symbol)"))

    comp_sig = OperationSignature((A,), C)
    comp_schema = composed_relation_schema(S, R)

    # 1. Prove totality: ∀a∈A, ∃c∈C, ∃b∈B, R(a, b) ∧ S(b, c)
    tot_target = relational_totality_formula(comp_sig, comp_schema)
    prems_tot = (
        TheoremPremise(declaration_ref(R.totality)),
        TheoremPremise(declaration_ref(S.totality)),
    )
    bt = _CertBuilder()
    a_v = ParameterTerm("comp_tot_a", ObjectKind)
    b_v = ParameterTerm("comp_tot_b", ObjectKind)
    c_v = ParameterTerm("comp_tot_c", ObjectKind)
    # hyps: 1=R_tot, 2=S_tot, 3=(a∈A)
    h_ex_b = _fa_e!(bt, _hyp!(bt, 1), a_v)
    h_ex_c = _fa_e!(bt, _hyp!(bt, 2), b_v)
    # Inside ExistsElim(b_v): hyp 4 = R(a, b), hyp 5 = b∈B? No: SetSemantics ExistsElim
    # adds (b∈B) and body(b) as hypotheses:
    # Actually let's check exact hypothesis indexing:
    # Prems 1, 2; ForAllIntro(a_v): hyp 3 = (a∈A)
    # ExistsElim(h_ex_b, b_v): adds hyp 4 = (b∈B), hyp 5 = R(a, b)
    # ExistsElim(h_ex_c, c_v): adds hyp 6 = (c∈C), hyp 7 = S(b, c)
    ctx_ac = FormationContext(membership_formula(a_v, A.symbol), membership_formula(c_v, C.symbol))
    ctx_a = FormationContext(membership_formula(a_v, A.symbol))
    ex_b_body = exists_in(B.symbol; context=ctx_ac) do b, ctx_
        and_formula(
            instantiate_relation_schema(R.rel_schema, FormalTerm[a_v], b; context=ctx_),
            instantiate_relation_schema(S.rel_schema, FormalTerm[b], c_v; context=ctx_))
    end
    ex_c_body = exists_in(C.symbol; context=ctx_a) do c, ctx_c
        exists_in(B.symbol; context=ctx_c) do b, ctx_
            and_formula(
                instantiate_relation_schema(R.rel_schema, FormalTerm[a_v], b; context=ctx_),
                instantiate_relation_schema(S.rel_schema, FormalTerm[b], c; context=ctx_))
        end
    end
    h_conj = _and_i!(bt, _hyp!(bt, 5), _hyp!(bt, 7))
    h_in_b = _ex_i!(bt, ex_b_body, b_v, h_conj)
    h_in_c = _ex_i!(bt, ex_c_body, c_v, h_in_b)
    h_elim_c = _ex_e!(bt, h_ex_c, c_v, h_in_c)
    h_elim_b = _ex_e!(bt, h_ex_b, b_v, h_elim_c)
    root_t = _fa_i!(bt, tot_target, a_v, h_elim_b)
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, prems_tot, _finish(bt, root_t)))

    # 2. Prove respectfulness:
    # ∀a,a'∈A, ∀c,c'∈C, (a =_A a' ∧ ((∃b∈B, R(a,b)∧S(b,c)) ∧ (∃b'∈B, R(a',b')∧S(b',c')))) ⇒ c =_C c'
    rsp_target = relational_respectfulness_formula(comp_sig, comp_schema)
    prems_rsp = (
        TheoremPremise(declaration_ref(R.respectfulness)),
        TheoremPremise(declaration_ref(S.respectfulness)),
    )
    br = _CertBuilder()
    a1 = ParameterTerm("comp_rsp_a1", ObjectKind)
    a2 = ParameterTerm("comp_rsp_a2", ObjectKind)
    c1 = ParameterTerm("comp_rsp_c1", ObjectKind)
    c2 = ParameterTerm("comp_rsp_c2", ObjectKind)
    b1 = ParameterTerm("comp_rsp_b1", ObjectKind)
    b2 = ParameterTerm("comp_rsp_b2", ObjectKind)
    # prems 1=R_rsp, 2=S_rsp
    # 3=a1∈A, 4=a2∈A, 5=c1∈C, 6=c2∈C, 7=ant
    ctx_all = FormationContext(membership_formula(a1, A.symbol), membership_formula(a2, A.symbol),
                               membership_formula(c1, C.symbol), membership_formula(c2, C.symbol))
    ctx_a1a2c1 = FormationContext(membership_formula(a1, A.symbol), membership_formula(a2, A.symbol),
                                  membership_formula(c1, C.symbol))
    ctx_a1a2 = FormationContext(membership_formula(a1, A.symbol), membership_formula(a2, A.symbol))
    ctx_a1 = FormationContext(membership_formula(a1, A.symbol))
    ex1 = exists_in(B.symbol; context=ctx_a1a2c1) do b, ctx_
        and_formula(
            instantiate_relation_schema(R.rel_schema, FormalTerm[a1], b; context=ctx_),
            instantiate_relation_schema(S.rel_schema, FormalTerm[b], c1; context=ctx_))
    end
    ex2 = exists_in(B.symbol; context=ctx_all) do b, ctx_
        and_formula(
            instantiate_relation_schema(R.rel_schema, FormalTerm[a2], b; context=ctx_),
            instantiate_relation_schema(S.rel_schema, FormalTerm[b], c2; context=ctx_))
    end
    ant_r = and_formula(
        element_equality_formula(A.symbol, a1, a2; formation_context=ctx_all),
        and_formula(ex1, ex2))
    h_ant = _hyp!(br, 7)
    h_eq_a = _and_l!(br, h_ant)
    h_ex1 = _and_l!(br, _and_r!(br, h_ant))
    h_ex2 = _and_r!(br, _and_r!(br, h_ant))
    # ExistsElim(h_ex1, b1): hyp 8=(b1∈B), hyp 9=(R(a1,b1) ∧ S(b1,c1))
    # ExistsElim(h_ex2, b2): hyp 10=(b2∈B), hyp 11=(R(a2,b2) ∧ S(b2,c2))
    h_r1 = _and_l!(br, _hyp!(br, 9))
    h_s1 = _and_r!(br, _hyp!(br, 9))
    h_r2 = _and_l!(br, _hyp!(br, 11))
    h_s2 = _and_r!(br, _hyp!(br, 11))
    # From R_rsp: b1 =_B b2
    h_eq_b = _imp_e!(br,
        _fa_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 1), a1), a2), b1), b2),
        _and_i!(br, h_eq_a, _and_i!(br, h_r1, h_r2)))
    # From S_rsp: c1 =_C c2
    h_eq_c = _imp_e!(br,
        _fa_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 2), b1), b2), c1), c2),
        _and_i!(br, h_eq_b, _and_i!(br, h_s1, h_s2)))
    h_e2 = _ex_e!(br, h_ex2, b2, h_eq_c)
    h_e1 = _ex_e!(br, h_ex1, b1, h_e2)
    h_imp = _imp_i!(br, ant_r, h_e1)

    f_c2 = forall_in(C.symbol; context=ctx_a1a2c1) do c2_, ctx_
        implies_formula(
            and_formula(
                element_equality_formula(A.symbol, a1, a2; formation_context=ctx_),
                and_formula(ex1,
                    exists_in(B.symbol; context=ctx_) do b, ctx_b
                        and_formula(
                            instantiate_relation_schema(R.rel_schema, FormalTerm[a2], b; context=ctx_b),
                            instantiate_relation_schema(S.rel_schema, FormalTerm[b], c2_; context=ctx_b))
                    end)),
            element_equality_formula(C.symbol, c1, c2_; formation_context=ctx_))
    end
    f_c1 = forall_in(C.symbol; context=ctx_a1a2) do c1_, ctx1
        forall_in(C.symbol; context=ctx1) do c2_, ctx_
            implies_formula(
                and_formula(
                    element_equality_formula(A.symbol, a1, a2; formation_context=ctx_),
                    and_formula(
                        exists_in(B.symbol; context=ctx_) do b, ctx_b
                            and_formula(
                                instantiate_relation_schema(R.rel_schema, FormalTerm[a1], b; context=ctx_b),
                                instantiate_relation_schema(S.rel_schema, FormalTerm[b], c1_; context=ctx_b))
                        end,
                        exists_in(B.symbol; context=ctx_) do b, ctx_b
                            and_formula(
                                instantiate_relation_schema(R.rel_schema, FormalTerm[a2], b; context=ctx_b),
                                instantiate_relation_schema(S.rel_schema, FormalTerm[b], c2_; context=ctx_b))
                        end)),
                element_equality_formula(C.symbol, c1_, c2_; formation_context=ctx_))
        end
    end
    f_a2 = forall_in(A.symbol; context=ctx_a1) do a2_, ctx2
        forall_in(C.symbol; context=ctx2) do c1_, ctx1
            forall_in(C.symbol; context=ctx1) do c2_, ctx_
                implies_formula(
                    and_formula(
                        element_equality_formula(A.symbol, a1, a2_; formation_context=ctx_),
                        and_formula(
                            exists_in(B.symbol; context=ctx_) do b, ctx_b
                                and_formula(
                                    instantiate_relation_schema(R.rel_schema, FormalTerm[a1], b; context=ctx_b),
                                    instantiate_relation_schema(S.rel_schema, FormalTerm[b], c1_; context=ctx_b))
                            end,
                            exists_in(B.symbol; context=ctx_) do b, ctx_b
                                and_formula(
                                    instantiate_relation_schema(R.rel_schema, FormalTerm[a2_], b; context=ctx_b),
                                    instantiate_relation_schema(S.rel_schema, FormalTerm[b], c2_; context=ctx_b))
                            end)),
                    element_equality_formula(C.symbol, c1_, c2_; formation_context=ctx_))
            end
        end
    end
    root_r = _fa_i!(br, rsp_target, a1, _fa_i!(br, f_a2, a2, _fa_i!(br, f_c1, c1, _fa_i!(br, f_c2, c2, h_imp))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_rsp, _finish(br, root_r)))

    # 3. Derive functionality from respectfulness + A.refl_ref
    t3, fn_thm = _prove_unary_functionality_from_respectfulness(
        t2, A, C, comp_sig, comp_schema, rsp_thm, key, name)

    rel_op = qualify_relational_operation(t3, key, name, comp_sig, comp_schema, tot_thm, fn_thm, rsp_thm)
    return (t3, rel_op)
end

"""Helper: derive unary functionality from respectfulness + domain reflexivity (`KernelChecked`)."""
function _prove_unary_functionality_from_respectfulness(
        theory::TheorySnapshot,
        A::AlgebraicCarrier,
        B::AlgebraicCarrier,
        sig::OperationSignature,
        rel_schema::FormalFormula,
        rsp_thm::Theorem,
        key::String,
        name::String)
    fn_target = relational_functionality_formula(sig, rel_schema)
    prems = (
        TheoremPremise(declaration_ref(rsp_thm)),
        AdmissionAssumptionPremise(A.refl_ref),
    )
    b = _CertBuilder()
    x = ParameterTerm("fn_x", ObjectKind)
    y1 = ParameterTerm("fn_y1", ObjectKind)
    y2 = ParameterTerm("fn_y2", ObjectKind)
    ctx_xy1y2 = FormationContext(membership_formula(x, A.symbol), membership_formula(y1, B.symbol), membership_formula(y2, B.symbol))
    ctx_xy1 = FormationContext(membership_formula(x, A.symbol), membership_formula(y1, B.symbol))
    ctx_x = FormationContext(membership_formula(x, A.symbol))
    # prems 1=rsp, 2=A_refl; 3=x∈A, 4=y1∈B, 5=y2∈B, 6=(R(x,y1) ∧ R(x,y2))
    ant = and_formula(
        instantiate_relation_schema(rel_schema, FormalTerm[x], y1; context=ctx_xy1y2),
        instantiate_relation_schema(rel_schema, FormalTerm[x], y2; context=ctx_xy1y2))
    h_refl = _fa_e!(b, _hyp!(b, 2), x)
    h_eq = _imp_e!(b,
        _fa_e!(b, _fa_e!(b, _fa_e!(b, _fa_e!(b, _hyp!(b, 1), x), x), y1), y2),
        _and_i!(b, h_refl, _hyp!(b, 6)))
    h_imp = _imp_i!(b, ant, h_eq)
    f_y2 = forall_in(B.symbol; context=ctx_xy1) do y2_, ctx_
        implies_formula(
            and_formula(
                instantiate_relation_schema(rel_schema, FormalTerm[x], y1; context=ctx_),
                instantiate_relation_schema(rel_schema, FormalTerm[x], y2_; context=ctx_)),
            element_equality_formula(B.symbol, y1, y2_; formation_context=ctx_))
    end
    f_y1 = forall_in(B.symbol; context=ctx_x) do y1_, ctx1
        forall_in(B.symbol; context=ctx1) do y2_, ctx_
            implies_formula(
                and_formula(
                    instantiate_relation_schema(rel_schema, FormalTerm[x], y1_; context=ctx_),
                    instantiate_relation_schema(rel_schema, FormalTerm[x], y2_; context=ctx_)),
                element_equality_formula(B.symbol, y1_, y2_; formation_context=ctx_))
        end
    end
    root = _fa_i!(b, fn_target, x, _fa_i!(b, f_y1, y1, _fa_i!(b, f_y2, y2, h_imp)))
    return declare_theorem(theory, "$(key)_functionality", "$(name) Functionality",
        fn_target, checked_proof(theory, fn_target, prems, _finish(b, root)))
end

# ---------------------------------------------------------------------------
# ST2-C Bridge: Elevate Unary RelationalOperation -> MapDeclaration
# ---------------------------------------------------------------------------

"""
    form_map_from_functional_relation(theory::TheorySnapshot,
        rel_op::RelationalOperation, map_key::String, map_name::String;
        provider = SetSemantics._st2_set_theory_provider(),
        capability_id = "settheory.functional_relation_map.v1") -> NamedTuple

Elevate a qualified unary `RelationalOperation` `R : A ↝ B` into a foundation-constructed
`MapDeclaration` `f : A → B` with its constructed function graph `Γ_f ⊆ A × B`.
REJECTS non-trivial setoid codomains (`B` must have strict equality interpretation).
"""
function form_map_from_functional_relation(
        theory::TheorySnapshot,
        rel_op::RelationalOperation,
        map_key::String,
        map_name::String;
        provider = SetSemantics._st2_set_theory_provider(),
        capability_id::String = "settheory.functional_relation_map.v1")
    arity(rel_op.signature) == 1 || throw(ArgumentError(
        "form_map_from_functional_relation requires a unary RelationalOperation"))
    A = rel_op.signature.input_sorts[1]
    B = rel_op.signature.output_sort
    spec = SetSemantics._build_functional_relation_map_spec(
        theory, A.decl, B.decl, rel_op.rel_schema,
        declaration_ref(rel_op.totality),
        declaration_ref(rel_op.functionality),
        declaration_ref(rel_op.respectfulness))
    return SetSemantics._admit_functional_relation_map(
        theory, spec, provider.capabilities, provider.issuers, capability_id, map_key;
        display_name=map_name)
end

# ---------------------------------------------------------------------------
# ST2-E.1 & E.2: Composite Map & Domain Restriction Map
# ---------------------------------------------------------------------------

"""Helper: build & prove a unary `RelationalOperation` for `R(a, c) := c =_C expr(a)`
where `expr(a) = g(f(a))`."""
function _construct_composed_map_relational_op(
        theory::TheorySnapshot,
        A::AlgebraicCarrier, B::AlgebraicCarrier, C::AlgebraicCarrier,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        g_map::MapDeclaration, g_resp_ref::AdmissionAssumptionRef,
        key::String, name::String)
    f_sym = formal_symbol(f_map)
    g_sym = formal_symbol(g_map)
    sig = OperationSignature((A,), C)
    schema = build_relation_schema(sig, (a, c) ->
        element_equality_formula(C.symbol, c, apply_term(g_sym, apply_term(f_sym, a))))

    # Totality: ∀a∈A, ∃c∈C, c =_C g(f(a))  (witness c = g(f(a)), C_refl)
    tot_target = relational_totality_formula(sig, schema)
    bt = _CertBuilder()
    a_v = ParameterTerm("cm_tot_a", ObjectKind)
    ctx_a = FormationContext(membership_formula(a_v, A.symbol))
    gfa = apply_term(g_sym, apply_term(f_sym, a_v; context=ctx_a); context=ctx_a)
    ex_c = exists_in(C.symbol; context=ctx_a) do c, ctx_ac
        element_equality_formula(C.symbol, c, gfa; formation_context=ctx_ac)
    end
    h_refl = _fa_e!(bt, _hyp!(bt, 1), gfa)
    root_t = _fa_i!(bt, tot_target, a_v, _ex_i!(bt, ex_c, gfa, h_refl))
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, (AdmissionAssumptionPremise(C.refl_ref),), _finish(bt, root_t)))

    # Respectfulness: (a1 =_A a2 ∧ (c1 =_C g(f(a1)) ∧ c2 =_C g(f(a2)))) ⇒ c1 =_C c2
    rsp_target = relational_respectfulness_formula(sig, schema)
    prems_r = (
        AdmissionAssumptionPremise(f_resp_ref),
        AdmissionAssumptionPremise(g_resp_ref),
        AdmissionAssumptionPremise(C.sym_ref),
        AdmissionAssumptionPremise(C.trans_ref),
    )
    br = _CertBuilder()
    a1 = ParameterTerm("cm_r_a1", ObjectKind)
    a2 = ParameterTerm("cm_r_a2", ObjectKind)
    c1 = ParameterTerm("cm_r_c1", ObjectKind)
    c2 = ParameterTerm("cm_r_c2", ObjectKind)
    ctx = FormationContext(membership_formula(a1, A.symbol), membership_formula(a2, A.symbol),
                           membership_formula(c1, C.symbol), membership_formula(c2, C.symbol))
    fa1 = apply_term(f_sym, a1; context=ctx)
    fa2 = apply_term(f_sym, a2; context=ctx)
    gfa1 = apply_term(g_sym, fa1; context=ctx)
    gfa2 = apply_term(g_sym, fa2; context=ctx)
    ant = and_formula(
        element_equality_formula(A.symbol, a1, a2; formation_context=ctx),
        and_formula(
            element_equality_formula(C.symbol, c1, gfa1; formation_context=ctx),
            element_equality_formula(C.symbol, c2, gfa2; formation_context=ctx)))
    # prems 1..4; 5=a1, 6=a2, 7=c1, 8=c2, 9=ant
    h_eq_a = _and_l!(br, _hyp!(br, 9))
    h_c1 = _and_l!(br, _and_r!(br, _hyp!(br, 9)))
    h_c2 = _and_r!(br, _and_r!(br, _hyp!(br, 9)))
    h_fa = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 1), a1), a2), h_eq_a)
    h_gfa = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 2), fa1), fa2), h_fa)
    h_c1_gfa2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 4), c1), gfa1), gfa2),
        _and_i!(br, h_c1, h_gfa))
    h_gfa2_c2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), c2), gfa2), h_c2)
    h_c1_c2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 4), c1), gfa2), c2),
        _and_i!(br, h_c1_gfa2, h_gfa2_c2))
    h_imp = _imp_i!(br, ant, h_c1_c2)

    ctx_a1a2c1 = FormationContext(membership_formula(a1, A.symbol), membership_formula(a2, A.symbol), membership_formula(c1, C.symbol))
    ctx_a1a2 = FormationContext(membership_formula(a1, A.symbol), membership_formula(a2, A.symbol))
    ctx_a1 = FormationContext(membership_formula(a1, A.symbol))
    f_c2 = forall_in(C.symbol; context=ctx_a1a2c1) do c2_, ctx_
        implies_formula(
            and_formula(element_equality_formula(A.symbol, a1, a2; formation_context=ctx_),
                and_formula(element_equality_formula(C.symbol, c1, gfa1; formation_context=ctx_),
                    element_equality_formula(C.symbol, c2_, gfa2; formation_context=ctx_))),
            element_equality_formula(C.symbol, c1, c2_; formation_context=ctx_))
    end
    f_c1 = forall_in(C.symbol; context=ctx_a1a2) do c1_, ctx1
        forall_in(C.symbol; context=ctx1) do c2_, ctx_
            implies_formula(
                and_formula(element_equality_formula(A.symbol, a1, a2; formation_context=ctx_),
                    and_formula(element_equality_formula(C.symbol, c1_, gfa1; formation_context=ctx_),
                        element_equality_formula(C.symbol, c2_, gfa2; formation_context=ctx_))),
                element_equality_formula(C.symbol, c1_, c2_; formation_context=ctx_))
        end
    end
    f_a2 = forall_in(A.symbol; context=ctx_a1) do a2_, ctx2
        forall_in(C.symbol; context=ctx2) do c1_, ctx1
            forall_in(C.symbol; context=ctx1) do c2_, ctx_
                implies_formula(
                    and_formula(element_equality_formula(A.symbol, a1, a2_; formation_context=ctx_),
                        and_formula(element_equality_formula(C.symbol, c1_, gfa1; formation_context=ctx_),
                            element_equality_formula(C.symbol, c2_, apply_term(g_sym, apply_term(f_sym, a2_; context=ctx_); context=ctx_); formation_context=ctx_))),
                    element_equality_formula(C.symbol, c1_, c2_; formation_context=ctx_))
            end
        end
    end
    root_r = _fa_i!(br, rsp_target, a1, _fa_i!(br, f_a2, a2, _fa_i!(br, f_c1, c1, _fa_i!(br, f_c2, c2, h_imp))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_r, _finish(br, root_r)))

    t3, fn_thm = _prove_unary_functionality_from_respectfulness(t2, A, C, sig, schema, rsp_thm, key, name)
    rel_op = qualify_relational_operation(t3, key, name, sig, schema, tot_thm, fn_thm, rsp_thm)
    return (t3, rel_op)
end

"""
    construct_composite_map(theory::TheorySnapshot,
        g_map::MapDeclaration, g_resp_ref::AdmissionAssumptionRef,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        A::AlgebraicCarrier, B::AlgebraicCarrier, C::AlgebraicCarrier,
        key::String, name::String; provider) -> NamedTuple

Construct the composite `g ∘ f : A → C` via ST2 functional-relation map formation.
If `C` has strict equality, returns a newly constructed `MapDeclaration` `h : A → C`
with `∀a∈A, h(a) =_C g(f(a))`; otherwise returns a qualified `RelationalOperation`.
"""
function construct_composite_map(
        theory::TheorySnapshot,
        g_map::MapDeclaration, g_resp_ref::AdmissionAssumptionRef,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        A::AlgebraicCarrier, B::AlgebraicCarrier, C::AlgebraicCarrier,
        key::String, name::String;
        provider = SetSemantics._st2_set_theory_provider())
    t1, rel_op = _construct_composed_map_relational_op(
        theory, A, B, C, f_map, f_resp_ref, g_map, g_resp_ref, "$(key)_rel", "$(name) Rel")
    if SetSemantics._is_strict_equality_interpretation(carrier_equality_interpretation(C.decl))
        map_res = form_map_from_functional_relation(t1, rel_op, key, name; provider=provider)
        return (theory=map_res.theory, mode=:strict_map, map_result=map_res, relational_op=rel_op)
    else
        return (theory=t1, mode=:relational_operation, map_result=nothing, relational_op=rel_op)
    end
end

"""
    construct_domain_restriction_map(theory::TheorySnapshot,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        incl::SubcarrierInclusion, B::AlgebraicCarrier,
        key::String, name::String; provider) -> NamedTuple

Construct the domain restriction `f|_H : H → B` (where `incl : H → A` is a subcarrier
inclusion) as the composition `f ∘ ι` via ST2.
"""
function construct_domain_restriction_map(
        theory::TheorySnapshot,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        incl::SubcarrierInclusion, B::AlgebraicCarrier,
        key::String, name::String;
        provider = SetSemantics._st2_set_theory_provider())
    return construct_composite_map(
        theory, f_map, f_resp_ref,
        incl.inclusion_op.op_map, incl.inclusion_op.op_resp_ref,
        incl.sub_carrier, incl.parent_carrier, B,
        key, name; provider=provider)
end

# ---------------------------------------------------------------------------
# ST2-E.3: Cartesian Product Pairing Map ⟨f, g⟩ : X → A × B
# ---------------------------------------------------------------------------

"""
    construct_product_pairing_map(theory::TheorySnapshot,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        g_map::MapDeclaration, g_resp_ref::AdmissionAssumptionRef,
        X::AlgebraicCarrier, prod_res,
        key::String, name::String; provider) -> NamedTuple

Given `f : X → A`, `g : X → B`, and an ST1-constructed product `P = A × B`,
proves totality, functionality, and respectfulness of
`R(x, p) := π₁(p) =_A f(x) ∧ π₂(p) =_B g(x)` (`KernelChecked`), and forms
the pairing `MapDeclaration` `h : X → A × B` via `settheory.functional_relation_map.v1`.
"""
function construct_product_pairing_map(
        theory::TheorySnapshot,
        f_map::MapDeclaration, f_resp_ref::AdmissionAssumptionRef,
        g_map::MapDeclaration, g_resp_ref::AdmissionAssumptionRef,
        X::AlgebraicCarrier, prod_res,
        key::String, name::String;
        provider = SetSemantics._st2_set_theory_provider())
    A = prod_res.left_carrier
    B = prod_res.right_carrier
    P = prod_res.product_carrier
    f_sym = formal_symbol(f_map)
    g_sym = formal_symbol(g_map)
    pi1_sym = formal_symbol(prod_res.proj1)
    pi2_sym = formal_symbol(prod_res.proj2)

    sig = OperationSignature((X,), P)
    schema = build_relation_schema(sig, (x, p) ->
        and_formula(
            element_equality_formula(A.symbol, apply_term(pi1_sym, p), apply_term(f_sym, x)),
            element_equality_formula(B.symbol, apply_term(pi2_sym, p), apply_term(g_sym, x))))

    # 1. Totality from pair_exists_axiom
    tot_target = relational_totality_formula(sig, schema)
    bt = _CertBuilder()
    xv = ParameterTerm("pair_tot_x", ObjectKind)
    ctx_x = FormationContext(membership_formula(xv, X.symbol))
    fx = apply_term(f_sym, xv; context=ctx_x)
    gx = apply_term(g_sym, xv; context=ctx_x)
    root_t = _fa_i!(bt, tot_target, xv, _fa_e!(bt, _fa_e!(bt, _hyp!(bt, 1), fx), gx))
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target,
            (TopLevelAxiomPremise(declaration_ref(prod_res.pair_exists_axiom)),), _finish(bt, root_t)))

    # 2. Respectfulness from f_resp, g_resp, pair_unique_axiom, A.sym/trans, B.sym/trans
    rsp_target = relational_respectfulness_formula(sig, schema)
    prems_r = (
        TopLevelAxiomPremise(declaration_ref(prod_res.pair_unique_axiom)),
        AdmissionAssumptionPremise(f_resp_ref),
        AdmissionAssumptionPremise(g_resp_ref),
        AdmissionAssumptionPremise(A.sym_ref),
        AdmissionAssumptionPremise(A.trans_ref),
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
    )
    br = _CertBuilder()
    x1 = ParameterTerm("pair_r_x1", ObjectKind)
    x2 = ParameterTerm("pair_r_x2", ObjectKind)
    p1 = ParameterTerm("pair_r_p1", ObjectKind)
    p2 = ParameterTerm("pair_r_p2", ObjectKind)
    ctx = FormationContext(
        membership_formula(x1, X.symbol), membership_formula(x2, X.symbol),
        membership_formula(p1, P.symbol), membership_formula(p2, P.symbol))
    fx1 = apply_term(f_sym, x1; context=ctx); fx2 = apply_term(f_sym, x2; context=ctx)
    gx1 = apply_term(g_sym, x1; context=ctx); gx2 = apply_term(g_sym, x2; context=ctx)
    p1_1 = apply_term(pi1_sym, p1; context=ctx); p1_2 = apply_term(pi2_sym, p1; context=ctx)
    p2_1 = apply_term(pi1_sym, p2; context=ctx); p2_2 = apply_term(pi2_sym, p2; context=ctx)
    ant = and_formula(
        element_equality_formula(X.symbol, x1, x2; formation_context=ctx),
        and_formula(
            and_formula(element_equality_formula(A.symbol, p1_1, fx1; formation_context=ctx),
                        element_equality_formula(B.symbol, p1_2, gx1; formation_context=ctx)),
            and_formula(element_equality_formula(A.symbol, p2_1, fx2; formation_context=ctx),
                        element_equality_formula(B.symbol, p2_2, gx2; formation_context=ctx))))
    # prems 1..7; 8=x1, 9=x2, 10=p1, 11=p2, 12=ant
    h_eq_x = _and_l!(br, _hyp!(br, 12))
    h_mp1 = _and_l!(br, _and_r!(br, _hyp!(br, 12)))
    h_mp2 = _and_r!(br, _and_r!(br, _hyp!(br, 12)))
    h_p1_fx1 = _and_l!(br, h_mp1); h_p1_gx1 = _and_r!(br, h_mp1)
    h_p2_fx2 = _and_l!(br, h_mp2); h_p2_gx2 = _and_r!(br, h_mp2)

    h_fx = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 2), x1), x2), h_eq_x)
    h_gx = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), x1), x2), h_eq_x)
    h_p1_fx2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 5), p1_1), fx1), fx2),
        _and_i!(br, h_p1_fx1, h_fx))
    h_fx2_p2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 4), p2_1), fx2), h_p2_fx2)
    h_eq_1 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 5), p1_1), fx2), p2_1),
        _and_i!(br, h_p1_fx2, h_fx2_p2))

    h_p1_gx2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 7), p1_2), gx1), gx2),
        _and_i!(br, h_p1_gx1, h_gx))
    h_gx2_p2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 6), p2_2), gx2), h_p2_gx2)
    h_eq_2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 7), p1_2), gx2), p2_2),
        _and_i!(br, h_p1_gx2, h_gx2_p2))

    h_eq_p = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 1), p1), p2), _and_i!(br, h_eq_1, h_eq_2))
    h_imp = _imp_i!(br, ant, h_eq_p)

    ctx_x1x2p1 = FormationContext(membership_formula(x1, X.symbol), membership_formula(x2, X.symbol), membership_formula(p1, P.symbol))
    ctx_x1x2 = FormationContext(membership_formula(x1, X.symbol), membership_formula(x2, X.symbol))
    ctx_x1 = FormationContext(membership_formula(x1, X.symbol))
    f_p2 = forall_in(P.symbol; context=ctx_x1x2p1) do p2_, ctx_
        implies_formula(
            and_formula(element_equality_formula(X.symbol, x1, x2; formation_context=ctx_),
                and_formula(
                    and_formula(element_equality_formula(A.symbol, p1_1, fx1; formation_context=ctx_),
                                element_equality_formula(B.symbol, p1_2, gx1; formation_context=ctx_)),
                    and_formula(element_equality_formula(A.symbol, apply_term(pi1_sym, p2_; context=ctx_), fx2; formation_context=ctx_),
                                element_equality_formula(B.symbol, apply_term(pi2_sym, p2_; context=ctx_), gx2; formation_context=ctx_)))),
            element_equality_formula(P.symbol, p1, p2_; formation_context=ctx_))
    end
    f_p1 = forall_in(P.symbol; context=ctx_x1x2) do p1_, ctx1
        forall_in(P.symbol; context=ctx1) do p2_, ctx_
            implies_formula(
                and_formula(element_equality_formula(X.symbol, x1, x2; formation_context=ctx_),
                    and_formula(
                        and_formula(element_equality_formula(A.symbol, apply_term(pi1_sym, p1_; context=ctx_), fx1; formation_context=ctx_),
                                    element_equality_formula(B.symbol, apply_term(pi2_sym, p1_; context=ctx_), gx1; formation_context=ctx_)),
                        and_formula(element_equality_formula(A.symbol, apply_term(pi1_sym, p2_; context=ctx_), fx2; formation_context=ctx_),
                                    element_equality_formula(B.symbol, apply_term(pi2_sym, p2_; context=ctx_), gx2; formation_context=ctx_)))),
                element_equality_formula(P.symbol, p1_, p2_; formation_context=ctx_))
        end
    end
    f_x2 = forall_in(X.symbol; context=ctx_x1) do x2_, ctx2
        forall_in(P.symbol; context=ctx2) do p1_, ctx1
            forall_in(P.symbol; context=ctx1) do p2_, ctx_
                implies_formula(
                    and_formula(element_equality_formula(X.symbol, x1, x2_; formation_context=ctx_),
                        and_formula(
                            and_formula(element_equality_formula(A.symbol, apply_term(pi1_sym, p1_; context=ctx_), fx1; formation_context=ctx_),
                                        element_equality_formula(B.symbol, apply_term(pi2_sym, p1_; context=ctx_), gx1; formation_context=ctx_)),
                            and_formula(element_equality_formula(A.symbol, apply_term(pi1_sym, p2_; context=ctx_), apply_term(f_sym, x2_; context=ctx_); formation_context=ctx_),
                                        element_equality_formula(B.symbol, apply_term(pi2_sym, p2_; context=ctx_), apply_term(g_sym, x2_; context=ctx_); formation_context=ctx_)))),
                    element_equality_formula(P.symbol, p1_, p2_; formation_context=ctx_))
            end
        end
    end
    root_r = _fa_i!(br, rsp_target, x1, _fa_i!(br, f_x2, x2, _fa_i!(br, f_p1, p1, _fa_i!(br, f_p2, p2, h_imp))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_r, _finish(br, root_r)))

    t3, fn_thm = _prove_unary_functionality_from_respectfulness(t2, X, P, sig, schema, rsp_thm, key, name)
    rel_op = qualify_relational_operation(t3, "$(key)_rel", "$(name) Rel", sig, schema, tot_thm, fn_thm, rsp_thm)

    map_res = form_map_from_functional_relation(t3, rel_op, key, name; provider=provider)
    return (theory=map_res.theory, map_result=map_res, relational_op=rel_op)
end

# ---------------------------------------------------------------------------
# ST2-E.4: Relational & Strict Inverse Map
# ---------------------------------------------------------------------------

"""
    construct_relational_inverse(theory::TheorySnapshot,
        f_map::MapDeclaration, A::AlgebraicCarrier, B::AlgebraicCarrier,
        inj_ev::AlgebraicEvidence, surj_ev::AlgebraicEvidence,
        key::String, name::String; provider) -> NamedTuple

Given `f : A → B` with injectivity (`∀a,a'∈A, f(a) =_B f(a') ⇒ a =_A a'`) and
surjectivity (`∀b∈B, ∃a∈A, f(a) =_B b`), constructs the relational inverse
`R_{f⁻¹}(b, a) := f(a) =_B b` (`KernelChecked` totality, functionality, respectfulness).
Elevates to a `MapDeclaration` `f⁻¹ : B → A` ONLY if `A` has strict equality;
otherwise preserves it as a qualified `RelationalOperation`.
"""
function construct_relational_inverse(
        theory::TheorySnapshot,
        f_map::MapDeclaration,
        A::AlgebraicCarrier,
        B::AlgebraicCarrier,
        inj_ev::AlgebraicEvidence,
        surj_ev::AlgebraicEvidence,
        key::String,
        name::String;
        provider = SetSemantics._st2_set_theory_provider())
    f_sym = formal_symbol(f_map)
    sig = OperationSignature((B,), A)
    schema = build_relation_schema(sig, (b, a) ->
        element_equality_formula(B.symbol, apply_term(f_sym, a), b))

    # Totality directly from surj_ev: ∀b∈B, ∃a∈A, f(a) =_B b
    tot_target = relational_totality_formula(sig, schema)
    bt = _CertBuilder()
    t1, tot_thm = declare_theorem(theory, "$(key)_totality", "$(name) Totality",
        tot_target, checked_proof(theory, tot_target, (_st2_ev_prem(surj_ev),), _finish(bt, _hyp!(bt, 1))))

    # Respectfulness: (b1 =_B b2 ∧ (f(a1) =_B b1 ∧ f(a2) =_B b2)) ⇒ a1 =_A a2
    rsp_target = relational_respectfulness_formula(sig, schema)
    prems_r = (
        _st2_ev_prem(inj_ev),
        AdmissionAssumptionPremise(B.sym_ref),
        AdmissionAssumptionPremise(B.trans_ref),
    )
    br = _CertBuilder()
    b1 = ParameterTerm("inv_r_b1", ObjectKind)
    b2 = ParameterTerm("inv_r_b2", ObjectKind)
    a1 = ParameterTerm("inv_r_a1", ObjectKind)
    a2 = ParameterTerm("inv_r_a2", ObjectKind)
    ctx = FormationContext(membership_formula(b1, B.symbol), membership_formula(b2, B.symbol),
                           membership_formula(a1, A.symbol), membership_formula(a2, A.symbol))
    fa1 = apply_term(f_sym, a1; context=ctx)
    fa2 = apply_term(f_sym, a2; context=ctx)
    ant = and_formula(
        element_equality_formula(B.symbol, b1, b2; formation_context=ctx),
        and_formula(element_equality_formula(B.symbol, fa1, b1; formation_context=ctx),
                    element_equality_formula(B.symbol, fa2, b2; formation_context=ctx)))
    # prems 1=inj, 2=B_sym, 3=B_trans; 4=b1, 5=b2, 6=a1, 7=a2, 8=ant
    h_b1_b2 = _and_l!(br, _hyp!(br, 8))
    h_fa1_b1 = _and_l!(br, _and_r!(br, _hyp!(br, 8)))
    h_fa2_b2 = _and_r!(br, _and_r!(br, _hyp!(br, 8)))
    h_fa1_b2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), fa1), b1), b2),
        _and_i!(br, h_fa1_b1, h_b1_b2))
    h_b2_fa2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 2), fa2), b2), h_fa2_b2)
    h_fa1_fa2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), fa1), b2), fa2),
        _and_i!(br, h_fa1_b2, h_b2_fa2))
    h_a1_a2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 1), a1), a2), h_fa1_fa2)
    h_imp = _imp_i!(br, ant, h_a1_a2)

    ctx_b1b2a1 = FormationContext(membership_formula(b1, B.symbol), membership_formula(b2, B.symbol), membership_formula(a1, A.symbol))
    ctx_b1b2 = FormationContext(membership_formula(b1, B.symbol), membership_formula(b2, B.symbol))
    ctx_b1 = FormationContext(membership_formula(b1, B.symbol))
    f_a2 = forall_in(A.symbol; context=ctx_b1b2a1) do a2_, ctx_
        implies_formula(
            and_formula(element_equality_formula(B.symbol, b1, b2; formation_context=ctx_),
                and_formula(element_equality_formula(B.symbol, fa1, b1; formation_context=ctx_),
                    element_equality_formula(B.symbol, apply_term(f_sym, a2_; context=ctx_), b2; formation_context=ctx_))),
            element_equality_formula(A.symbol, a1, a2_; formation_context=ctx_))
    end
    f_a1 = forall_in(A.symbol; context=ctx_b1b2) do a1_, ctx1
        forall_in(A.symbol; context=ctx1) do a2_, ctx_
            implies_formula(
                and_formula(element_equality_formula(B.symbol, b1, b2; formation_context=ctx_),
                    and_formula(element_equality_formula(B.symbol, apply_term(f_sym, a1_; context=ctx_), b1; formation_context=ctx_),
                        element_equality_formula(B.symbol, apply_term(f_sym, a2_; context=ctx_), b2; formation_context=ctx_))),
                element_equality_formula(A.symbol, a1_, a2_; formation_context=ctx_))
        end
    end
    f_b2 = forall_in(B.symbol; context=ctx_b1) do b2_, ctx2
        forall_in(A.symbol; context=ctx2) do a1_, ctx1
            forall_in(A.symbol; context=ctx1) do a2_, ctx_
                implies_formula(
                    and_formula(element_equality_formula(B.symbol, b1, b2_; formation_context=ctx_),
                        and_formula(element_equality_formula(B.symbol, apply_term(f_sym, a1_; context=ctx_), b1; formation_context=ctx_),
                            element_equality_formula(B.symbol, apply_term(f_sym, a2_; context=ctx_), b2_; formation_context=ctx_))),
                    element_equality_formula(A.symbol, a1_, a2_; formation_context=ctx_))
            end
        end
    end
    root_r = _fa_i!(br, rsp_target, b1, _fa_i!(br, f_b2, b2, _fa_i!(br, f_a1, a1, _fa_i!(br, f_a2, a2, h_imp))))
    t2, rsp_thm = declare_theorem(t1, "$(key)_respectfulness", "$(name) Respectfulness",
        rsp_target, checked_proof(t1, rsp_target, prems_r, _finish(br, root_r)))

    t3, fn_thm = _prove_unary_functionality_from_respectfulness(t2, B, A, sig, schema, rsp_thm, key, name)
    rel_op = qualify_relational_operation(t3, "$(key)_rel", "$(name) Rel", sig, schema, tot_thm, fn_thm, rsp_thm)

    if SetSemantics._is_strict_equality_interpretation(carrier_equality_interpretation(A.decl))
        map_res = form_map_from_functional_relation(t3, rel_op, key, name; provider=provider)
        return (theory=map_res.theory, mode=:strict_map, map_result=map_res, relational_op=rel_op)
    else
        return (theory=t3, mode=:relational_operation, map_result=nothing, relational_op=rel_op)
    end
end

# ---------------------------------------------------------------------------
# ST2-F: Quotient-Valued Map Contract (R_Q : A → Q from setoid-functional R : A ↝ B)
# ---------------------------------------------------------------------------

"""
    construct_quotient_valued_map(theory::TheorySnapshot,
        R::RelationalOperation, q_proj::QuotientProjection,
        key::String, name::String; provider) -> NamedTuple

Given a setoid-functional, total, respectful `R : A ↝ B` and a qualified
`QuotientProjection` `q : B → Q` (with `y =_B z ⇒ q(y) =_Q q(z)`), defines
`R_Q(x, c) := ∃y∈B, R(x, y) ∧ q(y) =_Q c`, proves totality, functionality,
and respectfulness (`KernelChecked`), and elevates to a `MapDeclaration`
`f_Q : A → Q` when `Q` has strict equality (without choosing representatives in `B`).
"""
function construct_quotient_valued_map(
        theory::TheorySnapshot,
        R::RelationalOperation,
        q_proj::QuotientProjection,
        key::String,
        name::String;
        provider = SetSemantics._st2_set_theory_provider())
    arity(R.signature) == 1 || throw(ArgumentError(
        "construct_quotient_valued_map requires a unary RelationalOperation"))
    A = R.signature.input_sorts[1]
    B = R.signature.output_sort
    B.symbol == q_proj.parent_carrier.symbol || throw(ArgumentError(
        "quotient projection source carrier does not match R codomain"))
    Q = q_proj.quotient_carrier
    q_sym = q_proj.proj_op.op_sym

    # Represent q : B → Q as a unary RelationalOperation S_q(y, c) := q(y) =_Q c
    # and compose S_q ∘ R via ST2-D!
    sig_q = OperationSignature((B,), Q)
    schema_q = build_relation_schema(sig_q, (y, c) ->
        element_equality_formula(Q.symbol, apply_term(q_sym, y), c))

    # Totality of S_q: ∀y∈B, ∃c∈Q, q(y) =_Q c  (witness c = q(y), Q.refl)
    tot_q_target = relational_totality_formula(sig_q, schema_q)
    bt = _CertBuilder()
    yv = ParameterTerm("qv_tot_y", ObjectKind)
    ctx_y = FormationContext(membership_formula(yv, B.symbol))
    qy = apply_term(q_sym, yv; context=ctx_y)
    ex_c = exists_in(Q.symbol; context=ctx_y) do c, ctx_yc
        element_equality_formula(Q.symbol, qy, c; formation_context=ctx_yc)
    end
    root_t = _fa_i!(bt, tot_q_target, yv, _ex_i!(bt, ex_c, qy, _fa_e!(bt, _hyp!(bt, 1), qy)))
    t1, tot_q = declare_theorem(theory, "$(key)_q_tot", "$(name) Q Totality",
        tot_q_target, checked_proof(theory, tot_q_target, (AdmissionAssumptionPremise(Q.refl_ref),), _finish(bt, root_t)))

    # Respectfulness of S_q: (y1 =_B y2 ∧ (q(y1) =_Q c1 ∧ q(y2) =_Q c2)) ⇒ c1 =_Q c2
    rsp_q_target = relational_respectfulness_formula(sig_q, schema_q)
    prems_r = (
        AdmissionAssumptionPremise(q_proj.proj_op.op_resp_ref),
        AdmissionAssumptionPremise(Q.sym_ref),
        AdmissionAssumptionPremise(Q.trans_ref),
    )
    br = _CertBuilder()
    y1 = ParameterTerm("qv_r_y1", ObjectKind)
    y2 = ParameterTerm("qv_r_y2", ObjectKind)
    c1 = ParameterTerm("qv_r_c1", ObjectKind)
    c2 = ParameterTerm("qv_r_c2", ObjectKind)
    ctx = FormationContext(membership_formula(y1, B.symbol), membership_formula(y2, B.symbol),
                           membership_formula(c1, Q.symbol), membership_formula(c2, Q.symbol))
    qy1 = apply_term(q_sym, y1; context=ctx)
    qy2 = apply_term(q_sym, y2; context=ctx)
    ant = and_formula(
        element_equality_formula(B.symbol, y1, y2; formation_context=ctx),
        and_formula(element_equality_formula(Q.symbol, qy1, c1; formation_context=ctx),
                    element_equality_formula(Q.symbol, qy2, c2; formation_context=ctx)))
    # prems 1..3; 4=y1, 5=y2, 6=c1, 7=c2, 8=ant
    h_y1_y2 = _and_l!(br, _hyp!(br, 8))
    h_qy1_c1 = _and_l!(br, _and_r!(br, _hyp!(br, 8)))
    h_qy2_c2 = _and_r!(br, _and_r!(br, _hyp!(br, 8)))
    h_qy1_qy2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 1), y1), y2), h_y1_y2)
    h_c1_qy1 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 2), qy1), c1), h_qy1_c1)
    h_c1_qy2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), c1), qy1), qy2),
        _and_i!(br, h_c1_qy1, h_qy1_qy2))
    h_c1_c2 = _imp_e!(br, _fa_e!(br, _fa_e!(br, _fa_e!(br, _hyp!(br, 3), c1), qy2), c2),
        _and_i!(br, h_c1_qy2, h_qy2_c2))
    h_imp = _imp_i!(br, ant, h_c1_c2)

    ctx_y1y2c1 = FormationContext(membership_formula(y1, B.symbol), membership_formula(y2, B.symbol), membership_formula(c1, Q.symbol))
    ctx_y1y2 = FormationContext(membership_formula(y1, B.symbol), membership_formula(y2, B.symbol))
    ctx_y1 = FormationContext(membership_formula(y1, B.symbol))
    f_c2 = forall_in(Q.symbol; context=ctx_y1y2c1) do c2_, ctx_
        implies_formula(
            and_formula(element_equality_formula(B.symbol, y1, y2; formation_context=ctx_),
                and_formula(element_equality_formula(Q.symbol, qy1, c1; formation_context=ctx_),
                    element_equality_formula(Q.symbol, qy2, c2_; formation_context=ctx_))),
            element_equality_formula(Q.symbol, c1, c2_; formation_context=ctx_))
    end
    f_c1 = forall_in(Q.symbol; context=ctx_y1y2) do c1_, ctx1
        forall_in(Q.symbol; context=ctx1) do c2_, ctx_
            implies_formula(
                and_formula(element_equality_formula(B.symbol, y1, y2; formation_context=ctx_),
                    and_formula(element_equality_formula(Q.symbol, qy1, c1_; formation_context=ctx_),
                        element_equality_formula(Q.symbol, qy2, c2_; formation_context=ctx_))),
                element_equality_formula(Q.symbol, c1_, c2_; formation_context=ctx_))
        end
    end
    f_y2 = forall_in(B.symbol; context=ctx_y1) do y2_, ctx2
        forall_in(Q.symbol; context=ctx2) do c1_, ctx1
            forall_in(Q.symbol; context=ctx1) do c2_, ctx_
                implies_formula(
                    and_formula(element_equality_formula(B.symbol, y1, y2_; formation_context=ctx_),
                        and_formula(element_equality_formula(Q.symbol, qy1, c1_; formation_context=ctx_),
                            element_equality_formula(Q.symbol, apply_term(q_sym, y2_; context=ctx_), c2_; formation_context=ctx_))),
                    element_equality_formula(Q.symbol, c1_, c2_; formation_context=ctx_))
            end
        end
    end
    root_r = _fa_i!(br, rsp_q_target, y1, _fa_i!(br, f_y2, y2, _fa_i!(br, f_c1, c1, _fa_i!(br, f_c2, c2, h_imp))))
    t2, rsp_q = declare_theorem(t1, "$(key)_q_rsp", "$(name) Q Respectfulness",
        rsp_q_target, checked_proof(t1, rsp_q_target, prems_r, _finish(br, root_r)))

    t3, fn_q = _prove_unary_functionality_from_respectfulness(t2, B, Q, sig_q, schema_q, rsp_q, "$(key)_q", "$(name) Q")
    S_q = qualify_relational_operation(t3, "$(key)_q", "$(name) Q", sig_q, schema_q,
        tot_q, fn_q, rsp_q)

    # Compose S_q ∘ R via ST2-D!
    t4, R_Q = compose_relational_operations(t3, S_q, R, "$(key)_RQ", "$(name) RQ")

    if SetSemantics._is_strict_equality_interpretation(carrier_equality_interpretation(Q.decl))
        map_res = form_map_from_functional_relation(t4, R_Q, key, name; provider=provider)
        return (theory=map_res.theory, mode=:strict_quotient_map, map_result=map_res, relational_op=R_Q)
    else
        return (theory=t4, mode=:relational_operation, map_result=nothing, relational_op=R_Q)
    end
end
