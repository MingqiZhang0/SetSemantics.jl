# JMC-GEN3A: Definitional Relation Abbreviations & Certified Fold/Unfold
#
# Provides a formal mechanism to abbreviate complex relational operation schemas
# (e.g., ST3 quotient operations with 4 nested ExistsIn binders) by a fresh
# `RelationDeclaration` `R` with an explicit definitional biconditional:
#
#   ∀x1..xn, ∀v, (R_abbr(x1..xn, v) ⇒ P(x1..xn, v)) ∧ (P(x1..xn, v) ⇒ R_abbr(x1..xn, v))
#
# Authority Honesty (Section 36.1):
#   - `SetSemantics.Definition` currently only admits `ObjectKind` terms, not
#     parameterized relations.
#   - Therefore, this module reuses SetSemantics's existing `RelationDeclaration`
#     (`AdmissionChecked`) and records the definitional biconditional as an explicit
#     `Axiom` (`Assumed`, conservatively validated for freshness, closedness, and
#     acyclicity against the pre-extension `TheorySnapshot`).
#   - Fold and unfold use ONLY standard natural deduction (`ForAllElim`, `AndElim`,
#     `ImplicationElim`) — zero new kernel rules, zero new wire tags!
#   - Qualification transfer (`totality`, `functionality`, `respectfulness`) produces
#     genuine `KernelChecked` `Theorem`s derived from the original operation.

"""
    DefinitionalRelation

Formal record of a definitional relation abbreviation `R_abbr ⇔ P` over a
`TheorySnapshot`, preserving full provenance, freshness, and biconditional evidence.
"""
struct DefinitionalRelation
    key::String
    name::String
    signature::OperationSignature
    original_schema::FormalFormula
    abbreviated_schema::FormalFormula
    relation_decl::RelationDeclaration
    relation_sym::FormalRelationSymbol
    biconditional_axiom::Axiom
    source_theory_digest::SemanticDigest
end

"""
    definitional_biconditional_formula(sig::OperationSignature,
        abbr_schema::FormalFormula, orig_schema::FormalFormula) -> FormalFormula

Formula: `∀x1..xn, ∀v, (abbr(xs, v) ⇒ orig(xs, v)) ∧ (orig(xs, v) ⇒ abbr(xs, v))`.
"""
function definitional_biconditional_formula(
        sig::OperationSignature,
        abbr_schema::FormalFormula,
        orig_schema::FormalFormula)
    n = arity(sig)
    T = output_sort(sig)
    function _build(idx::Int, xs::Vector{FormalTerm}, ctx::Union{Nothing, FormationContext})
        if idx > n
            return forall_in(T.symbol; name=:v, kind=ObjectKind, context=ctx) do v, ctx_v
                f_abbr = instantiate_relation_schema(abbr_schema, xs, v; context=ctx_v)
                f_orig = instantiate_relation_schema(orig_schema, xs, v; context=ctx_v)
                and_formula(implies_formula(f_abbr, f_orig), implies_formula(f_orig, f_abbr))
            end
        end
        Si = sig.input_sorts[idx]
        return forall_in(Si.symbol; name=Symbol("x", idx), kind=ObjectKind, context=ctx) do xi, ctx_i
            _build(idx + 1, vcat(xs, FormalTerm[xi]), ctx_i)
        end
    end
    return _build(1, FormalTerm[], nothing)
end

function _check_key_fresh(theory::TheorySnapshot, key::String)
    for entry in theory_entries(theory)
        semantic_key(entry.declaration) == key &&
            throw(ArgumentError("define_relation_abbreviation: semantic key '$key' already exists in theory"))
    end
    return nothing
end

"""
    define_relation_abbreviation(theory::TheorySnapshot,
        sig::OperationSignature,
        orig_schema::FormalFormula,
        key::String,
        name::String) -> (TheorySnapshot, DefinitionalRelation)

Introduce a fresh `RelationDeclaration` `R` abbreviating `orig_schema` for a
unary (arity 1) or binary (arity 2) operation signature `sig`:
1. Verifies `key` is fresh in `theory`.
2. Verifies `orig_schema` is closed, portable, and well-formed over `theory`
   BEFORE `R` is declared (guaranteeing no self-reference and no circular definitions).
3. For arity 1 (`S1 ↝ T`): declares `R : S1 × T` with atomic schema `R(x, v)`.
   For arity 2 (`S1 × S2 ↝ T`): constructs ST1 product `P = S1 × S2`, declares
   `R : P × T` with compact schema `∃p∈P, (p1(p)=x1 ∧ p2(p)=x2) ∧ R(p, v)`.
4. Declares the definitional biconditional `Axiom` `∀x1..xn, ∀v, R_abbr ⇔ P`.
"""
function define_relation_abbreviation(
        theory::TheorySnapshot,
        sig::OperationSignature,
        orig_schema::FormalFormula,
        key::String,
        name::String)
    n = arity(sig)
    (n == 1 || n == 2) || throw(ArgumentError(
        "define_relation_abbreviation: currently supports arity 1 or 2, got $n"))

    # 1. Freshness check
    _check_key_fresh(theory, key)
    _check_key_fresh(theory, "$(key).def")

    # 2. Well-formedness & acyclicity check in pre-extension theory
    verify_relation_schema_domains(sig, orig_schema)
    is_closed(orig_schema) || throw(ArgumentError("define_relation_abbreviation: orig_schema must be closed"))
    is_portable(orig_schema) || throw(ArgumentError("define_relation_abbreviation: orig_schema must be portable"))
    src_digest = theory_digest(theory)

    T = output_sort(sig)
    t = theory
    if n == 1
        S1 = sig.input_sorts[1]
        rc = relation_candidate(t, key, name, S1.decl, T.decl)
        obs = Tuple(assume_obligation(t, rc, lbl) for (lbl, _) in required_obligations(t, rc))
        t, r_decl = admit_mathematical(t, rc, obs)
        r_sym = formal_symbol(t, r_decl)
        abbr_schema = build_relation_schema(sig, (x, v) -> relation_formula(r_sym, x, v))
    else
        S1 = sig.input_sorts[1]
        S2 = sig.input_sorts[2]
        prod_res = construct_cartesian_product_carrier(t, S1, S2, "$(key).prod", "$(name)_prod")
        t = prod_res.theory
        P = prod_res.product_carrier
        p1 = formal_symbol(t, prod_res.proj1)
        p2 = formal_symbol(t, prod_res.proj2)
        rc = relation_candidate(t, key, name, P.decl, T.decl)
        obs = Tuple(assume_obligation(t, rc, lbl) for (lbl, _) in required_obligations(t, rc))
        t, r_decl = admit_mathematical(t, rc, obs)
        r_sym = formal_symbol(t, r_decl)
        abbr_schema = build_relation_schema(sig, (x1, x2, v) ->
            exists_in(P.symbol, p ->
                and_formula(
                    and_formula(
                        element_equality_formula(S1.symbol, apply_term(p1, p), x1),
                        element_equality_formula(S2.symbol, apply_term(p2, p), x2)),
                    relation_formula(r_sym, p, v))))
    end

    bicond_f = definitional_biconditional_formula(sig, abbr_schema, orig_schema)
    t, bicond_ax = declare_axiom(t, "$(key).def", "Def($name)", bicond_f)
    def_rel = DefinitionalRelation(key, name, sig, orig_schema, abbr_schema,
        r_decl, r_sym, bicond_ax, src_digest)
    return (t, def_rel)
end

"""
    _fold_definitional_node!(b::_CertBuilder, bicond_hyp::Int,
        xs::Vector{FormalTerm}, v::FormalTerm, orig_node::Int) -> Int

Pure natural-deduction Fold: from `P(xs, v)` derive `R_abbr(xs, v)` via `bicond_hyp`.
"""
function _fold_definitional_node!(b::_CertBuilder, bicond_hyp::Int,
        xs::Vector{FormalTerm}, v::FormalTerm, orig_node::Int)
    n = bicond_hyp
    for x in xs; n = _forall_elim!(b, n, x); end
    n = _forall_elim!(b, n, v)
    return _imp_elim!(b, _and_r!(b, n), orig_node)
end

"""
    _unfold_definitional_node!(b::_CertBuilder, bicond_hyp::Int,
        xs::Vector{FormalTerm}, v::FormalTerm, abbr_node::Int) -> Int

Pure natural-deduction Unfold: from `R_abbr(xs, v)` derive `P(xs, v)` via `bicond_hyp`.
"""
function _unfold_definitional_node!(b::_CertBuilder, bicond_hyp::Int,
        xs::Vector{FormalTerm}, v::FormalTerm, abbr_node::Int)
    n = bicond_hyp
    for x in xs; n = _forall_elim!(b, n, x); end
    n = _forall_elim!(b, n, v)
    return _imp_elim!(b, _and_l!(b, n), abbr_node)
end

"""
    abbreviate_relational_operation(theory::TheorySnapshot,
        op::RelationalOperation;
        key, name) -> (TheorySnapshot, RelationalOperation, DefinitionalRelation)

Create a definitional abbreviation `op_abbr` for a qualified `RelationalOperation` `op`,
and automatically prove `totality`, `functionality`, and `respectfulness` of `op_abbr`
as `KernelChecked` `Theorem`s via certified fold/unfold from `op`'s existing qualifications.
"""
function abbreviate_relational_operation(
        theory::TheorySnapshot,
        op::RelationalOperation;
        key::String = "gen3a.def.$(operation_key(op))",
        name::String = "Def($(op.name))")
    sig = op.signature
    n = arity(sig)
    T = output_sort(sig)

    t, def_rel = define_relation_abbreviation(theory, sig, op.rel_schema, key, name)
    abbr_schema = def_rel.abbreviated_schema
    bicond_prem = TopLevelAxiomPremise(declaration_ref(def_rel.biconditional_axiom))

    # 1. Transfer Totality: ∀x1..xn, ∃v∈T, R_abbr(xs, v)
    tot_target = relational_totality_formula(sig, abbr_schema)
    bt = _CertBuilder()
    xs_t = ParameterTerm[ParameterTerm("dt_x_$i", ObjectKind) for i in 1:n]
    vt = ParameterTerm("dt_v", ObjectKind)
    fa_stack_t = Tuple{FormalFormula, ParameterTerm}[]
    cur_t = tot_target
    for x in xs_t; push!(fa_stack_t, (cur_t, x)); cur_t = substitute_bound(cur_t.body, x); end
    ex_v_t = cur_t
    # prems: 1=op.totality, 2=bicond; hyps: 3..n+2 = xs_t; ExistsElim -> n+3=vt∈T, n+4=P(xs_t, vt)
    tot_inst = _hyp!(bt, 1)
    for x in xs_t; tot_inst = _forall_elim!(bt, tot_inst, x); end
    folded_v = _fold_definitional_node!(bt, _hyp!(bt, 2), FormalTerm[x for x in xs_t], vt, _hyp!(bt, n + 4))
    node_t = _ex_e!(bt, tot_inst, vt, _ex_i!(bt, ex_v_t, vt, folded_v))
    for i in length(fa_stack_t):-1:1
        node_t = _fa_i!(bt, fa_stack_t[i][1], fa_stack_t[i][2], node_t)
    end
    t, tot_thm = declare_theorem(t, "$(key).totality", "$(name) Totality", tot_target,
        checked_proof(t, tot_target, (_premise_for(op.totality), bicond_prem), _finish(bt, node_t)))

    # 2. Transfer Functionality: ∀x1..xn, ∀v1,v2∈T, (R_abbr(xs,v1) ∧ R_abbr(xs,v2)) ⇒ v1 =_T v2
    fn_target = relational_functionality_formula(sig, abbr_schema)
    bf = _CertBuilder()
    xs_f = ParameterTerm[ParameterTerm("df_x_$i", ObjectKind) for i in 1:n]
    v1f = ParameterTerm("df_v1", ObjectKind); v2f = ParameterTerm("df_v2", ObjectKind)
    fa_stack_f = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = fn_target
    for x in xs_f; push!(fa_stack_f, (cur_f, x)); cur_f = substitute_bound(cur_f.body, x); end
    push!(fa_stack_f, (cur_f, v1f)); cur_f = substitute_bound(cur_f.body, v1f)
    push!(fa_stack_f, (cur_f, v2f)); imp_f = substitute_bound(cur_f.body, v2f)::ImpliesFormula
    # prems: 1=op.functionality, 2=bicond; hyps: 3..n+2=xs_f, n+3=v1f, n+4=v2f, n+5=ant
    h_ant_f = _hyp!(bf, n + 5)
    u1 = _unfold_definitional_node!(bf, _hyp!(bf, 2), FormalTerm[x for x in xs_f], v1f, _and_l!(bf, h_ant_f))
    u2 = _unfold_definitional_node!(bf, _hyp!(bf, 2), FormalTerm[x for x in xs_f], v2f, _and_r!(bf, h_ant_f))
    fn_inst = _hyp!(bf, 1)
    for x in xs_f; fn_inst = _forall_elim!(bf, fn_inst, x); end
    fn_inst = _forall_elim!(bf, _forall_elim!(bf, fn_inst, v1f), v2f)
    node_f = _imp_i!(bf, imp_f.antecedent, _imp_e!(bf, fn_inst, _and_i!(bf, u1, u2)))
    for i in length(fa_stack_f):-1:1
        node_f = _fa_i!(bf, fa_stack_f[i][1], fa_stack_f[i][2], node_f)
    end
    t, fn_thm = declare_theorem(t, "$(key).functionality", "$(name) Functionality", fn_target,
        checked_proof(t, fn_target, (_premise_for(op.functionality), bicond_prem), _finish(bf, node_f)))

    # 3. Transfer Respectfulness: ∀xs1,xs2, ∀v1,v2, (xs1=xs2 ∧ (R_abbr(xs1,v1) ∧ R_abbr(xs2,v2))) ⇒ v1 =_T v2
    rsp_target = relational_respectfulness_formula(sig, abbr_schema)
    br = _CertBuilder()
    xs1 = ParameterTerm[ParameterTerm("dr_x1_$i", ObjectKind) for i in 1:n]
    xs2 = ParameterTerm[ParameterTerm("dr_x2_$i", ObjectKind) for i in 1:n]
    v1r = ParameterTerm("dr_v1", ObjectKind); v2r = ParameterTerm("dr_v2", ObjectKind)
    fa_stack_r = Tuple{FormalFormula, ParameterTerm}[]
    cur_r = rsp_target
    for x in xs1; push!(fa_stack_r, (cur_r, x)); cur_r = substitute_bound(cur_r.body, x); end
    for x in xs2; push!(fa_stack_r, (cur_r, x)); cur_r = substitute_bound(cur_r.body, x); end
    push!(fa_stack_r, (cur_r, v1r)); cur_r = substitute_bound(cur_r.body, v1r)
    push!(fa_stack_r, (cur_r, v2r)); imp_r = substitute_bound(cur_r.body, v2r)::ImpliesFormula
    # prems: 1=op.respectfulness, 2=bicond; hyps: 3..2n+4=vars, 2n+5=ant
    h_ant_r = _hyp!(br, 2n + 5)
    h_xeq = _and_l!(br, h_ant_r)
    h_r1 = _and_l!(br, _and_r!(br, h_ant_r))
    h_r2 = _and_r!(br, _and_r!(br, h_ant_r))
    ur1 = _unfold_definitional_node!(br, _hyp!(br, 2), FormalTerm[x for x in xs1], v1r, h_r1)
    ur2 = _unfold_definitional_node!(br, _hyp!(br, 2), FormalTerm[x for x in xs2], v2r, h_r2)
    rn_inst = _hyp!(br, 1)
    for x in xs1; rn_inst = _forall_elim!(br, rn_inst, x); end
    for x in xs2; rn_inst = _forall_elim!(br, rn_inst, x); end
    rn_inst = _forall_elim!(br, _forall_elim!(br, rn_inst, v1r), v2r)
    node_r = _imp_i!(br, imp_r.antecedent, _imp_e!(br, rn_inst, _and_i!(br, h_xeq, _and_i!(br, ur1, ur2))))
    for i in length(fa_stack_r):-1:1
        node_r = _fa_i!(br, fa_stack_r[i][1], fa_stack_r[i][2], node_r)
    end
    t, rsp_thm = declare_theorem(t, "$(key).respectfulness", "$(name) Respectfulness", rsp_target,
        checked_proof(t, rsp_target, (_premise_for(op.respectfulness), bicond_prem), _finish(br, node_r)))

    op_abbr = qualify_relational_operation(t, key, name, sig, abbr_schema, tot_thm, fn_thm, rsp_thm)
    return (t, op_abbr, def_rel)
end

"""
    definitional_authority_status(dr::DefinitionalRelation) -> Symbol

Explicitly reports the mathematical authority class of a `DefinitionalRelation`.
Because `SetSemantics.Definition` currently admits only `ObjectKind` terms,
parameterized relation abbreviations are represented via `RelationDeclaration`
(`AdmissionChecked`) plus an explicit biconditional `Axiom` (`Assumed`), validated
for freshness, closedness, and acyclicity against the pre-extension theory.
This returns `:definitional_axiom_candidate` (never falsely claiming `DefinitionChecked`).
"""
definitional_authority_status(::DefinitionalRelation) = :definitional_axiom_candidate

"""
    verify_definitional_relation_contract(theory::TheorySnapshot, dr::DefinitionalRelation) -> Bool

Re-verify the definitional relation contract against `theory` (including after
independent-process `TheoryBundle` replay):
1. `dr.relation_decl` is present in `theory`.
2. `dr.biconditional_axiom` is present in `theory` with exact formula
   `definitional_biconditional_formula(dr.signature, dr.abbreviated_schema, dr.original_schema)`.
3. Both `dr.original_schema` and `dr.abbreviated_schema` are closed and portable.
"""
function verify_definitional_relation_contract(theory::TheorySnapshot, dr::DefinitionalRelation)
    r_found = lookup(theory, declaration_ref(dr.relation_decl))
    r_found == dr.relation_decl || return false
    ax_found = lookup(theory, declaration_ref(dr.biconditional_axiom))
    ax_found == dr.biconditional_axiom || return false
    expected = definitional_biconditional_formula(dr.signature, dr.abbreviated_schema, dr.original_schema)
    ax_found.statement == expected || return false
    is_closed(dr.original_schema) && is_portable(dr.original_schema) || return false
    is_closed(dr.abbreviated_schema) && is_portable(dr.abbreviated_schema) || return false
    return true
end

"""
    transfer_relational_injectivity(theory::TheorySnapshot,
        orig_inj_ev::AlgebraicEvidence,
        D_abbr::RelationalOperation,
        defD::DefinitionalRelation;
        key, name) -> (TheorySnapshot, Theorem)

Transfer `relational_injective_formula` from `D` to its definitional abbreviation `D_abbr`
via pure natural-deduction unfold (`KernelChecked`).
"""
function transfer_relational_injectivity(
        theory::TheorySnapshot,
        orig_inj_ev::AlgebraicEvidence,
        D_abbr::RelationalOperation,
        defD::DefinitionalRelation;
        key::String = "$(defD.key).injective",
        name::String = "$(defD.name) Injective")
    target = relational_injective_formula(D_abbr)
    bicond_prem = TopLevelAxiomPremise(declaration_ref(defD.biconditional_axiom))
    b = _CertBuilder()
    b1 = ParameterTerm("ti_b1", ObjectKind); b2 = ParameterTerm("ti_b2", ObjectKind)
    c1 = ParameterTerm("ti_c1", ObjectKind); c2 = ParameterTerm("ti_c2", ObjectKind)
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur = target
    for p in (b1, b2, c1, c2)
        push!(fa_stack, (cur, p)); cur = substitute_bound(cur.body, p)
    end
    imp_f = cur::ImpliesFormula
    # prems: 1=orig_inj, 2=bicond; hyps: 3..6 = b1,b2,c1,c2; 7 = ant
    h_ant = _hyp!(b, 7)
    h_beq = _and_l!(b, h_ant)
    h_d1 = _and_l!(b, _and_r!(b, h_ant))
    h_d2 = _and_r!(b, _and_r!(b, h_ant))
    u1 = _unfold_definitional_node!(b, _hyp!(b, 2), FormalTerm[c1], b1, h_d1)
    u2 = _unfold_definitional_node!(b, _hyp!(b, 2), FormalTerm[c2], b2, h_d2)
    inj_n = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, 1), b1), b2), c1), c2)
    body = _imp_i!(b, imp_f.antecedent, _imp_e!(b, inj_n, _and_i!(b, h_beq, _and_i!(b, u1, u2))))
    for i in length(fa_stack):-1:1
        body = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], body)
    end
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, (_premise_for(orig_inj_ev), bicond_prem), _finish(b, body)))
end

"""
    transfer_relational_preservation(theory::TheorySnapshot,
        orig_pres_ev::AlgebraicEvidence,
        opA_abbr::RelationalOperation,
        defA::DefinitionalRelation,
        opB::RelationalOperation,
        sort_rels_abbr::AbstractDict{String, RelationalOperation},
        sort_defs::AbstractDict{String, DefinitionalRelation};
        key, name) -> (TheorySnapshot, Theorem)

Transfer `relational_embedding_preservation_formula` from `(opA, D)` to
`(opA_abbr, D_abbr)` via pure natural-deduction unfold (`KernelChecked`).
"""
function transfer_relational_preservation(
        theory::TheorySnapshot,
        orig_pres_ev::AlgebraicEvidence,
        opA_abbr::RelationalOperation,
        defA::DefinitionalRelation,
        opB::RelationalOperation,
        sort_rels_abbr::AbstractDict{String, RelationalOperation},
        sort_defs::AbstractDict{String, DefinitionalRelation};
        key::String = "$(defA.key).pres",
        name::String = "$(defA.name) Preservation")
    sigA = opA_abbr.signature; sigB = opB.signature
    n = arity(sigA)
    target = relational_embedding_preservation_formula(opA_abbr, opB, sort_rels_abbr)
    prems = Any[_premise_for(orig_pres_ev), TopLevelAxiomPremise(declaration_ref(defA.biconditional_axiom))]
    def_idx = Dict{String, Int}()
    for i in 1:n
        bk = sigB.input_sorts[i].decl.semantic_key
        if !haskey(def_idx, bk)
            push!(prems, TopLevelAxiomPremise(declaration_ref(sort_defs[bk].biconditional_axiom)))
            def_idx[bk] = length(prems)
        end
    end
    tbk = output_sort(sigB).decl.semantic_key
    if !haskey(def_idx, tbk)
        push!(prems, TopLevelAxiomPremise(declaration_ref(sort_defs[tbk].biconditional_axiom)))
        def_idx[tbk] = length(prems)
    end

    b = _CertBuilder()
    cs = ParameterTerm[ParameterTerm("tp_c_$i", ObjectKind) for i in 1:n]
    v = ParameterTerm("tp_v", ObjectKind)
    bs = ParameterTerm[ParameterTerm("tp_b_$i", ObjectKind) for i in 1:n]
    w = ParameterTerm("tp_w", ObjectKind); wp = ParameterTerm("tp_wp", ObjectKind)
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur = target
    for p in vcat(cs, ParameterTerm[v], bs, ParameterTerm[w, wp])
        push!(fa_stack, (cur, p)); cur = substitute_bound(cur.body, p)
    end
    imp_f = cur::ImpliesFormula
    ant_h = length(prems) + 2n + 3 + 1
    parts = _unpack_left_and!(b, _hyp!(b, ant_h), n + 3)
    # parts: [M_A_abbr(cs,v), D_1_abbr(c1,b1), ..., D_n_abbr(cn,bn), D_T_abbr(v,w), M_B(bs,wp)]
    unfolded = Int[_unfold_definitional_node!(b, _hyp!(b, 2), FormalTerm[c for c in cs], v, parts[1])]
    for i in 1:n
        bk = sigB.input_sorts[i].decl.semantic_key
        push!(unfolded, _unfold_definitional_node!(b, _hyp!(b, def_idx[bk]), FormalTerm[cs[i]], bs[i], parts[1 + i]))
    end
    push!(unfolded, _unfold_definitional_node!(b, _hyp!(b, def_idx[tbk]), FormalTerm[v], w, parts[n + 2]))
    push!(unfolded, parts[n + 3])

    pn = _hyp!(b, 1)
    for p in vcat(cs, ParameterTerm[v], bs, ParameterTerm[w, wp])
        pn = _forall_elim!(b, pn, p)
    end
    body = _imp_i!(b, imp_f.antecedent, _imp_e!(b, pn, _pack_left_and!(b, unfolded)))
    for i in length(fa_stack):-1:1
        body = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], body)
    end
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, Tuple(prems), _finish(b, body)))
end

"""
    transport_equational_law_along_definitions(
        theory::TheorySnapshot,
        law::EquationalLaw,
        op_replacements::AbstractDict{String, RelationalOperation},
        op_defs::AbstractDict{String, DefinitionalRelation};
        direction::Symbol = :to_abbr,
        key::String = "gen3a.transport.\$(law.name)",
        name::String = "Transported \$(law.name)") -> (TheorySnapshot, EquationalLaw)

Transport an unconditional `EquationalLaw` between original relational operations
and their definitional abbreviations (`direction = :to_abbr` unfolds each abbreviated
guard to the original relation; `direction = :to_orig` folds each original guard to
the abbreviated relation). Produces a `KernelChecked` `Theorem` whose dependencies
explicitly include the original law and the used definitional biconditional axioms.
"""
function transport_equational_law_along_definitions(
        theory::TheorySnapshot,
        law::EquationalLaw,
        op_replacements::AbstractDict{String, RelationalOperation},
        op_defs::AbstractDict{String, DefinitionalRelation};
        direction::Symbol = :to_abbr,
        key::String = "gen3a.transport.$(law.name)",
        name::String = "Transported $(law.name)")
    isempty(law.conditions) || throw(ArgumentError(
        "transport_equational_law_along_definitions currently supports unconditional laws"))
    direction === :to_abbr || direction === :to_orig || throw(ArgumentError(
        "direction must be :to_abbr or :to_orig, got :$direction"))

    function replace_ops(t::AlgTerm)
        t isa AlgVar && return t
        op = t.op::RelationalOperation
        ok = operation_key(op)
        new_op = get(op_replacements, ok, op)
        return AlgApp(new_op, Tuple(replace_ops(a) for a in t.args))
    end

    new_lhs = replace_ops(law.lhs)
    new_rhs = replace_ops(law.rhs)

    # If no operation in the law was replaced, return the law unchanged
    if new_lhs == law.lhs && new_rhs == law.rhs
        return (theory, law)
    end

    target = elaborate_conditional_term_equation(Pair{AlgTerm, AlgTerm}[], new_lhs, new_rhs)

    # Collect which definitional biconditionals are actually needed
    prems = Any[_premise_for(law.evidence)]
    def_prem_idx = Dict{String, Int}()
    function collect_defs!(t_orig::AlgTerm)
        t_orig isa AlgVar && return
        for a in t_orig.args; collect_defs!(a); end
        ok = operation_key(t_orig.op::RelationalOperation)
        if haskey(op_replacements, ok) && !haskey(def_prem_idx, ok)
            def = op_defs[ok]
            push!(prems, TopLevelAxiomPremise(declaration_ref(def.biconditional_axiom)))
            def_prem_idx[ok] = length(prems)
        end
    end
    collect_defs!(law.lhs); collect_defs!(law.rhs)

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur = target

    vars = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars, seen_v, new_lhs); _collect_vars!(vars, seen_v, new_rhs)
    env = Dict{String, FormalTerm}()
    for v in vars
        p = fresh_p("tr_$(v.name)")
        push!(fa_stack, (cur, p)); env[v.name] = p
        next_h += 1; cur = substitute_bound(cur.body, p)
    end

    # Post-order witness introduction, recording (orig_op_key, arg_terms, out_term)
    guard_info = Tuple{String, Vector{FormalTerm}, FormalTerm}[]
    function intro_ys!(t_orig::AlgTerm, t_new::AlgTerm)
        if t_orig isa AlgVar
            return env[t_orig.name]
        else
            arg_terms = FormalTerm[intro_ys!(ao, an) for (ao, an) in zip(t_orig.args, t_new.args)]
            yw = fresh_p("tr_y")
            push!(fa_stack, (cur, yw))
            next_h += 1; cur = substitute_bound(cur.body, yw)
            push!(guard_info, (operation_key(t_orig.op::RelationalOperation), arg_terms, yw))
            return yw
        end
    end
    intro_ys!(law.lhs, new_lhs)
    intro_ys!(law.rhs, new_rhs)

    n_g = length(guard_info)
    imp_ant = n_g > 0 ? (cur::ImpliesFormula).antecedent : nothing
    g_nodes = Int[]
    if n_g > 0
        ant_h = next_h; next_h += 1
        append!(g_nodes, _unpack_left_and!(b, _hyp!(b, ant_h), n_g))
    end

    translated_guards = Int[]
    for (i, (ok, arg_terms, yw)) in enumerate(guard_info)
        if haskey(def_prem_idx, ok)
            bic = _hyp!(b, def_prem_idx[ok])
            if direction === :to_abbr
                push!(translated_guards, _unfold_definitional_node!(b, bic, arg_terms, yw, g_nodes[i]))
            else
                push!(translated_guards, _fold_definitional_node!(b, bic, arg_terms, yw, g_nodes[i]))
            end
        else
            push!(translated_guards, g_nodes[i])
        end
    end

    ln = _hyp!(b, 1)
    for (_, p) in fa_stack
        ln = _forall_elim!(b, ln, p)
    end
    body = n_g > 0 ? _imp_e!(b, ln, _pack_left_and!(b, translated_guards)) : ln
    if n_g > 0
        body = _imp_i!(b, imp_ant, body)
    end
    for i in length(fa_stack):-1:1
        body = _fa_i!(b, fa_stack[i][1], fa_stack[i][2], body)
    end

    t_out, thm = declare_theorem(theory, key, name, target,
        checked_proof(theory, target, Tuple(prems), _finish(b, body)))
    new_law = register_equational_law(t_out, law.name, thm, new_lhs, new_rhs)
    return (t_out, new_law)
end
