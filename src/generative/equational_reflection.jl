# JMC-GEN3A: Generic Multi-Sorted Equational Reflection
#
# Given two multi-sorted algebraic operation systems A = (S, Σ_A) and B = (T, Σ_B)
# (where A need NOT satisfy all target axioms yet — only its operations need
# relational qualification), and for each sort s an injective operation-preserving
# morphism f_s : A_s → B_s (either a `UnaryOperation` or a `RelationalOperation`
# such as the descent relation D : Q ↝ B from the First Isomorphism Theorem):
#
#   Any pure equational identity (or conditional/quasi-identity) verified in B
#   is automatically reflected to a `KernelChecked` `Theorem` in A!
#
# Key structural property:
#   `reflect_equational_identity` treats M_A, M_B, and D as OPAQUE premises
#   (never unfolding nested ExistsIn definitions of quotient operations or descent
#   relations), keeping proof size linear in the AST size of the law!

"""
    relational_injective_formula(D::RelationalOperation) -> FormalFormula

Formula asserting that a unary relational operation `D : A ↝ B` is setoid-injective:
    `∀b1,b2∈B, ∀c1,c2∈A, (b1 =_B b2 ∧ (D(c1, b1) ∧ D(c2, b2))) ⇒ c1 =_A c2`.

Note: This is identical to `relational_respectfulness_formula` for the converse
relation `D⁻¹ : B ↝ A` (e.g., `iso.inverse_rel.respectfulness`).
"""
function relational_injective_formula(D::RelationalOperation)
    arity(D) == 1 || throw(ArgumentError("relational_injective_formula requires unary RelationalOperation"))
    A = D.signature.input_sorts[1]
    B = output_sort(D.signature)
    return forall_in(B.symbol; name=:b1, kind=ObjectKind) do b1, ctx1
        forall_in(B.symbol; name=:b2, kind=ObjectKind, context=ctx1) do b2, ctx2
            forall_in(A.symbol; name=:c1, kind=ObjectKind, context=ctx2) do c1, ctx3
                forall_in(A.symbol; name=:c2, kind=ObjectKind, context=ctx3) do c2, ctx4
                    implies_formula(
                        and_formula(
                            element_equality_formula(B.symbol, b1, b2; formation_context=ctx4),
                            and_formula(
                                instantiate_relation_schema(D.rel_schema, FormalTerm[c1], b1; context=ctx4),
                                instantiate_relation_schema(D.rel_schema, FormalTerm[c2], b2; context=ctx4))),
                        element_equality_formula(A.symbol, c1, c2; formation_context=ctx4))
                end
            end
        end
    end
end

"""
    relational_embedding_preservation_formula(opA::RelationalOperation,
        opB::RelationalOperation,
        sort_rels::AbstractDict{String, RelationalOperation}) -> FormalFormula

Formula asserting that a family of unary relational embeddings `D_s : A_s ↝ B_s`
(keyed by `B_s.decl.semantic_key`) preserves `opA` into `opB`:
    `∀c1..cn, ∀v, ∀b1..bn, ∀w, w', (M_A(cs, v) ∧ D_1(c1,b1) ∧ ... ∧ D_n(cn,bn) ∧ D_T(v,w) ∧ M_B(bs, w')) ⇒ w =_{B_T} w'`.
"""
function relational_embedding_preservation_formula(
        opA::RelationalOperation,
        opB::RelationalOperation,
        sort_rels::AbstractDict{String, RelationalOperation})
    sigA = opA.signature
    sigB = opB.signature
    n = arity(sigA)
    n == arity(sigB) || throw(ArgumentError("relational_embedding_preservation_formula: arity mismatch"))
    TA = output_sort(sigA)
    TB = output_sort(sigB)
    DT = sort_rels[TB.decl.semantic_key]

    function _build_cs(idx::Int, cs::Vector{FormalTerm}, ctx::Union{Nothing, FormationContext})
        if idx > n
            return forall_in(TA.symbol; name=:v, kind=ObjectKind, context=ctx) do v, ctx_v
                _build_bs(1, cs, v, FormalTerm[], ctx_v)
            end
        end
        return forall_in(sigA.input_sorts[idx].symbol; name=Symbol("c", idx), kind=ObjectKind, context=ctx) do ci, ctx_i
            _build_cs(idx + 1, vcat(cs, FormalTerm[ci]), ctx_i)
        end
    end
    function _build_bs(idx::Int, cs::Vector{FormalTerm}, v::FormalTerm,
            bs::Vector{FormalTerm}, ctx::Union{Nothing, FormationContext})
        if idx > n
            return forall_in(TB.symbol; name=:w, kind=ObjectKind, context=ctx) do w, ctx_w
                forall_in(TB.symbol; name=:wp, kind=ObjectKind, context=ctx_w) do wp, ctx_wp
                    parts = FormalFormula[instantiate_relation_schema(opA.rel_schema, cs, v; context=ctx_wp)]
                    for i in 1:n
                        Di = sort_rels[sigB.input_sorts[i].decl.semantic_key]
                        push!(parts, instantiate_relation_schema(Di.rel_schema, FormalTerm[cs[i]], bs[i]; context=ctx_wp))
                    end
                    push!(parts, instantiate_relation_schema(DT.rel_schema, FormalTerm[v], w; context=ctx_wp))
                    push!(parts, instantiate_relation_schema(opB.rel_schema, bs, wp; context=ctx_wp))
                    ant = parts[1]
                    for i in 2:length(parts); ant = and_formula(ant, parts[i]); end
                    implies_formula(ant, element_equality_formula(TB.symbol, w, wp; formation_context=ctx_wp))
                end
            end
        end
        return forall_in(sigB.input_sorts[idx].symbol; name=Symbol("b", idx), kind=ObjectKind, context=ctx) do bi, ctx_i
            _build_bs(idx + 1, cs, v, vcat(bs, FormalTerm[bi]), ctx_i)
        end
    end
    return _build_cs(1, FormalTerm[], nothing)
end

"""
    SortEmbedding

Qualified injective morphism `f_s : A_s ↝ B_s` on a single sort, supporting both
`UnaryOperation` (`:unary`) and `RelationalOperation` (`:relational`).
"""
struct SortEmbedding
    source_carrier::AlgebraicCarrier
    target_carrier::AlgebraicCarrier
    kind::Symbol
    unary_op::Union{Nothing, UnaryOperation}
    rel_op::Union{Nothing, RelationalOperation}
    injective_ev::AlgebraicEvidence
end

function sort_embedding(theory::TheorySnapshot, f_op::UnaryOperation, injective_ev::AlgebraicEvidence)
    A = f_op.source_carrier
    B = f_op.target_carrier
    expected = injective_map_formula(A.symbol, B.symbol, f_op.op_sym)
    _verify_evidence(theory, injective_ev, expected, "sort_embedding(UnaryOperation) injectivity")
    return SortEmbedding(A, B, :unary, f_op, nothing, injective_ev)
end

function sort_embedding(theory::TheorySnapshot, D::RelationalOperation, injective_ev::AlgebraicEvidence)
    arity(D) == 1 || throw(ArgumentError("sort_embedding(RelationalOperation): must be unary"))
    A = D.signature.input_sorts[1]
    B = output_sort(D.signature)
    expected = relational_injective_formula(D)
    _verify_evidence(theory, injective_ev, expected, "sort_embedding(RelationalOperation) injectivity")
    return SortEmbedding(A, B, :relational, nothing, D, injective_ev)
end

"""
    AlgebraicEmbedding

Qualified multi-sorted injective operation-preserving embedding `f : A ↪ B`
between two relational operation systems.
"""
struct AlgebraicEmbedding
    sort_embeddings::Dict{String, SortEmbedding}         # B_sort_key => SortEmbedding(A_s -> B_s)
    op_map::Dict{String, RelationalOperation}            # opB_key => opA
    target_ops::Dict{String, RelationalOperation}        # opB_key => opB
    preservation_evs::Dict{String, AlgebraicEvidence}    # opB_key => preservation theorem/axiom
end

function algebraic_embedding(
        theory::TheorySnapshot,
        sort_embs::Vector{SortEmbedding},
        op_pairs::Vector{Tuple{RelationalOperation, RelationalOperation}},
        preservation_evs::AbstractDict{String, <:AlgebraicEvidence})
    se_dict = Dict{String, SortEmbedding}()
    for se in sort_embs
        bk = se.target_carrier.decl.semantic_key
        haskey(se_dict, bk) && throw(ArgumentError("Duplicate target sort in algebraic_embedding: $bk"))
        se_dict[bk] = se
    end

    # All sort embeddings must share the same kind (:unary or :relational) for now
    kinds = unique(se.kind for se in sort_embs)
    length(kinds) == 1 || throw(ArgumentError("algebraic_embedding: mixed :unary and :relational sort embeddings not yet supported"))
    emb_kind = kinds[1]

    op_map = Dict{String, RelationalOperation}()
    target_ops = Dict{String, RelationalOperation}()
    pres_dict = Dict{String, AlgebraicEvidence}()

    for (opA, opB) in op_pairs
        okB = operation_key(opB)
        sigA = opA.signature; sigB = opB.signature
        arity(sigA) == arity(sigB) || throw(ArgumentError("algebraic_embedding: arity mismatch for $okB"))
        for i in 1:arity(sigB)
            bk = sigB.input_sorts[i].decl.semantic_key
            haskey(se_dict, bk) || throw(ArgumentError("algebraic_embedding: missing sort embedding for $bk"))
            se_dict[bk].source_carrier.decl == sigA.input_sorts[i].decl ||
                throw(ArgumentError("algebraic_embedding: input sort $i mismatch for $okB"))
        end
        tbk = output_sort(sigB).decl.semantic_key
        haskey(se_dict, tbk) || throw(ArgumentError("algebraic_embedding: missing sort embedding for output $tbk"))
        se_dict[tbk].source_carrier.decl == output_sort(sigA).decl ||
            throw(ArgumentError("algebraic_embedding: output sort mismatch for $okB"))

        haskey(preservation_evs, okB) || throw(ArgumentError("algebraic_embedding: missing preservation evidence for $okB"))
        pev = preservation_evs[okB]
        if emb_kind === :unary
            f_maps = Dict{String, UnaryOperation}(
                se.source_carrier.decl.semantic_key => se.unary_op for se in sort_embs)
            expected = relational_homomorphism_preservation_formula(opA, opB, f_maps)
            _verify_evidence(theory, pev, expected, "algebraic_embedding preservation($okB)")
        else
            sort_rels = Dict{String, RelationalOperation}(
                se.target_carrier.decl.semantic_key => se.rel_op for se in sort_embs)
            expected = relational_embedding_preservation_formula(opA, opB, sort_rels)
            _verify_evidence(theory, pev, expected, "algebraic_embedding preservation($okB)")
        end

        op_map[okB] = opA
        target_ops[okB] = opB
        pres_dict[okB] = pev
    end

    return AlgebraicEmbedding(se_dict, op_map, target_ops, pres_dict)
end

"""
    algebraic_embedding_from_isomorphism(theory::TheorySnapshot,
        iso::AlgebraicIsomorphism,
        target_ops::AbstractDict{String, RelationalOperation},
        pres_evs::AbstractDict{String, <:AlgebraicEvidence};
        key_prefix) -> (TheorySnapshot, AlgebraicEmbedding)

Build a qualified `AlgebraicEmbedding` `D : Q ↪ B` directly from an `AlgebraicIsomorphism`
produced by `prove_first_isomorphism_theorem`, reusing `iso.descent_rel`,
`iso.inverse_rel.respectfulness` (injectivity), and proving relational preservation
for each operation via `_prove_descent_preserves_op`.
Zero structure-specific code; does not depend on unproved axioms of Q.
"""
function algebraic_embedding_from_isomorphism(
        theory::TheorySnapshot,
        iso::AlgebraicIsomorphism,
        target_ops::AbstractDict{String, RelationalOperation},
        pres_evs::AbstractDict{String, <:AlgebraicEvidence};
        key_prefix::String = "gen3a.iso_emb")
    A = iso.source_hom.source_carrier
    q_proj = iso.quotient_algebra.projections[A.decl.semantic_key]
    se = sort_embedding(theory, iso.descent_rel, iso.inverse_rel.respectfulness)
    op_pairs = Tuple{RelationalOperation, RelationalOperation}[]
    rel_pres_evs = Dict{String, AlgebraicEvidence}()
    t = theory
    for opA in iso.quotient_algebra.parent_spec.operations
        ok_parent = operation_key(opA)
        haskey(target_ops, ok_parent) || continue
        opB = target_ops[ok_parent]
        opQ = iso.quotient_algebra.op_map[ok_parent]
        okB = operation_key(opB)
        t, pthm = _prove_descent_preserves_op(t, q_proj, iso.source_hom, iso.descent_rel,
            opQ, opA, opB, pres_evs[ok_parent];
            key="$(key_prefix).pres.$(ok_parent)", name="Descent preserves $(ok_parent)")
        push!(op_pairs, (opQ, opB))
        rel_pres_evs[okB] = pthm
    end
    emb = algebraic_embedding(t, [se], op_pairs, rel_pres_evs)
    return (t, emb)
end

"""
    translate_term_along_embedding(emb::AlgebraicEmbedding, t_B::AlgTerm) -> AlgTerm

Translate a target-algebra `AlgTerm` `t_B` backward along `emb` into the
corresponding source-algebra `AlgTerm` `t_A`.
"""
function translate_term_along_embedding(emb::AlgebraicEmbedding, t_B::AlgTerm)
    if t_B isa AlgVar
        se = emb.sort_embeddings[t_B.carrier.decl.semantic_key]
        return AlgVar(t_B.name, se.source_carrier)
    elseif t_B isa AlgApp
        opA = emb.op_map[operation_key(t_B.op)]
        args_A = Tuple(translate_term_along_embedding(emb, a) for a in t_B.args)
        return AlgApp(opA, args_A)
    end
    error("Unsupported AlgTerm in translate_term_along_embedding: $(typeof(t_B))")
end

struct _ReflNode
    b_term::AlgTerm
    y_term::FormalTerm
    g_slot::Int
    children::Vector{_ReflNode}
end

"""
    reflect_equational_identity(theory::TheorySnapshot,
        emb::AlgebraicEmbedding,
        target_law::EquationalLaw;
        key, name) -> (TheorySnapshot, Theorem)

Reflect any pure equational identity (or conditional/quasi-identity) `target_law`
from B to A along a qualified `AlgebraicEmbedding` `f : A ↪ B`, producing a
`KernelChecked` `Theorem` in `theory`.

Works for multi-sorted algebras and both `:unary` and `:relational` embeddings.
Never unfolds M_A, M_B, or D, so proof size is linear in the AST size of `target_law`.
"""
function reflect_equational_identity(
        theory::TheorySnapshot,
        emb::AlgebraicEmbedding,
        target_law::EquationalLaw;
        key::String = "gen3a.reflect.$(target_law.name)",
        name::String = "Reflected identity $(target_law.name)")
    _verify_evidence(theory, target_law.evidence, target_law.formula, "reflect_equational_identity target_law")

    t_B = target_law.lhs
    u_B = target_law.rhs
    conds_B = target_law.conditions

    if isempty(conds_B) && (_count_alg_apps(t_B) + _count_alg_apps(u_B) > 2)
        return _reflect_equational_identity_compositional(theory, emb, target_law; key=key, name=name)
    end

    t_A = translate_term_along_embedding(emb, t_B)
    u_A = translate_term_along_embedding(emb, u_B)
    conds_A = Pair{AlgTerm, AlgTerm}[
        translate_term_along_embedding(emb, cl) => translate_term_along_embedding(emb, cr)
        for (cl, cr) in conds_B
    ]
    target = elaborate_conditional_term_equation(conds_A, t_A, u_A)

    out_B_car = term_carrier(t_B)
    se_out = emb.sort_embeddings[out_B_car.decl.semantic_key]
    emb_kind = se_out.kind

    # Collect target carriers and target operations appearing in target_law
    b_cars = AlgebraicCarrier[]; seen_c = Set{String}()
    b_ops = UniversalOperation[]; seen_o = Set{String}()
    for (cl, cr) in conds_B
        _collect_term_carriers!(b_cars, seen_c, cl)
        _collect_term_carriers!(b_cars, seen_c, cr)
        _collect_term_ops!(b_ops, seen_o, cl)
        _collect_term_ops!(b_ops, seen_o, cr)
    end
    _collect_term_carriers!(b_cars, seen_c, t_B)
    _collect_term_carriers!(b_cars, seen_c, u_B)
    _collect_term_ops!(b_ops, seen_o, t_B)
    _collect_term_ops!(b_ops, seen_o, u_B)

    prems = Any[_premise_for(target_law.evidence), _premise_for(se_out.injective_ev)]
    law_idx = 1; inj_idx = 2

    refl_idx = Dict{String, Int}(); sym_idx = Dict{String, Int}(); trans_idx = Dict{String, Int}()
    emb_tot_idx = Dict{String, Int}()
    emb_resp_idx = Dict{String, Int}()
    for c in b_cars
        ck = c.decl.semantic_key
        push!(prems, AdmissionAssumptionPremise(c.refl_ref)); refl_idx[ck] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.sym_ref)); sym_idx[ck] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.trans_ref)); trans_idx[ck] = length(prems)
        se = emb.sort_embeddings[ck]
        if emb_kind === :unary
            push!(prems, AdmissionAssumptionPremise(se.unary_op.op_resp_ref))
            emb_resp_idx[ck] = length(prems)
        else
            push!(prems, _premise_for(se.rel_op.totality))
            emb_tot_idx[ck] = length(prems)
            push!(prems, _premise_for(se.rel_op.respectfulness))
            emb_resp_idx[ck] = length(prems)
        end
    end

    op_tot_idx = Dict{String, Int}()
    op_resp_idx = Dict{String, Int}()
    op_pres_idx = Dict{String, Int}()
    for op in b_ops
        op isa RelationalOperation || throw(ArgumentError("reflect_equational_identity: target op must be RelationalOperation"))
        ok = operation_key(op)
        push!(prems, _premise_for(op.totality)); op_tot_idx[ok] = length(prems)
        push!(prems, _premise_for(arity(op) == 0 ? op.functionality : op.respectfulness))
        op_resp_idx[ok] = length(prems)
        push!(prems, _premise_for(emb.preservation_evs[ok]))
        op_pres_idx[ok] = length(prems)
    end

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    ctx_mems = FormalFormula[]

    # 1. Introduce all source-algebra free variables x_i ∈ A_{s_i}
    vars_A = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    for (cl, cr) in conds_A
        _collect_vars!(vars_A, seen_v, cl)
        _collect_vars!(vars_A, seen_v, cr)
    end
    _collect_vars!(vars_A, seen_v, t_A)
    _collect_vars!(vars_A, seen_v, u_A)

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    env_A = Dict{String, FormalTerm}()
    cur_f = target
    for v in vars_A
        p = fresh_p("rf_$(v.name)")
        push!(fa_stack, (cur_f, p))
        push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env_A[v.name] = p
        next_h += 1
        cur_f = substitute_bound(cur_f.body, p)
    end

    # 2. Introduce all relational output witnesses y_w ∈ A_{T_w}
    guard_count = Ref(0)
    function intro_A!(b_t::AlgTerm)
        if b_t isa AlgVar
            return _ReflNode(b_t, env_A[b_t.name], 0, _ReflNode[])
        elseif b_t isa AlgApp
            ch = _ReflNode[intro_A!(a) for a in b_t.args]
            T_A = emb.sort_embeddings[term_carrier(b_t).decl.semantic_key].source_carrier
            yw = fresh_p("ry")
            push!(fa_stack, (cur_f, yw))
            push!(ctx_mems, membership_formula(yw, T_A.symbol))
            next_h += 1
            cur_f = substitute_bound(cur_f.body, yw)
            guard_count[] += 1
            return _ReflNode(b_t, yw, guard_count[], ch)
        end
        error("Unsupported AlgTerm in intro_A!")
    end

    rn_conds = Tuple{_ReflNode, _ReflNode}[]
    for (cl, cr) in conds_B
        push!(rn_conds, (intro_A!(cl), intro_A!(cr)))
    end
    n_cond_guards = guard_count[]
    rn_lhs = intro_A!(t_B)
    rn_rhs = intro_A!(u_B)
    n_guards = guard_count[]
    n_ceqs = length(conds_B)
    n_total_ants = n_guards + n_ceqs
    has_imp = n_total_ants > 0
    imp_ant = has_imp ? cur_f.antecedent : nothing
    g_nodes = Int[]
    ceq_nodes = Int[]
    if has_imp
        ant_h = next_h; next_h += 1
        all_ant_nodes = _unpack_left_and!(b, _hyp!(b, ant_h), n_total_ants)
        for i in 1:n_cond_guards; push!(g_nodes, all_ant_nodes[i]); end
        for i in 1:n_ceqs; push!(ceq_nodes, all_ant_nodes[n_cond_guards + i]); end
        for i in (n_cond_guards + n_ceqs + 1):n_total_ants; push!(g_nodes, all_ant_nodes[i]); end
    end

    # 3. For :relational embeddings, obtain one D_s(x_i, b_i) witness per free variable x_i
    ex_closes = Function[]
    var_b_term = Dict{String, FormalTerm}()
    var_d_node = Dict{String, Int}()
    if emb_kind === :relational
        for vB in target_law.variables
            bk = vB.carrier.decl.semantic_key
            x_term = env_A[vB.name]
            tot_n = _forall_elim!(b, _hyp!(b, emb_tot_idx[bk]), x_term)
            bv = fresh_p("rb_$(vB.name)")
            push!(ctx_mems, membership_formula(bv, vB.carrier.symbol))
            d_h = next_h + 1; next_h += 2
            push!(ex_closes, body -> _exists_elim!(b, tot_n, bv, body))
            var_b_term[vB.name] = bv
            var_d_node[vB.name] = _hyp!(b, d_h)
        end
    end

    # 4. Term Semantics Reflection: recursively map each _ReflNode to B-evaluation
    b_witnesses = FormalTerm[]
    b_cond_guards = Int[]
    b_body_guards = Int[]

    # Returns:
    #   For :unary:      (b_val::FormalTerm, eq_f_y_bval::Int)  proving f_T(y) =_B b_val
    #   For :relational: (b_val::FormalTerm, d_val::FormalTerm, d_node::Int, eq_d_bval::Int)
    #                    where d_node proves D_T(y, d_val) and eq_d_bval proves d_val =_B b_val
    function reflect_node!(rn::_ReflNode, target_guards::Vector{Int})
        b_t = rn.b_term
        TB = term_carrier(b_t)
        bk = TB.decl.semantic_key
        if emb_kind === :unary
            fT = emb.sort_embeddings[bk].unary_op.op_sym
            if b_t isa AlgVar
                ctx = FormationContext(ctx_mems...)
                val = apply_term(fT, rn.y_term; context=ctx)
                return val, _eq_refl!(b, _hyp!(b, refl_idx[bk]), val)
            else
                opB = b_t.op::RelationalOperation
                n_op = arity(opB)
                ok = operation_key(opB)
                c_vals = FormalTerm[]; c_eqs = Int[]
                for ch in rn.children
                    cv, ce = reflect_node!(ch, target_guards)
                    push!(c_vals, cv); push!(c_eqs, ce)
                end
                # Instantiate preservation: M_A(ys, y) => M_B(f(ys), f(y))
                pn = _hyp!(b, op_pres_idx[ok])
                for ch in rn.children; pn = _forall_elim!(b, pn, ch.y_term); end
                pn = _forall_elim!(b, pn, rn.y_term)
                mb_fy = _imp_elim!(b, pn, g_nodes[rn.g_slot])

                # Instantiate opB.totality at c_vals to get w ∈ TB with M_B(c_vals, w)
                tot_n = _hyp!(b, op_tot_idx[ok])
                for cv in c_vals; tot_n = _forall_elim!(b, tot_n, cv); end
                ww = fresh_p("rw")
                push!(ctx_mems, membership_formula(ww, TB.symbol))
                mw_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, tot_n, ww, body))
                push!(b_witnesses, ww)
                push!(target_guards, _hyp!(b, mw_h))

                ctx = FormationContext(ctx_mems...)
                fy = apply_term(fT, rn.y_term; context=ctx)
                fy_eq_w = if n_op == 0
                    fn = _forall_elim!(b, _forall_elim!(b, _hyp!(b, op_resp_idx[ok]), fy), ww)
                    _imp_elim!(b, fn, _and_intro!(b, mb_fy, _hyp!(b, mw_h)))
                else
                    rn_n = _hyp!(b, op_resp_idx[ok])
                    for i in 1:n_op
                        fi = emb.sort_embeddings[opB.signature.input_sorts[i].decl.semantic_key].unary_op.op_sym
                        rn_n = _forall_elim!(b, rn_n, apply_term(fi, rn.children[i].y_term; context=ctx))
                    end
                    for cv in c_vals; rn_n = _forall_elim!(b, rn_n, cv); end
                    rn_n = _forall_elim!(b, _forall_elim!(b, rn_n, fy), ww)
                    _imp_elim!(b, rn_n, _and_intro!(b, _pack_left_and!(b, c_eqs), _and_intro!(b, mb_fy, _hyp!(b, mw_h))))
                end
                return ww, fy_eq_w
            end
        else
            # :relational embedding
            if b_t isa AlgVar
                bv = var_b_term[b_t.name]
                return bv, bv, var_d_node[b_t.name], _eq_refl!(b, _hyp!(b, refl_idx[bk]), bv)
            else
                opB = b_t.op::RelationalOperation
                n_op = arity(opB)
                ok = operation_key(opB)
                c_bvals = FormalTerm[]; c_dvals = FormalTerm[]; c_dnodes = Int[]; c_eqs = Int[]
                for ch in rn.children
                    bv, dv, dn, eq = reflect_node!(ch, target_guards)
                    push!(c_bvals, bv); push!(c_dvals, dv); push!(c_dnodes, dn); push!(c_eqs, eq)
                end

                # 1. Obtain D_T(y, d_y) via D_T.totality
                dtot = _forall_elim!(b, _hyp!(b, emb_tot_idx[bk]), rn.y_term)
                d_y = fresh_p("rdy")
                push!(ctx_mems, membership_formula(d_y, TB.symbol))
                dy_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, dtot, d_y, body))
                dy_node = _hyp!(b, dy_h)

                # 2. Obtain M_B(c_bvals, w_val) via opB.totality (this feeds target_law!)
                tot_v = _hyp!(b, op_tot_idx[ok])
                for bv in c_bvals; tot_v = _forall_elim!(b, tot_v, bv); end
                w_val = fresh_p("rw")
                push!(ctx_mems, membership_formula(w_val, TB.symbol))
                mw_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, tot_v, w_val, body))
                push!(b_witnesses, w_val)
                push!(target_guards, _hyp!(b, mw_h))

                # 3. Check if all children have c_dvals[i] === c_bvals[i] (e.g. leaf AlgApp!)
                all_direct = all(i -> c_dvals[i] === c_bvals[i], 1:n_op)
                if all_direct
                    # Apply preservation directly with w_val!
                    pn = _hyp!(b, op_pres_idx[ok])
                    for ch in rn.children; pn = _forall_elim!(b, pn, ch.y_term); end
                    pn = _forall_elim!(b, pn, rn.y_term)
                    for dv in c_dvals; pn = _forall_elim!(b, pn, dv); end
                    pn = _forall_elim!(b, _forall_elim!(b, pn, d_y), w_val)
                    parts = Int[g_nodes[rn.g_slot]]
                    for dn in c_dnodes; push!(parts, dn); end
                    push!(parts, dy_node, _hyp!(b, mw_h))
                    dy_eq_w = _imp_elim!(b, pn, _pack_left_and!(b, parts))
                    return w_val, d_y, dy_node, dy_eq_w
                else
                    # Obtain M_B(c_dvals, w_d) via opB.totality
                    tot_d = _hyp!(b, op_tot_idx[ok])
                    for dv in c_dvals; tot_d = _forall_elim!(b, tot_d, dv); end
                    w_d = fresh_p("rwd")
                    push!(ctx_mems, membership_formula(w_d, TB.symbol))
                    mwd_h = next_h + 1; next_h += 2
                    push!(ex_closes, body -> _exists_elim!(b, tot_d, w_d, body))

                    # Apply preservation to get d_y =_B w_d
                    pn = _hyp!(b, op_pres_idx[ok])
                    for ch in rn.children; pn = _forall_elim!(b, pn, ch.y_term); end
                    pn = _forall_elim!(b, pn, rn.y_term)
                    for dv in c_dvals; pn = _forall_elim!(b, pn, dv); end
                    pn = _forall_elim!(b, _forall_elim!(b, pn, d_y), w_d)
                    parts = Int[g_nodes[rn.g_slot]]
                    for dn in c_dnodes; push!(parts, dn); end
                    push!(parts, dy_node, _hyp!(b, mwd_h))
                    dy_eq_wd = _imp_elim!(b, pn, _pack_left_and!(b, parts))

                    # Apply opB.respectfulness to get w_d =_B w_val
                    rn_n = _hyp!(b, op_resp_idx[ok])
                    for dv in c_dvals; rn_n = _forall_elim!(b, rn_n, dv); end
                    for bv in c_bvals; rn_n = _forall_elim!(b, rn_n, bv); end
                    rn_n = _forall_elim!(b, _forall_elim!(b, rn_n, w_d), w_val)
                    wd_eq_w = _imp_elim!(b, rn_n, _and_intro!(b,
                        _pack_left_and!(b, c_eqs),
                        _and_intro!(b, _hyp!(b, mwd_h), _hyp!(b, mw_h))))

                    dy_eq_w = _eq_trans!(b, _hyp!(b, trans_idx[bk]), d_y, w_d, w_val, dy_eq_wd, wd_eq_w)
                    return w_val, d_y, dy_node, dy_eq_w
                end
            end
        end
    end

    # Reflect conditions (if any — supports quasi-identities!)
    b_cond_eqs = Int[]
    for (idx, (rn_cl, rn_cr)) in enumerate(rn_conds)
        c_car = term_carrier(rn_cl.b_term)
        c_bk = c_car.decl.semantic_key
        if emb_kind === :unary
            cl_val, cl_eq = reflect_node!(rn_cl, b_cond_guards)
            cr_val, cr_eq = reflect_node!(rn_cr, b_cond_guards)
            f_c = emb.sort_embeddings[c_bk].unary_op.op_sym
            ctx = FormationContext(ctx_mems...)
            fy_l = apply_term(f_c, rn_cl.y_term; context=ctx)
            fy_r = apply_term(f_c, rn_cr.y_term; context=ctx)
            f_ceq = _map_resp!(b, _hyp!(b, emb_resp_idx[c_bk]), rn_cl.y_term, rn_cr.y_term, ceq_nodes[idx])
            b_ceq = _eq_chain!(b, _hyp!(b, trans_idx[c_bk]), _hyp!(b, sym_idx[c_bk]), [
                (cl_val, fy_l, :sym, cl_eq),
                (fy_l, fy_r, f_ceq),
                (fy_r, cr_val, cr_eq)
            ])
            push!(b_cond_eqs, b_ceq)
        else
            cl_val, cl_d, cl_dn, cl_eq = reflect_node!(rn_cl, b_cond_guards)
            cr_val, cr_d, cr_dn, cr_eq = reflect_node!(rn_cr, b_cond_guards)
            # D_c respectfulness: (y_l =_A y_r ∧ (D(y_l, cl_d) ∧ D(y_r, cr_d))) ⇒ cl_d =_B cr_d
            dr = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b,
                _hyp!(b, emb_resp_idx[c_bk]), rn_cl.y_term), rn_cr.y_term), cl_d), cr_d)
            d_ceq = _imp_elim!(b, dr, _and_intro!(b, ceq_nodes[idx], _and_intro!(b, cl_dn, cr_dn)))
            b_ceq = _eq_chain!(b, _hyp!(b, trans_idx[c_bk]), _hyp!(b, sym_idx[c_bk]), [
                (cl_val, cl_d, :sym, cl_eq),
                (cl_d, cr_d, d_ceq),
                (cr_d, cr_val, cr_eq)
            ])
            push!(b_cond_eqs, b_ceq)
        end
    end

    # Reflect LHS and RHS
    out_bk = out_B_car.decl.semantic_key
    if emb_kind === :unary
        lhs_val, lhs_eq = reflect_node!(rn_lhs, b_body_guards)
        rhs_val, rhs_eq = reflect_node!(rn_rhs, b_body_guards)
    else
        lhs_val, lhs_d, lhs_dn, lhs_eq = reflect_node!(rn_lhs, b_body_guards)
        rhs_val, rhs_d, rhs_dn, rhs_eq = reflect_node!(rn_rhs, b_body_guards)
    end
    b_guards = vcat(b_cond_guards, b_cond_eqs, b_body_guards)

    # 5. Instantiate target_law in B
    ctx = FormationContext(ctx_mems...)
    ln = _hyp!(b, law_idx)
    for vB in target_law.variables
        if emb_kind === :unary
            fv = emb.sort_embeddings[vB.carrier.decl.semantic_key].unary_op.op_sym
            ln = _forall_elim!(b, ln, apply_term(fv, env_A[vB.name]; context=ctx))
        else
            ln = _forall_elim!(b, ln, var_b_term[vB.name])
        end
    end
    for w in b_witnesses
        ln = _forall_elim!(b, ln, w)
    end
    b_eq = isempty(b_guards) ? ln : _imp_elim!(b, ln, _pack_left_and!(b, b_guards))

    # 6. Chain equalities in B and apply injectivity of f_out / D_out to obtain y_lhs =_A y_rhs
    if emb_kind === :unary
        f_out = se_out.unary_op.op_sym
        fy_l = apply_term(f_out, rn_lhs.y_term; context=ctx)
        fy_r = apply_term(f_out, rn_rhs.y_term; context=ctx)
        f_eq = _eq_chain!(b, _hyp!(b, trans_idx[out_bk]), _hyp!(b, sym_idx[out_bk]), [
            (fy_l, lhs_val, lhs_eq),
            (lhs_val, rhs_val, b_eq),
            (rhs_val, fy_r, :sym, rhs_eq)
        ])
        final_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, inj_idx), rn_lhs.y_term), rn_rhs.y_term), f_eq)
    else
        d_eq = _eq_chain!(b, _hyp!(b, trans_idx[out_bk]), _hyp!(b, sym_idx[out_bk]), [
            (lhs_d, lhs_val, lhs_eq),
            (lhs_val, rhs_val, b_eq),
            (rhs_val, rhs_d, :sym, rhs_eq)
        ])
        # inj_idx: ∀b1,b2∈B, ∀c1,c2∈A, (b1=b2 ∧ (D(c1,b1) ∧ D(c2,b2))) ⇒ c1 =_A c2
        inj_n = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b,
            _hyp!(b, inj_idx), lhs_d), rhs_d), rn_lhs.y_term), rn_rhs.y_term)
        final_eq = _imp_elim!(b, inj_n, _and_intro!(b, d_eq, _and_intro!(b, lhs_dn, rhs_dn)))
    end

    body = final_eq
    for i in length(ex_closes):-1:1
        body = ex_closes[i](body)
    end
    if has_imp
        body = _imp_intro!(b, imp_ant, body)
    end
    for i in length(fa_stack):-1:1
        f_fa, p_fa = fa_stack[i]
        body = _forall_intro!(b, f_fa, p_fa, body)
    end

    cert = _prune_certificate(b, body)
    return declare_theorem(theory, key, name, target, checked_proof(theory, target, Tuple(prems), cert))
end

# ---------------------------------------------------------------------------
# Compositional Term-Evaluation Reflection
# (Per-subterm reflection lemmas; formula size scales with subterm arity/depth)
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Public-API Parameter Binding (reuses SetSemantics shift_bound_variables,
# substitute_parameter, forall_in, and exists_in — preserves full formation
# checking, binder kinds, capture avoidance, and sealed IR authority)
# ---------------------------------------------------------------------------

function _bind_forall_in(domain::FormalTerm, param::ParameterTerm, body::FormalFormula;
        context::Union{Nothing, FormationContext} = nothing)
    shifted = shift_bound_variables(body, 1)
    bound_body = substitute_parameter(shifted, param, BoundVariableTerm(0, param.kind))
    return forall_in(domain; kind=param.kind, context=context) do _
        bound_body
    end
end

function _bind_exists_in(domain::FormalTerm, param::ParameterTerm, body::FormalFormula;
        context::Union{Nothing, FormationContext} = nothing)
    shifted = shift_bound_variables(body, 1)
    bound_body = substitute_parameter(shifted, param, BoundVariableTerm(0, param.kind))
    return exists_in(domain; kind=param.kind, context=context) do _
        bound_body
    end
end

function _term_reflect_lemma_formula(emb::AlgebraicEmbedding, b_t::AlgTerm, emb_kind::Symbol)
    a_t = translate_term_along_embedding(emb, b_t)
    vars_B = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars_B, seen_v, b_t)
    vars_A = AlgVar[AlgVar(v.name, emb.sort_embeddings[v.carrier.decl.semantic_key].source_carrier) for v in vars_B]

    pid = Ref(0)
    mkp(pfx) = (pid[] += 1; ParameterTerm("$(pfx)_$(pid[])", ObjectKind))
    ctx_mems = FormalFormula[]
    fa_binders = Tuple{FormalTerm, ParameterTerm}[]
    ex_binders = Tuple{FormalTerm, ParameterTerm}[]

    env_A = Dict{String, FormalTerm}()
    for v in vars_A
        p = mkp("trf_x_$(v.name)")
        push!(fa_binders, (v.carrier.symbol, p))
        push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env_A[v.name] = p
    end

    env_B = Dict{String, FormalTerm}()
    if emb_kind === :relational
        for v in vars_B
            p = mkp("trf_b_$(v.name)")
            push!(fa_binders, (v.carrier.symbol, p))
            push!(ctx_mems, membership_formula(p, v.carrier.symbol))
            env_B[v.name] = p
        end
    else
        ctx0 = FormationContext(ctx_mems...)
        for v in vars_B
            f_sym = emb.sort_embeddings[v.carrier.decl.semantic_key].unary_op.op_sym
            env_B[v.name] = apply_term(f_sym, env_A[v.name]; context=ctx0)
        end
    end

    # Post-order A-side witnesses and guards
    g_A = FormalFormula[]
    function elab_A!(t::AlgTerm)
        if t isa AlgVar
            return env_A[t.name]
        else
            op = t.op::RelationalOperation
            vals = FormalTerm[elab_A!(a) for a in t.args]
            T_sym = op.signature.output_sort.symbol
            yw = mkp("trf_y")
            push!(fa_binders, (T_sym, yw))
            push!(ctx_mems, membership_formula(yw, T_sym))
            ctx = FormationContext(ctx_mems...)
            push!(g_A, instantiate_relation_schema(op.rel_schema, vals, yw; context=ctx))
            return yw
        end
    end
    y_root = elab_A!(a_t)

    # Post-order B-side existential witnesses and guards
    g_B = FormalFormula[]
    function elab_B!(t::AlgTerm)
        if t isa AlgVar
            return env_B[t.name]
        else
            op = t.op::RelationalOperation
            vals = FormalTerm[elab_B!(a) for a in t.args]
            T_sym = op.signature.output_sort.symbol
            ww = mkp("trf_w")
            push!(ex_binders, (T_sym, ww))
            push!(ctx_mems, membership_formula(ww, T_sym))
            ctx = FormationContext(ctx_mems...)
            push!(g_B, instantiate_relation_schema(op.rel_schema, vals, ww; context=ctx))
            return ww
        end
    end
    w_root = elab_B!(b_t)

    TB = term_carrier(b_t)
    se_out = emb.sort_embeddings[TB.decl.semantic_key]
    fa_mems = FormalFormula[membership_formula(p, d) for (d, p) in fa_binders]
    if emb_kind === :unary
        ctx = FormationContext(ctx_mems...)
        eq_f = element_equality_formula(TB.symbol, apply_term(se_out.unary_op.op_sym, y_root; context=ctx), w_root; formation_context=ctx)
        inner = isempty(g_B) ? eq_f : and_formula(foldl((a, b) -> and_formula(a, b), g_B), eq_f)
        ex_mems = FormalFormula[membership_formula(p, d) for (d, p) in ex_binders]
        conseq = inner
        for i in length(ex_binders):-1:1
            rem_ctx = FormationContext(fa_mems..., ex_mems[1:i-1]...)
            conseq = _bind_exists_in(ex_binders[i][1], ex_binders[i][2], conseq; context=rem_ctx)
        end
        body = isempty(g_A) ? conseq : implies_formula(foldl((a, b) -> and_formula(a, b), g_A), conseq)
    else
        d_root = mkp("trf_d")
        push!(ex_binders, (TB.symbol, d_root))
        push!(ctx_mems, membership_formula(d_root, TB.symbol))
        ctx = FormationContext(ctx_mems...)
        d_ants = FormalFormula[
            instantiate_relation_schema(
                emb.sort_embeddings[v.carrier.decl.semantic_key].rel_op.rel_schema,
                FormalTerm[env_A[v.name]], env_B[v.name]; context=ctx)
            for v in vars_B]
        all_ants = vcat(g_A, d_ants)
        d_rel_f = instantiate_relation_schema(se_out.rel_op.rel_schema, FormalTerm[y_root], d_root; context=ctx)
        eq_f = element_equality_formula(TB.symbol, d_root, w_root; formation_context=ctx)
        lhs_part = isempty(g_B) ? d_rel_f : and_formula(foldl((a, b) -> and_formula(a, b), g_B), d_rel_f)
        inner = and_formula(lhs_part, eq_f)
        ex_mems = FormalFormula[membership_formula(p, d) for (d, p) in ex_binders]
        conseq = inner
        for i in length(ex_binders):-1:1
            rem_ctx = FormationContext(fa_mems..., ex_mems[1:i-1]...)
            conseq = _bind_exists_in(ex_binders[i][1], ex_binders[i][2], conseq; context=rem_ctx)
        end
        body = implies_formula(foldl((a, b) -> and_formula(a, b), all_ants), conseq)
    end

    for i in length(fa_binders):-1:1
        rem_ctx = i > 1 ? FormationContext(fa_mems[1:i-1]...) : nothing
        body = _bind_forall_in(fa_binders[i][1], fa_binders[i][2], body; context=rem_ctx)
    end
    return body
end

function _count_alg_apps(t::AlgTerm)
    t isa AlgVar && return 0
    return 1 + sum(_count_alg_apps(a) for a in t.args; init=0)
end

function _prove_term_reflection_lemma(
        theory::TheorySnapshot,
        emb::AlgebraicEmbedding,
        b_t::AlgTerm,
        emb_kind::Symbol;
        key_prefix::String,
        memo::Dict{String, Theorem} = Dict{String, Theorem}())
    b_t isa AlgApp || error("_prove_term_reflection_lemma requires AlgApp")
    target = _term_reflect_lemma_formula(emb, b_t, emb_kind)
    t = theory

    # Recursively prove lemmas for any AlgApp children
    child_lemmas = Union{Nothing, Theorem}[]
    for (ci, ch) in enumerate(b_t.args)
        if ch isa AlgApp
            t, cthm = _prove_term_reflection_lemma(t, emb, ch, emb_kind;
                key_prefix="$(key_prefix).c$(ci)", memo=memo)
            push!(child_lemmas, cthm)
        else
            push!(child_lemmas, nothing)
        end
    end

    opB = b_t.op::RelationalOperation
    n_op = arity(opB)
    ok = operation_key(opB)
    TB = term_carrier(b_t)
    tbk = TB.decl.semantic_key
    se_out = emb.sort_embeddings[tbk]

    prems = Any[
        _premise_for(opB.totality),
        _premise_for(n_op == 0 ? opB.functionality : opB.respectfulness),
        _premise_for(emb.preservation_evs[ok]),
        AdmissionAssumptionPremise(TB.refl_ref),
        AdmissionAssumptionPremise(TB.trans_ref),
    ]
    op_tot_idx = 1; op_resp_idx = 2; op_pres_idx = 3; refl_idx = 4; trans_idx = 5
    dtot_idx = 0
    if emb_kind === :relational
        push!(prems, _premise_for(se_out.rel_op.totality))
        dtot_idx = length(prems)
    end
    # Also add refl for child input sorts (for AlgVar children in :unary)
    in_refl_idx = Dict{String, Int}()
    for ch in b_t.args
        ck = term_carrier(ch).decl.semantic_key
        if !haskey(in_refl_idx, ck)
            if ck == tbk
                in_refl_idx[ck] = refl_idx
            else
                push!(prems, AdmissionAssumptionPremise(term_carrier(ch).refl_ref))
                in_refl_idx[ck] = length(prems)
            end
        end
    end
    child_prem_idx = Int[]
    for cthm in child_lemmas
        if cthm === nothing
            push!(child_prem_idx, 0)
        else
            push!(prems, _premise_for(cthm))
            push!(child_prem_idx, length(prems))
        end
    end

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    ctx_mems = FormalFormula[]
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target

    vars_B = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars_B, seen_v, b_t)
    env_A = Dict{String, FormalTerm}()
    for vB in vars_B
        sA = emb.sort_embeddings[vB.carrier.decl.semantic_key].source_carrier
        p = fresh_p("tl_x_$(vB.name)")
        push!(fa_stack, (cur_f, p)); push!(ctx_mems, membership_formula(p, sA.symbol))
        env_A[vB.name] = p; next_h += 1; cur_f = substitute_bound(cur_f.body, p)
    end
    env_B = Dict{String, FormalTerm}()
    if emb_kind === :relational
        for vB in vars_B
            p = fresh_p("tl_b_$(vB.name)")
            push!(fa_stack, (cur_f, p)); push!(ctx_mems, membership_formula(p, vB.carrier.symbol))
            env_B[vB.name] = p; next_h += 1; cur_f = substitute_bound(cur_f.body, p)
        end
    end

    # Introduce y witnesses in post-order, recording child slices
    all_ys = FormalTerm[]
    child_y_slices = Vector{Vector{FormalTerm}}()
    child_g_slices = Vector{Vector{Int}}()
    guard_count = Ref(0)
    function intro_ys!(bt::AlgTerm)
        if bt isa AlgVar
            return env_A[bt.name], FormalTerm[], Int[]
        else
            ys_here = FormalTerm[]; gs_here = Int[]
            for a in bt.args
                _, ya, ga = intro_ys!(a)
                append!(ys_here, ya); append!(gs_here, ga)
            end
            T_A = emb.sort_embeddings[term_carrier(bt).decl.semantic_key].source_carrier
            yw = fresh_p("tl_y")
            push!(fa_stack, (cur_f, yw)); push!(ctx_mems, membership_formula(yw, T_A.symbol))
            next_h += 1; cur_f = substitute_bound(cur_f.body, yw)
            guard_count[] += 1
            push!(all_ys, yw)
            push!(ys_here, yw); push!(gs_here, guard_count[])
            return yw, ys_here, gs_here
        end
    end

    child_y_roots = FormalTerm[]
    for a in b_t.args
        yr, ya, ga = intro_ys!(a)
        push!(child_y_roots, yr); push!(child_y_slices, ya); push!(child_g_slices, ga)
    end
    T_A_root = se_out.source_carrier
    y_root = fresh_p("tl_yroot")
    push!(fa_stack, (cur_f, y_root)); push!(ctx_mems, membership_formula(y_root, T_A_root.symbol))
    next_h += 1; cur_f = substitute_bound(cur_f.body, y_root)
    guard_count[] += 1
    root_g_slot = guard_count[]

    imp_ant = cur_f.antecedent
    conseq_f = cur_f.consequent
    ant_h = next_h; next_h += 1
    n_g = guard_count[]
    n_d = emb_kind === :relational ? length(vars_B) : 0
    all_ant = _unpack_left_and!(b, _hyp!(b, ant_h), n_g + n_d)
    g_nodes = all_ant[1:n_g]
    d_var_nodes = Dict{String, Int}()
    if emb_kind === :relational
        for (i, vB) in enumerate(vars_B)
            d_var_nodes[vB.name] = all_ant[n_g + i]
        end
    end

    ex_closes = Function[]
    all_w_terms = FormalTerm[]
    all_gb_nodes = Int[]

    c_bvals = FormalTerm[]
    c_dvals = FormalTerm[]
    c_dnodes = Int[]
    c_eqs = Int[]

    for (ci, ch) in enumerate(b_t.args)
        ck = term_carrier(ch).decl.semantic_key
        if ch isa AlgVar
            if emb_kind === :unary
                ctx = FormationContext(ctx_mems...)
                fv = apply_term(emb.sort_embeddings[ck].unary_op.op_sym, env_A[ch.name]; context=ctx)
                push!(c_bvals, fv)
                push!(c_eqs, _eq_refl!(b, _hyp!(b, in_refl_idx[ck]), fv))
            else
                bv = env_B[ch.name]
                push!(c_bvals, bv); push!(c_dvals, bv)
                push!(c_dnodes, d_var_nodes[ch.name])
                push!(c_eqs, _eq_refl!(b, _hyp!(b, in_refl_idx[ck]), bv))
            end
        else
            # Instantiate child_lemmas[ci]
            cvars = AlgVar[]; cseen = Dict{String, AlgebraicCarrier}()
            _collect_vars!(cvars, cseen, ch)
            cn = _hyp!(b, child_prem_idx[ci])
            for v in cvars; cn = _forall_elim!(b, cn, env_A[v.name]); end
            if emb_kind === :relational
                for v in cvars; cn = _forall_elim!(b, cn, env_B[v.name]); end
            end
            for yw in child_y_slices[ci]; cn = _forall_elim!(b, cn, yw); end
            c_ants = Int[g_nodes[s] for s in child_g_slices[ci]]
            if emb_kind === :relational
                for v in cvars; push!(c_ants, d_var_nodes[v.name]); end
            end
            c_ex = _imp_elim!(b, cn, _pack_left_and!(b, c_ants))
            # Unpack ExistsIn for each AlgApp in ch
            n_ch_apps = _count_alg_apps(ch)
            ch_ws = FormalTerm[]
            cur_ex_node = c_ex
            # Collect output carriers of AlgApps in ch in post-order
            ch_out_cars = AlgebraicCarrier[]
            function collect_out_cars!(tt::AlgTerm)
                tt isa AlgVar && return
                for aa in tt.args; collect_out_cars!(aa); end
                push!(ch_out_cars, term_carrier(tt))
            end
            collect_out_cars!(ch)
            for j in 1:n_ch_apps
                wj = fresh_p("tl_cw")
                push!(ctx_mems, membership_formula(wj, ch_out_cars[j].symbol))
                bh = next_h + 1; next_h += 2
                let exn = cur_ex_node, ww = wj
                    push!(ex_closes, body -> _exists_elim!(b, exn, ww, body))
                end
                cur_ex_node = _hyp!(b, bh)
                push!(ch_ws, wj); push!(all_w_terms, wj)
            end
            if emb_kind === :unary
                # cur_ex_node is (G_B(ch) ∧ (f(y_ch) = w_ch))
                gb_part = _and_l!(b, cur_ex_node)
                eq_part = _and_r!(b, cur_ex_node)
                append!(all_gb_nodes, _unpack_left_and!(b, gb_part, n_ch_apps))
                push!(c_bvals, ch_ws[end])
                push!(c_eqs, eq_part)
            else
                # One more ExistsIn for d_ch
                dc = fresh_p("tl_cd")
                push!(ctx_mems, membership_formula(dc, ch_out_cars[end].symbol))
                bh = next_h + 1; next_h += 2
                let exn = cur_ex_node, dd = dc
                    push!(ex_closes, body -> _exists_elim!(b, exn, dd, body))
                end
                body_c = _hyp!(b, bh)
                # body_c is ((G_B(ch) ∧ D(y_ch, dc)) ∧ (dc = w_ch))
                lhs_c = _and_l!(b, body_c)
                eq_part = _and_r!(b, body_c)
                gb_part = _and_l!(b, lhs_c)
                dn_part = _and_r!(b, lhs_c)
                append!(all_gb_nodes, _unpack_left_and!(b, gb_part, n_ch_apps))
                push!(c_bvals, ch_ws[end]); push!(c_dvals, dc)
                push!(c_dnodes, dn_part); push!(c_eqs, eq_part)
            end
        end
    end

    # Now apply root opB!
    tot_v = _hyp!(b, op_tot_idx)
    for bv in c_bvals; tot_v = _forall_elim!(b, tot_v, bv); end
    w_root = fresh_p("tl_wroot")
    push!(ctx_mems, membership_formula(w_root, TB.symbol))
    mw_h = next_h + 1; next_h += 2
    push!(ex_closes, body -> _exists_elim!(b, tot_v, w_root, body))
    push!(all_w_terms, w_root)
    push!(all_gb_nodes, _hyp!(b, mw_h))

    if emb_kind === :unary
        pn = _hyp!(b, op_pres_idx)
        for yr in child_y_roots; pn = _forall_elim!(b, pn, yr); end
        pn = _forall_elim!(b, pn, y_root)
        mb_fy = _imp_elim!(b, pn, g_nodes[root_g_slot])
        ctx = FormationContext(ctx_mems...)
        fy_root = apply_term(se_out.unary_op.op_sym, y_root; context=ctx)
        eq_root = if n_op == 0
            fn = _forall_elim!(b, _forall_elim!(b, _hyp!(b, op_resp_idx), fy_root), w_root)
            _imp_elim!(b, fn, _and_intro!(b, mb_fy, _hyp!(b, mw_h)))
        else
            rn_n = _hyp!(b, op_resp_idx)
            for i in 1:n_op
                fi = emb.sort_embeddings[opB.signature.input_sorts[i].decl.semantic_key].unary_op.op_sym
                rn_n = _forall_elim!(b, rn_n, apply_term(fi, child_y_roots[i]; context=ctx))
            end
            for bv in c_bvals; rn_n = _forall_elim!(b, rn_n, bv); end
            rn_n = _forall_elim!(b, _forall_elim!(b, rn_n, fy_root), w_root)
            _imp_elim!(b, rn_n, _and_intro!(b, _pack_left_and!(b, c_eqs), _and_intro!(b, mb_fy, _hyp!(b, mw_h))))
        end
        inner = _and_intro!(b, _pack_left_and!(b, all_gb_nodes), eq_root)
        # ExistsIntro all_w_terms from innermost to outermost
        ex_targets = FormalFormula[]
        cf = conseq_f
        for w in all_w_terms
            push!(ex_targets, cf)
            cf = substitute_bound(cf.body, w)
        end
        body = inner
        for i in length(all_w_terms):-1:1
            body = _exists_intro!(b, ex_targets[i], all_w_terms[i], body)
        end
    else
        dtot = _forall_elim!(b, _hyp!(b, dtot_idx), y_root)
        d_root = fresh_p("tl_droot")
        push!(ctx_mems, membership_formula(d_root, TB.symbol))
        dr_h = next_h + 1; next_h += 2
        push!(ex_closes, body -> _exists_elim!(b, dtot, d_root, body))
        dr_node = _hyp!(b, dr_h)

        all_direct = all(i -> c_dvals[i] === c_bvals[i], 1:n_op)
        eq_root = if all_direct
            pn = _hyp!(b, op_pres_idx)
            for yr in child_y_roots; pn = _forall_elim!(b, pn, yr); end
            pn = _forall_elim!(b, pn, y_root)
            for dv in c_dvals; pn = _forall_elim!(b, pn, dv); end
            pn = _forall_elim!(b, _forall_elim!(b, pn, d_root), w_root)
            parts = Int[g_nodes[root_g_slot]]
            for dn in c_dnodes; push!(parts, dn); end
            push!(parts, dr_node, _hyp!(b, mw_h))
            _imp_elim!(b, pn, _pack_left_and!(b, parts))
        else
            tot_d = _hyp!(b, op_tot_idx)
            for dv in c_dvals; tot_d = _forall_elim!(b, tot_d, dv); end
            w_d = fresh_p("tl_wd")
            push!(ctx_mems, membership_formula(w_d, TB.symbol))
            mwd_h = next_h + 1; next_h += 2
            push!(ex_closes, body -> _exists_elim!(b, tot_d, w_d, body))

            pn = _hyp!(b, op_pres_idx)
            for yr in child_y_roots; pn = _forall_elim!(b, pn, yr); end
            pn = _forall_elim!(b, pn, y_root)
            for dv in c_dvals; pn = _forall_elim!(b, pn, dv); end
            pn = _forall_elim!(b, _forall_elim!(b, pn, d_root), w_d)
            parts = Int[g_nodes[root_g_slot]]
            for dn in c_dnodes; push!(parts, dn); end
            push!(parts, dr_node, _hyp!(b, mwd_h))
            dr_eq_wd = _imp_elim!(b, pn, _pack_left_and!(b, parts))

            rn_n = _hyp!(b, op_resp_idx)
            for dv in c_dvals; rn_n = _forall_elim!(b, rn_n, dv); end
            for bv in c_bvals; rn_n = _forall_elim!(b, rn_n, bv); end
            rn_n = _forall_elim!(b, _forall_elim!(b, rn_n, w_d), w_root)
            wd_eq_w = _imp_elim!(b, rn_n, _and_intro!(b,
                _pack_left_and!(b, c_eqs), _and_intro!(b, _hyp!(b, mwd_h), _hyp!(b, mw_h))))
            _eq_trans!(b, _hyp!(b, trans_idx), d_root, w_d, w_root, dr_eq_wd, wd_eq_w)
        end

        inner = _and_intro!(b, _and_intro!(b, _pack_left_and!(b, all_gb_nodes), dr_node), eq_root)
        all_ex_terms = vcat(all_w_terms, FormalTerm[d_root])
        ex_targets = FormalFormula[]
        cf = conseq_f
        for wt in all_ex_terms
            push!(ex_targets, cf)
            cf = substitute_bound(cf.body, wt)
        end
        body = inner
        for i in length(all_ex_terms):-1:1
            body = _exists_intro!(b, ex_targets[i], all_ex_terms[i], body)
        end
    end

    for i in length(ex_closes):-1:1
        body = ex_closes[i](body)
    end
    body = _imp_intro!(b, imp_ant, body)
    for i in length(fa_stack):-1:1
        body = _forall_intro!(b, fa_stack[i][1], fa_stack[i][2], body)
    end

    cert = _prune_certificate(b, body)
    t, thm = declare_theorem(t, key_prefix, "TermReflect($key_prefix)", target,
        checked_proof(t, target, Tuple(prems), cert))
    return (t, thm)
end

function _reflect_equational_identity_relational_shallow(
        theory::TheorySnapshot,
        emb::AlgebraicEmbedding,
        target_law::EquationalLaw;
        key::String,
        name::String)
    t_B = target_law.lhs
    u_B = target_law.rhs
    t_A = translate_term_along_embedding(emb, t_B)
    u_A = translate_term_along_embedding(emb, u_B)
    target = elaborate_conditional_term_equation(Pair{AlgTerm, AlgTerm}[], t_A, u_A)

    out_B_car = term_carrier(t_B)
    out_bk = out_B_car.decl.semantic_key
    se_out = emb.sort_embeddings[out_bk]

    # Collect unique RelationalOperations in t_B and u_B and prove one
    # single-operation reflection lemma (depth <= 7 for binary ops) per op.
    t = theory
    op_list = RelationalOperation[]
    op_seen = Set{String}()
    function collect_ops!(tt::AlgTerm)
        tt isa AlgVar && return
        for a in tt.args; collect_ops!(a); end
        op = tt.op::RelationalOperation
        ok = operation_key(op)
        if !(ok in op_seen)
            push!(op_seen, ok)
            push!(op_list, op)
        end
    end
    collect_ops!(t_B); collect_ops!(u_B)

    op_lemmas = Dict{String, Theorem}()
    for (oi, op) in enumerate(op_list)
        ok = operation_key(op)
        fvars = Tuple(AlgVar("sx_$i", s) for (i, s) in enumerate(op.signature.input_sorts))
        single_app = AlgApp(op, fvars)
        t, lthm = _prove_term_reflection_lemma(t, emb, single_app, :relational;
            key_prefix="$(key).op$(oi)")
        op_lemmas[ok] = lthm
    end

    prems = Any[
        _premise_for(target_law.evidence),
        _premise_for(se_out.injective_ev),
        AdmissionAssumptionPremise(out_B_car.refl_ref),
        AdmissionAssumptionPremise(out_B_car.sym_ref),
        AdmissionAssumptionPremise(out_B_car.trans_ref),
    ]
    law_idx = 1; inj_idx = 2; refl_idx = 3; sym_idx = 4; trans_idx = 5

    op_lem_idx = Dict{String, Int}()
    op_tot_idx = Dict{String, Int}()
    op_resp_idx = Dict{String, Int}()
    sort_refl_idx = Dict{String, Int}(out_bk => refl_idx)
    sort_trans_idx = Dict{String, Int}(out_bk => trans_idx)
    for op in op_list
        ok = operation_key(op)
        push!(prems, _premise_for(op_lemmas[ok])); op_lem_idx[ok] = length(prems)
        push!(prems, _premise_for(op.totality)); op_tot_idx[ok] = length(prems)
        n_op = arity(op)
        push!(prems, _premise_for(n_op == 0 ? op.functionality : op.respectfulness)); op_resp_idx[ok] = length(prems)
        for s in (op.signature.input_sorts..., op.signature.output_sort)
            sk = s.decl.semantic_key
            if !haskey(sort_refl_idx, sk)
                push!(prems, AdmissionAssumptionPremise(s.refl_ref)); sort_refl_idx[sk] = length(prems)
            end
            if !haskey(sort_trans_idx, sk)
                push!(prems, AdmissionAssumptionPremise(s.trans_ref)); sort_trans_idx[sk] = length(prems)
            end
        end
    end

    emb_tot_idx = Dict{String, Int}()
    for vB in target_law.variables
        bk = vB.carrier.decl.semantic_key
        if !haskey(emb_tot_idx, bk)
            push!(prems, _premise_for(emb.sort_embeddings[bk].rel_op.totality))
            emb_tot_idx[bk] = length(prems)
        end
    end

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    ctx_mems = FormalFormula[]
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target

    vars_A = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars_A, seen_v, t_A); _collect_vars!(vars_A, seen_v, u_A)
    env_A = Dict{String, FormalTerm}()
    for v in vars_A
        p = fresh_p("rs_$(v.name)")
        push!(fa_stack, (cur_f, p)); push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env_A[v.name] = p; next_h += 1; cur_f = substitute_bound(cur_f.body, p)
    end

    # Introduce A-side witnesses in post-order, recording each node's y and guard slot
    guard_count = Ref(0)
    node_y = Dict{UInt, FormalTerm}()
    node_g = Dict{UInt, Int}()
    function intro_ys!(bt::AlgTerm)
        if bt isa AlgVar
            return env_A[bt.name]
        else
            for a in bt.args; intro_ys!(a); end
            T_A = emb.sort_embeddings[term_carrier(bt).decl.semantic_key].source_carrier
            yw = fresh_p("rs_y")
            push!(fa_stack, (cur_f, yw)); push!(ctx_mems, membership_formula(yw, T_A.symbol))
            next_h += 1; cur_f = substitute_bound(cur_f.body, yw)
            guard_count[] += 1
            node_y[objectid(bt)] = yw
            node_g[objectid(bt)] = guard_count[]
            return yw
        end
    end
    y_lhs = intro_ys!(t_B)
    y_rhs = intro_ys!(u_B)
    n_guards = guard_count[]
    imp_ant = n_guards > 0 ? cur_f.antecedent : nothing
    g_nodes = Int[]
    if n_guards > 0
        ant_h = next_h; next_h += 1
        append!(g_nodes, _unpack_left_and!(b, _hyp!(b, ant_h), n_guards))
    end

    ex_closes = Function[]
    var_b_term = Dict{String, FormalTerm}()
    var_d_node = Dict{String, Int}()
    for vB in target_law.variables
        bk = vB.carrier.decl.semantic_key
        tot_n = _forall_elim!(b, _hyp!(b, emb_tot_idx[bk]), env_A[vB.name])
        bv = fresh_p("rs_b_$(vB.name)")
        push!(ctx_mems, membership_formula(bv, vB.carrier.symbol))
        dh = next_h + 1; next_h += 2
        push!(ex_closes, body -> _exists_elim!(b, tot_n, bv, body))
        var_b_term[vB.name] = bv; var_d_node[vB.name] = _hyp!(b, dh)
    end

    b_witnesses = FormalTerm[]
    b_guards = Int[]

    # Post-order evaluation of side_term using single-op lemmas (depth <= 7)
    function eval_side!(bt::AlgTerm)
        if bt isa AlgVar
            bv = var_b_term[bt.name]
            bk = bt.carrier.decl.semantic_key
            return (bv, bv, var_d_node[bt.name], _eq_refl!(b, _hyp!(b, sort_refl_idx[bk]), bv))
        end
        op = bt.op::RelationalOperation
        ok = operation_key(op)
        TB = term_carrier(bt)
        tbk = TB.decl.semantic_key
        n_op = arity(op)

        c_yvals = FormalTerm[]
        c_bvals = FormalTerm[]
        c_dvals = FormalTerm[]
        c_dnodes = Int[]
        c_eqs = Int[]
        for a in bt.args
            ya = a isa AlgVar ? env_A[a.name] : node_y[objectid(a)]
            bv, dv, dn, eq = eval_side!(a)
            push!(c_yvals, ya); push!(c_bvals, bv); push!(c_dvals, dv)
            push!(c_dnodes, dn); push!(c_eqs, eq)
        end

        y_here = node_y[objectid(bt)]
        g_here = g_nodes[node_g[objectid(bt)]]

        # Instantiate single-op lemma L_op(c_yvals..., c_dvals..., y_here)
        ln = _hyp!(b, op_lem_idx[ok])
        for yv in c_yvals; ln = _forall_elim!(b, ln, yv); end
        for dv in c_dvals; ln = _forall_elim!(b, ln, dv); end
        ln = _forall_elim!(b, ln, y_here)
        ants = Int[g_here]
        for dn in c_dnodes; push!(ants, dn); end
        ex_w = _imp_elim!(b, ln, _pack_left_and!(b, ants))

        # Unpack ∃ w_d, ∃ d_here, ((R_B(c_dvals..., w_d) ∧ D(y_here, d_here)) ∧ (d_here = w_d))
        w_d = fresh_p("rs_wd")
        push!(ctx_mems, membership_formula(w_d, TB.symbol))
        bh1 = next_h + 1; next_h += 2
        let exn = ex_w, ww = w_d
            push!(ex_closes, body -> _exists_elim!(b, exn, ww, body))
        end
        ex_d = _hyp!(b, bh1)

        d_here = fresh_p("rs_dh")
        push!(ctx_mems, membership_formula(d_here, TB.symbol))
        bh2 = next_h + 1; next_h += 2
        let exn = ex_d, dd = d_here
            push!(ex_closes, body -> _exists_elim!(b, exn, dd, body))
        end
        body_op = _hyp!(b, bh2)
        lhs_op = _and_l!(b, body_op)
        d_eq_wd = _and_r!(b, body_op)
        rb_wd = _and_l!(b, lhs_op)
        d_here_node = _and_r!(b, lhs_op)

        all_direct = all(i -> c_dvals[i] === c_bvals[i], 1:n_op)
        if all_direct
            push!(b_witnesses, w_d)
            push!(b_guards, rb_wd)
            return (w_d, d_here, d_here_node, d_eq_wd)
        else
            tot_v = _hyp!(b, op_tot_idx[ok])
            for bv in c_bvals; tot_v = _forall_elim!(b, tot_v, bv); end
            w_here = fresh_p("rs_w")
            push!(ctx_mems, membership_formula(w_here, TB.symbol))
            bh3 = next_h + 1; next_h += 2
            let exn = tot_v, ww = w_here
                push!(ex_closes, body -> _exists_elim!(b, exn, ww, body))
            end
            rb_w = _hyp!(b, bh3)

            rn = _hyp!(b, op_resp_idx[ok])
            for dv in c_dvals; rn = _forall_elim!(b, rn, dv); end
            for bv in c_bvals; rn = _forall_elim!(b, rn, bv); end
            rn = _forall_elim!(b, _forall_elim!(b, rn, w_d), w_here)
            wd_eq_w = _imp_elim!(b, rn, _and_intro!(b,
                _pack_left_and!(b, c_eqs), _and_intro!(b, rb_wd, rb_w)))
            d_eq_w = _eq_trans!(b, _hyp!(b, sort_trans_idx[tbk]), d_here, w_d, w_here, d_eq_wd, wd_eq_w)
            push!(b_witnesses, w_here)
            push!(b_guards, rb_w)
            return (w_here, d_here, d_here_node, d_eq_w)
        end
    end

    lhs_val, lhs_d, lhs_dn, lhs_eq = eval_side!(t_B)
    rhs_val, rhs_d, rhs_dn, rhs_eq = eval_side!(u_B)

    ln = _hyp!(b, law_idx)
    for vB in target_law.variables
        ln = _forall_elim!(b, ln, var_b_term[vB.name])
    end
    for w in b_witnesses; ln = _forall_elim!(b, ln, w); end
    b_eq = isempty(b_guards) ? ln : _imp_elim!(b, ln, _pack_left_and!(b, b_guards))

    d_eq = _eq_chain!(b, _hyp!(b, trans_idx), _hyp!(b, sym_idx), [
        (lhs_d, lhs_val, lhs_eq),
        (lhs_val, rhs_val, b_eq),
        (rhs_val, rhs_d, :sym, rhs_eq)
    ])
    inj_n = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b,
        _hyp!(b, inj_idx), lhs_d), rhs_d), y_lhs), y_rhs)
    final_eq = _imp_elim!(b, inj_n, _and_intro!(b, d_eq, _and_intro!(b, lhs_dn, rhs_dn)))

    body = final_eq
    for i in length(ex_closes):-1:1
        body = ex_closes[i](body)
    end
    if n_guards > 0
        body = _imp_intro!(b, imp_ant, body)
    end
    for i in length(fa_stack):-1:1
        body = _forall_intro!(b, fa_stack[i][1], fa_stack[i][2], body)
    end
    cert = _prune_certificate(b, body)
    return declare_theorem(t, key, name, target, checked_proof(t, target, Tuple(prems), cert))
end

function _reflect_equational_identity_compositional(
        theory::TheorySnapshot,
        emb::AlgebraicEmbedding,
        target_law::EquationalLaw;
        key::String,
        name::String)
    out_B_car = term_carrier(target_law.lhs)
    if emb.sort_embeddings[out_B_car.decl.semantic_key].kind === :relational
        return _reflect_equational_identity_relational_shallow(theory, emb, target_law; key=key, name=name)
    end
    t_B = target_law.lhs
    u_B = target_law.rhs
    t_A = translate_term_along_embedding(emb, t_B)
    u_A = translate_term_along_embedding(emb, u_B)
    target = elaborate_conditional_term_equation(Pair{AlgTerm, AlgTerm}[], t_A, u_A)

    out_B_car = term_carrier(t_B)
    out_bk = out_B_car.decl.semantic_key
    se_out = emb.sort_embeddings[out_bk]
    emb_kind = se_out.kind

    t = theory
    lhs_lem = nothing
    rhs_lem = nothing
    if t_B isa AlgApp
        t, lhs_lem = _prove_term_reflection_lemma(t, emb, t_B, emb_kind; key_prefix="$(key).lhs_lem")
    end
    if u_B isa AlgApp
        t, rhs_lem = _prove_term_reflection_lemma(t, emb, u_B, emb_kind; key_prefix="$(key).rhs_lem")
    end

    prems = Any[
        _premise_for(target_law.evidence),
        _premise_for(se_out.injective_ev),
        AdmissionAssumptionPremise(out_B_car.refl_ref),
        AdmissionAssumptionPremise(out_B_car.sym_ref),
        AdmissionAssumptionPremise(out_B_car.trans_ref),
    ]
    law_idx = 1; inj_idx = 2; refl_idx = 3; sym_idx = 4; trans_idx = 5
    lhs_lem_idx = 0; rhs_lem_idx = 0
    if lhs_lem !== nothing; push!(prems, _premise_for(lhs_lem)); lhs_lem_idx = length(prems); end
    if rhs_lem !== nothing; push!(prems, _premise_for(rhs_lem)); rhs_lem_idx = length(prems); end
    emb_tot_idx = Dict{String, Int}()
    if emb_kind === :relational
        for vB in target_law.variables
            bk = vB.carrier.decl.semantic_key
            if !haskey(emb_tot_idx, bk)
                push!(prems, _premise_for(emb.sort_embeddings[bk].rel_op.totality))
                emb_tot_idx[bk] = length(prems)
            end
        end
    end

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    ctx_mems = FormalFormula[]
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    cur_f = target

    vars_A = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars_A, seen_v, t_A); _collect_vars!(vars_A, seen_v, u_A)
    env_A = Dict{String, FormalTerm}()
    for v in vars_A
        p = fresh_p("rc_$(v.name)")
        push!(fa_stack, (cur_f, p)); push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env_A[v.name] = p; next_h += 1; cur_f = substitute_bound(cur_f.body, p)
    end

    guard_count = Ref(0)
    function intro_ys!(bt::AlgTerm)
        if bt isa AlgVar
            return env_A[bt.name], FormalTerm[], Int[]
        else
            ys_h = FormalTerm[]; gs_h = Int[]
            for a in bt.args
                _, ya, ga = intro_ys!(a)
                append!(ys_h, ya); append!(gs_h, ga)
            end
            T_A = emb.sort_embeddings[term_carrier(bt).decl.semantic_key].source_carrier
            yw = fresh_p("rc_y")
            push!(fa_stack, (cur_f, yw)); push!(ctx_mems, membership_formula(yw, T_A.symbol))
            next_h += 1; cur_f = substitute_bound(cur_f.body, yw)
            guard_count[] += 1
            push!(ys_h, yw); push!(gs_h, guard_count[])
            return yw, ys_h, gs_h
        end
    end

    y_lhs, ys_lhs, gs_lhs = intro_ys!(t_B)
    y_rhs, ys_rhs, gs_rhs = intro_ys!(u_B)
    n_guards = guard_count[]
    imp_ant = n_guards > 0 ? cur_f.antecedent : nothing
    g_nodes = Int[]
    if n_guards > 0
        ant_h = next_h; next_h += 1
        append!(g_nodes, _unpack_left_and!(b, _hyp!(b, ant_h), n_guards))
    end

    ex_closes = Function[]
    var_b_term = Dict{String, FormalTerm}()
    var_d_node = Dict{String, Int}()
    if emb_kind === :relational
        for vB in target_law.variables
            bk = vB.carrier.decl.semantic_key
            tot_n = _forall_elim!(b, _hyp!(b, emb_tot_idx[bk]), env_A[vB.name])
            bv = fresh_p("rc_b_$(vB.name)")
            push!(ctx_mems, membership_formula(bv, vB.carrier.symbol))
            dh = next_h + 1; next_h += 2
            push!(ex_closes, body -> _exists_elim!(b, tot_n, bv, body))
            var_b_term[vB.name] = bv; var_d_node[vB.name] = _hyp!(b, dh)
        end
    end

    b_witnesses = FormalTerm[]
    b_guards = Int[]

    function unpack_side!(bt::AlgTerm, lem_idx::Int, y_root::FormalTerm, ys_side::Vector{FormalTerm}, gs_side::Vector{Int})
        if bt isa AlgVar
            if emb_kind === :unary
                ctx = FormationContext(ctx_mems...)
                val = apply_term(se_out.unary_op.op_sym, env_A[bt.name]; context=ctx)
                return val, val, 0, _eq_refl!(b, _hyp!(b, refl_idx), val)
            else
                bv = var_b_term[bt.name]
                return bv, bv, var_d_node[bt.name], _eq_refl!(b, _hyp!(b, refl_idx), bv)
            end
        end
        svars = AlgVar[]; sseen = Dict{String, AlgebraicCarrier}()
        _collect_vars!(svars, sseen, bt)
        ln = _hyp!(b, lem_idx)
        for v in svars; ln = _forall_elim!(b, ln, env_A[v.name]); end
        if emb_kind === :relational
            for v in svars; ln = _forall_elim!(b, ln, var_b_term[v.name]); end
        end
        for yw in ys_side; ln = _forall_elim!(b, ln, yw); end
        ants = Int[g_nodes[s] for s in gs_side]
        if emb_kind === :relational
            for v in svars; push!(ants, var_d_node[v.name]); end
        end
        cur_ex = _imp_elim!(b, ln, _pack_left_and!(b, ants))
        n_apps = _count_alg_apps(bt)
        out_cars = AlgebraicCarrier[]
        function collect_oc!(tt::AlgTerm)
            tt isa AlgVar && return
            for aa in tt.args; collect_oc!(aa); end
            push!(out_cars, term_carrier(tt))
        end
        collect_oc!(bt)
        ws = FormalTerm[]
        for j in 1:n_apps
            wj = fresh_p("rc_w")
            push!(ctx_mems, membership_formula(wj, out_cars[j].symbol))
            bh = next_h + 1; next_h += 2
            let exn = cur_ex, ww = wj
                push!(ex_closes, body -> _exists_elim!(b, exn, ww, body))
            end
            cur_ex = _hyp!(b, bh)
            push!(ws, wj); push!(b_witnesses, wj)
        end
        if emb_kind === :unary
            gb_p = _and_l!(b, cur_ex); eq_p = _and_r!(b, cur_ex)
            append!(b_guards, _unpack_left_and!(b, gb_p, n_apps))
            return ws[end], ws[end], 0, eq_p
        else
            dc = fresh_p("rc_d")
            push!(ctx_mems, membership_formula(dc, out_cars[end].symbol))
            bh = next_h + 1; next_h += 2
            let exn = cur_ex, dd = dc
                push!(ex_closes, body -> _exists_elim!(b, exn, dd, body))
            end
            body_s = _hyp!(b, bh)
            lhs_s = _and_l!(b, body_s); eq_p = _and_r!(b, body_s)
            gb_p = _and_l!(b, lhs_s); dn_p = _and_r!(b, lhs_s)
            append!(b_guards, _unpack_left_and!(b, gb_p, n_apps))
            return ws[end], dc, dn_p, eq_p
        end
    end

    lhs_val, lhs_d, lhs_dn, lhs_eq = unpack_side!(t_B, lhs_lem_idx, y_lhs, ys_lhs, gs_lhs)
    rhs_val, rhs_d, rhs_dn, rhs_eq = unpack_side!(u_B, rhs_lem_idx, y_rhs, ys_rhs, gs_rhs)

    ctx = FormationContext(ctx_mems...)
    ln = _hyp!(b, law_idx)
    for vB in target_law.variables
        if emb_kind === :unary
            fv = emb.sort_embeddings[vB.carrier.decl.semantic_key].unary_op.op_sym
            ln = _forall_elim!(b, ln, apply_term(fv, env_A[vB.name]; context=ctx))
        else
            ln = _forall_elim!(b, ln, var_b_term[vB.name])
        end
    end
    for w in b_witnesses; ln = _forall_elim!(b, ln, w); end
    b_eq = isempty(b_guards) ? ln : _imp_elim!(b, ln, _pack_left_and!(b, b_guards))

    final_eq = if emb_kind === :unary
        f_out = se_out.unary_op.op_sym
        fy_l = apply_term(f_out, y_lhs; context=ctx)
        fy_r = apply_term(f_out, y_rhs; context=ctx)
        f_eq = _eq_chain!(b, _hyp!(b, trans_idx), _hyp!(b, sym_idx), [
            (fy_l, lhs_val, lhs_eq),
            (lhs_val, rhs_val, b_eq),
            (rhs_val, fy_r, :sym, rhs_eq)
        ])
        _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, inj_idx), y_lhs), y_rhs), f_eq)
    else
        d_eq = _eq_chain!(b, _hyp!(b, trans_idx), _hyp!(b, sym_idx), [
            (lhs_d, lhs_val, lhs_eq),
            (lhs_val, rhs_val, b_eq),
            (rhs_val, rhs_d, :sym, rhs_eq)
        ])
        inj_n = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _forall_elim!(b,
            _hyp!(b, inj_idx), lhs_d), rhs_d), y_lhs), y_rhs)
        _imp_elim!(b, inj_n, _and_intro!(b, d_eq, _and_intro!(b, lhs_dn, rhs_dn)))
    end

    body = final_eq
    for i in length(ex_closes):-1:1
        body = ex_closes[i](body)
    end
    if n_guards > 0
        body = _imp_intro!(b, imp_ant, body)
    end
    for i in length(fa_stack):-1:1
        body = _forall_intro!(b, fa_stack[i][1], fa_stack[i][2], body)
    end
    cert = _prune_certificate(b, body)
    return declare_theorem(t, key, name, target, checked_proof(t, target, Tuple(prems), cert))
end

"""
    reflect_equational_laws(theory::TheorySnapshot, emb::AlgebraicEmbedding,
        laws::Vector{EquationalLaw}; key_prefix) -> (TheorySnapshot, Vector{EquationalLaw})

Batch-reflect a list of `EquationalLaw`s from B to A along `emb`, returning
`(theory, reflected_laws)` where each law's evidence is a `KernelChecked` `Theorem`.
"""
function reflect_equational_laws(
        theory::TheorySnapshot,
        emb::AlgebraicEmbedding,
        laws::Vector{EquationalLaw};
        key_prefix::String = "gen3a.reflect")
    t = theory
    out = EquationalLaw[]
    for law in laws
        t, thm = reflect_equational_identity(t, emb, law;
            key="$(key_prefix).$(law.name)", name="Reflected $(law.name)")
        t_A = translate_term_along_embedding(emb, law.lhs)
        u_A = translate_term_along_embedding(emb, law.rhs)
        conds_A = Pair{AlgTerm, AlgTerm}[
            translate_term_along_embedding(emb, cl) => translate_term_along_embedding(emb, cr)
            for (cl, cr) in law.conditions
        ]
        push!(out, register_equational_law(t, law.name, thm, t_A, u_A; conditions=conds_A))
    end
    return (t, out)
end
