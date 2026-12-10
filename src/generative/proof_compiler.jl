# GEN0-C: Real SetSemantics Proof Compiler for Generic Equational Proof Traces.
#
# Compiles any valid `EquationalProofTrace` into a real `SetSemantics.ProofCertificate`,
# verifies it with `SetSemantics.checked_proof`, and admits a `KernelChecked` `Theorem`.
#
# No second trusted kernel is introduced: every mathematical conclusion is independently
# re-checked by the existing SetSemantics proof kernel.

struct _EvalNode
    term::AlgTerm
    val::FormalTerm
    witness::Union{Nothing, ParameterTerm}
    proj_eqs::Vector{Int}
    children::Vector{_EvalNode}
end

mutable struct _CompilerState
    b::_CertBuilder
    next_hyp::Int
    fresh_id::Int
    ctx_mems::Vector{FormalFormula}
    refl_idx::Dict{String, Int}
    sym_idx::Dict{String, Int}
    trans_idx::Dict{String, Int}
    op_resp_idx::Dict{String, Int}
    op_ex_idx::Dict{String, Int}
    op_uniq_idx::Dict{String, Int}
    law_idx::Dict{String, Int}
end

function _fresh_param!(st::_CompilerState, prefix::String)
    st.fresh_id += 1
    return ParameterTerm("$(prefix)_$(st.fresh_id)", ObjectKind)
end

function _cur_ctx(st::_CompilerState)
    return FormationContext(st.ctx_mems...)
end

function _unpack_left_and!(b::_CertBuilder, root_node::Int, count::Int)
    count == 0 && return Int[]
    count == 1 && return Int[root_node]
    res = Vector{Int}(undef, count)
    cur = root_node
    for i in count:-1:2
        res[i] = _and_r!(b, cur)
        cur = _and_l!(b, cur)
    end
    res[1] = cur
    return res
end

function _pack_left_and!(b::_CertBuilder, nodes::Vector{Int})
    isempty(nodes) && throw(ArgumentError("_pack_left_and! requires at least one node"))
    acc = nodes[1]
    for i in 2:length(nodes)
        acc = _and_intro!(b, acc, nodes[i])
    end
    return acc
end

function _index_eval_nodes!(cache::Dict{String, _EvalNode}, ev::_EvalNode)
    k = _canon_term_key(ev.term)
    if !haskey(cache, k)
        cache[k] = ev
    end
    for c in ev.children
        _index_eval_nodes!(cache, c)
    end
    return cache
end

# Materialize an AlgTerm using ExistsElim on pair_exists / singleton.nonempty
function _materialize_term!(st::_CompilerState, t::AlgTerm, env::Dict{String, FormalTerm};
        reuse::Union{Nothing, Dict{String, _EvalNode}} = nothing)
    if reuse !== nothing
        ck = _canon_term_key(t)
        if haskey(reuse, ck)
            return reuse[ck], identity
        end
    end
    if t isa AlgVar
        return _EvalNode(t, env[t.name], nothing, Int[], _EvalNode[]), identity
    elseif t isa AlgApp
        op = t.op
        k = operation_key(op)
        if op isa NullaryOperation
            ex_ne = _hyp!(st.b, st.op_ex_idx[k])
            tw = _fresh_param!(st, "mtw")
            push!(st.ctx_mems, membership_formula(tw, op.singleton.carrier.symbol))
            st.next_hyp += 2
            val = apply_term(op.op_sym, tw; context=_cur_ctx(st))
            node = _EvalNode(t, val, tw, Int[], _EvalNode[])
            close_fn = body -> _exists_elim!(st.b, ex_ne, tw, body)
            return node, close_fn
        elseif op isa UnaryOperation
            c1, close1 = _materialize_term!(st, t.args[1], env; reuse=reuse)
            val = apply_term(op.op_sym, c1.val; context=_cur_ctx(st))
            return _EvalNode(t, val, nothing, Int[], _EvalNode[c1]), close1
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            c1, close1 = _materialize_term!(st, t.args[1], env; reuse=reuse)
            c2, close2 = _materialize_term!(st, t.args[2], env; reuse=reuse)
            ex_p = _forall_elim!(st.b, _forall_elim!(st.b, _hyp!(st.b, st.op_ex_idx[k]), c1.val), c2.val)
            pw = _fresh_param!(st, "mpw")
            push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
            pair_h = st.next_hyp + 1
            st.next_hyp += 2
            h_pair = _hyp!(st.b, pair_h)
            eq1 = _and_l!(st.b, h_pair)
            eq2 = _and_r!(st.b, h_pair)
            val = apply_term(op.op_sym, pw; context=_cur_ctx(st))
            node = _EvalNode(t, val, pw, Int[eq1, eq2], _EvalNode[c1, c2])
            close_fn = body -> close1(close2(_exists_elim!(st.b, ex_p, pw, body)))
            return node, close_fn
        elseif op isa TernaryOperation
            c1, close1 = _materialize_term!(st, t.args[1], env; reuse=reuse)
            c2, close2 = _materialize_term!(st, t.args[2], env; reuse=reuse)
            c3, close3 = _materialize_term!(st, t.args[3], env; reuse=reuse)
            ex_p = _forall_elim!(st.b, _forall_elim!(st.b, _forall_elim!(st.b, _hyp!(st.b, st.op_ex_idx[k]), c1.val), c2.val), c3.val)
            pw = _fresh_param!(st, "mpw")
            push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
            pair_h = st.next_hyp + 1
            st.next_hyp += 2
            h_pair = _hyp!(st.b, pair_h)
            eq1 = _and_l!(st.b, h_pair)
            eq23 = _and_r!(st.b, h_pair)
            eq2 = _and_l!(st.b, eq23)
            eq3 = _and_r!(st.b, eq23)
            val = apply_term(op.op_sym, pw; context=_cur_ctx(st))
            node = _EvalNode(t, val, pw, Int[eq1, eq2, eq3], _EvalNode[c1, c2, c3])
            close_fn = body -> close1(close2(close3(_exists_elim!(st.b, ex_p, pw, body))))
            return node, close_fn
        elseif op isa RelationalOperation
            children = _EvalNode[]
            closes = Function[]
            for a in t.args
                ci, cl = _materialize_term!(st, a, env; reuse=reuse)
                push!(children, ci); push!(closes, cl)
            end
            ex_y = _hyp!(st.b, st.op_ex_idx[k])
            for c in children
                ex_y = _forall_elim!(st.b, ex_y, c.val)
            end
            yw = _fresh_param!(st, "mry")
            push!(st.ctx_mems, membership_formula(yw, op.signature.output_sort.symbol))
            rel_h = st.next_hyp + 1
            st.next_hyp += 2
            node = _EvalNode(t, yw, yw, Int[_hyp!(st.b, rel_h)], children)
            close_fn = body -> begin
                res = _exists_elim!(st.b, ex_y, yw, body)
                for i in length(closes):-1:1
                    res = closes[i](res)
                end
                return res
            end
            return node, close_fn
        end
    end
    error("Unsupported AlgTerm in _materialize_term!: $(typeof(t))")
end

# Prove n1.val =_S n2.val when n1 and n2 evaluate the same AlgTerm
function _eval_equal!(st::_CompilerState, n1::_EvalNode, n2::_EvalNode)
    c_key = term_carrier(n1.term).decl.semantic_key
    if n1.val == n2.val
        return _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), n1.val)
    end
    t = n1.term
    if t isa AlgVar
        return _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), n1.val)
    elseif t isa AlgApp
        op = t.op
        k = operation_key(op)
        h_resp = _hyp!(st.b, st.op_resp_idx[k])
        if op isa NullaryOperation
            t_eq = _forall_elim!(st.b, _forall_elim!(st.b, _hyp!(st.b, st.op_uniq_idx[k]), n1.witness), n2.witness)
            return _map_resp!(st.b, h_resp, n1.witness, n2.witness, t_eq)
        elseif op isa UnaryOperation
            eq1 = _eval_equal!(st, n1.children[1], n2.children[1])
            return _map_resp!(st.b, h_resp, n1.children[1].val, n2.children[1].val, eq1)
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            A_key = (op isa BinaryOperation ? op.carrier : op.presentation.left_carrier).decl.semantic_key
            B_key = (op isa BinaryOperation ? op.carrier : op.presentation.right_carrier).decl.semantic_key
            ctx = _cur_ctx(st)
            p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym
            eq_c1 = _eval_equal!(st, n1.children[1], n2.children[1])
            eq_c2 = _eval_equal!(st, n1.children[2], n2.children[2])
            eq_p1 = _eq_chain!(st.b, _hyp!(st.b, st.trans_idx[A_key]), _hyp!(st.b, st.sym_idx[A_key]), [
                (apply_term(p1_s, n1.witness; context=ctx), n1.children[1].val, n1.proj_eqs[1]),
                (n1.children[1].val, n2.children[1].val, eq_c1),
                (n2.children[1].val, apply_term(p1_s, n2.witness; context=ctx), :sym, n2.proj_eqs[1])
            ])
            eq_p2 = _eq_chain!(st.b, _hyp!(st.b, st.trans_idx[B_key]), _hyp!(st.b, st.sym_idx[B_key]), [
                (apply_term(p2_s, n1.witness; context=ctx), n1.children[2].val, n1.proj_eqs[2]),
                (n1.children[2].val, n2.children[2].val, eq_c2),
                (n2.children[2].val, apply_term(p2_s, n2.witness; context=ctx), :sym, n2.proj_eqs[2])
            ])
            return _op_congruence!(st.b, _hyp!(st.b, st.op_uniq_idx[k]), h_resp, n1.witness, n2.witness, eq_p1, eq_p2)
        elseif op isa TernaryOperation
            ctx = _cur_ctx(st)
            p_syms = op.presentation.proj_syms
            p_eqs = Int[]
            for i in 1:3
                ck = op.presentation.carriers[i].decl.semantic_key
                eq_ci = _eval_equal!(st, n1.children[i], n2.children[i])
                push!(p_eqs, _eq_chain!(st.b, _hyp!(st.b, st.trans_idx[ck]), _hyp!(st.b, st.sym_idx[ck]), [
                    (apply_term(p_syms[i], n1.witness; context=ctx), n1.children[i].val, n1.proj_eqs[i]),
                    (n1.children[i].val, n2.children[i].val, eq_ci),
                    (n2.children[i].val, apply_term(p_syms[i], n2.witness; context=ctx), :sym, n2.proj_eqs[i])
                ]))
            end
            ant = _and_intro!(st.b, p_eqs[1], _and_intro!(st.b, p_eqs[2], p_eqs[3]))
            p_eq_q = _imp_elim!(st.b, _forall_elim!(st.b, _forall_elim!(st.b, _hyp!(st.b, st.op_uniq_idx[k]), n1.witness), n2.witness), ant)
            return _map_resp!(st.b, h_resp, n1.witness, n2.witness, p_eq_q)
        elseif op isa RelationalOperation
            n = length(n1.children)
            if n == 0 || all(i -> n1.children[i].val == n2.children[i].val, 1:n)
                fn_n = _hyp!(st.b, st.op_uniq_idx[k])
                for c in n1.children; fn_n = _forall_elim!(st.b, fn_n, c.val); end
                fn_n = _forall_elim!(st.b, _forall_elim!(st.b, fn_n, n1.val), n2.val)
                return _imp_elim!(st.b, fn_n, _and_intro!(st.b, n1.proj_eqs[1], n2.proj_eqs[1]))
            end
            eqs = Int[_eval_equal!(st, n1.children[i], n2.children[i]) for i in 1:n]
            eq_conj = eqs[1]
            for j in 2:n
                eq_conj = _and_intro!(st.b, eq_conj, eqs[j])
            end
            rn = h_resp
            for c in n1.children; rn = _forall_elim!(st.b, rn, c.val); end
            for c in n2.children; rn = _forall_elim!(st.b, rn, c.val); end
            rn = _forall_elim!(st.b, _forall_elim!(st.b, rn, n1.val), n2.val)
            return _imp_elim!(st.b, rn, _and_intro!(st.b, eq_conj, _and_intro!(st.b, n1.proj_eqs[1], n2.proj_eqs[1])))
        end
    end
    error("Unsupported AlgTerm in _eval_equal!: $(typeof(t))")
end

# Collect witnesses and guard proof nodes for instantiating a law pattern against an _EvalNode
function _collect_law_inst!(st::_CompilerState, pat::AlgTerm, ev::_EvalNode,
        subst_evals::Dict{String, _EvalNode},
        witnesses::Vector{FormalTerm}, guards::Vector{Int},
        close_fns::Vector{Function} = Function[])
    if pat isa AlgVar
        sv = subst_evals[pat.name]
        eq_node = _eval_equal!(st, ev, sv)
        return sv.val, eq_node
    elseif pat isa AlgApp
        op = pat.op
        if op isa NullaryOperation
            push!(witnesses, ev.witness)
            c_key = term_carrier(pat).decl.semantic_key
            return ev.val, _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), ev.val)
        elseif op isa UnaryOperation
            v1, eq1 = _collect_law_inst!(st, pat.args[1], ev.children[1], subst_evals, witnesses, guards, close_fns)
            ctx = _cur_ctx(st)
            res_val = apply_term(op.op_sym, v1; context=ctx)
            eq_res = _map_resp!(st.b, _hyp!(st.b, st.op_resp_idx[operation_key(op)]), ev.children[1].val, v1, eq1)
            return res_val, eq_res
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            v1, eq1 = _collect_law_inst!(st, pat.args[1], ev.children[1], subst_evals, witnesses, guards, close_fns)
            v2, eq2 = _collect_law_inst!(st, pat.args[2], ev.children[2], subst_evals, witnesses, guards, close_fns)
            push!(witnesses, ev.witness)
            ctx = _cur_ctx(st)
            A_key = (op isa BinaryOperation ? op.carrier : op.presentation.left_carrier).decl.semantic_key
            B_key = (op isa BinaryOperation ? op.carrier : op.presentation.right_carrier).decl.semantic_key
            p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym
            g1 = ev.children[1].val == v1 ? ev.proj_eqs[1] :
                _eq_trans!(st.b, _hyp!(st.b, st.trans_idx[A_key]),
                    apply_term(p1_s, ev.witness; context=ctx), ev.children[1].val, v1, ev.proj_eqs[1], eq1)
            g2 = ev.children[2].val == v2 ? ev.proj_eqs[2] :
                _eq_trans!(st.b, _hyp!(st.b, st.trans_idx[B_key]),
                    apply_term(p2_s, ev.witness; context=ctx), ev.children[2].val, v2, ev.proj_eqs[2], eq2)
            push!(guards, _and_intro!(st.b, g1, g2))
            c_key = term_carrier(pat).decl.semantic_key
            return ev.val, _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), ev.val)
        elseif op isa TernaryOperation
            v1, eq1 = _collect_law_inst!(st, pat.args[1], ev.children[1], subst_evals, witnesses, guards, close_fns)
            v2, eq2 = _collect_law_inst!(st, pat.args[2], ev.children[2], subst_evals, witnesses, guards, close_fns)
            v3, eq3 = _collect_law_inst!(st, pat.args[3], ev.children[3], subst_evals, witnesses, guards, close_fns)
            push!(witnesses, ev.witness)
            ctx = _cur_ctx(st)
            p_syms = op.presentation.proj_syms
            gs = Int[]
            for (i, (vi, eqi)) in enumerate([(v1, eq1), (v2, eq2), (v3, eq3)])
                ck = op.presentation.carriers[i].decl.semantic_key
                push!(gs, _eq_trans!(st.b, _hyp!(st.b, st.trans_idx[ck]),
                    apply_term(p_syms[i], ev.witness; context=ctx), ev.children[i].val, vi, ev.proj_eqs[i], eqi))
            end
            push!(guards, _and_intro!(st.b, gs[1], _and_intro!(st.b, gs[2], gs[3])))
            c_key = term_carrier(pat).decl.semantic_key
            return ev.val, _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), ev.val)
        elseif op isa RelationalOperation
            n = length(pat.args)
            vs = FormalTerm[]
            eqs = Int[]
            for i in 1:n
                vi, eqi = _collect_law_inst!(st, pat.args[i], ev.children[i], subst_evals, witnesses, guards, close_fns)
                push!(vs, vi); push!(eqs, eqi)
            end
            if all(i -> ev.children[i].val == vs[i], 1:n)
                push!(witnesses, ev.val)
                push!(guards, ev.proj_eqs[1])
                c_key = term_carrier(pat).decl.semantic_key
                return ev.val, _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), ev.val)
            else
                ok = operation_key(op)
                tot_n = _hyp!(st.b, st.op_ex_idx[ok])
                for vi in vs; tot_n = _forall_elim!(st.b, tot_n, vi); end
                w_new = _fresh_param!(st, "cl_rw")
                push!(st.ctx_mems, membership_formula(w_new, op.signature.output_sort.symbol))
                bh = st.next_hyp + 1; st.next_hyp += 2
                let exn = tot_n, ww = w_new
                    push!(close_fns, body -> _exists_elim!(st.b, exn, ww, body))
                end
                g_new = _hyp!(st.b, bh)
                rn = _hyp!(st.b, st.op_resp_idx[ok])
                for ch in ev.children; rn = _forall_elim!(st.b, rn, ch.val); end
                for vi in vs; rn = _forall_elim!(st.b, rn, vi); end
                rn = _forall_elim!(st.b, _forall_elim!(st.b, rn, ev.val), w_new)
                eq_w = _imp_elim!(st.b, rn, _and_intro!(st.b,
                    _pack_left_and!(st.b, eqs), _and_intro!(st.b, ev.proj_eqs[1], g_new)))
                push!(witnesses, w_new)
                push!(guards, g_new)
                return w_new, eq_w
            end
        end
    end
    error("Unsupported AlgTerm in _collect_law_inst!: $(typeof(pat))")
end

# Apply a ProofStep at the root of ev_from -> ev_to
function _apply_law_root!(st::_CompilerState, step::ProofStep,
        ev_from::_EvalNode, ev_to::_EvalNode,
        env::Dict{String, FormalTerm},
        given_cond_evals::Vector{Tuple{_EvalNode, _EvalNode, Int}})
    law = step.law
    ev_lhs = step.direction === :ltr ? ev_from : ev_to
    ev_rhs = step.direction === :ltr ? ev_to : ev_from

    # Reuse existing _EvalNodes from ev_lhs / ev_rhs for substitution variables
    # to avoid redundant ExistsElim materialization and congruence proofs.
    function _find_existing_eval(pat::AlgTerm, ev::_EvalNode, out::Dict{String, _EvalNode})
        if pat isa AlgVar
            if !haskey(out, pat.name)
                out[pat.name] = ev
            end
        elseif pat isa AlgApp && ev.term isa AlgApp
            for (pa, ec) in zip(pat.args, ev.children)
                _find_existing_eval(pa, ec, out)
            end
        end
    end
    function _term_op_count(t::AlgTerm)::Int
        t isa AlgVar && return 0
        return 1 + sum(_term_op_count, t.args; init=0)
    end
    existing_evals = Dict{String, _EvalNode}()
    if _term_op_count(law.rhs) > _term_op_count(law.lhs)
        _find_existing_eval(law.rhs, ev_rhs, existing_evals)
        _find_existing_eval(law.lhs, ev_lhs, existing_evals)
    else
        _find_existing_eval(law.lhs, ev_lhs, existing_evals)
        _find_existing_eval(law.rhs, ev_rhs, existing_evals)
    end

    # Materialize substitution values (save/restore hypothesis & context scope)
    saved_hyp = st.next_hyp
    saved_ctx_len = length(st.ctx_mems)
    subst_evals = Dict{String, _EvalNode}()
    close_fns = Function[]
    for v in law.variables
        if haskey(existing_evals, v.name)
            subst_evals[v.name] = existing_evals[v.name]
        else
            sv, cfn = _materialize_term!(st, step.substitution[v.name], env)
            subst_evals[v.name] = sv
            push!(close_fns, cfn)
        end
    end

    # Instantiate outer ForAlls (law.variables)
    law_id_key = "$(law.name)::$(declaration_ref(law.evidence))::$(semantic_digest(law.formula))"
    law_node = _hyp!(st.b, st.law_idx[law_id_key])
    for v in law.variables
        law_node = _forall_elim!(st.b, law_node, subst_evals[v.name].val)
    end

    witnesses = FormalTerm[]
    cond_guards = Int[]
    cond_eq_nodes = Int[]

    # Handle law conditions if any
    for (ci, (cl_pat, cr_pat)) in enumerate(law.conditions)
        cidx = step.condition_indices[ci]
        cl_inst = alg_term_substitute(cl_pat, step.substitution)
        cr_inst = alg_term_substitute(cr_pat, step.substitution)
        ev_cl, cfn_l = _materialize_term!(st, cl_inst, env); push!(close_fns, cfn_l)
        ev_cr, cfn_r = _materialize_term!(st, cr_inst, env); push!(close_fns, cfn_r)
        vl, eq_cl_vl = _collect_law_inst!(st, cl_pat, ev_cl, subst_evals, witnesses, cond_guards, close_fns)
        vr, eq_cr_vr = _collect_law_inst!(st, cr_pat, ev_cr, subst_evals, witnesses, cond_guards, close_fns)
        ck = term_carrier(cl_pat).decl.semantic_key
        h_tr = _hyp!(st.b, st.trans_idx[ck]); h_sy = _hyp!(st.b, st.sym_idx[ck])
        if cidx == 0
            # Reflexive condition
            eq_lr = _eval_equal!(st, ev_cl, ev_cr)
            push!(cond_eq_nodes, _eq_chain!(st.b, h_tr, h_sy, [
                (vl, ev_cl.val, :sym, eq_cl_vl),
                (ev_cl.val, ev_cr.val, eq_lr),
                (ev_cr.val, vr, eq_cr_vr)
            ]))
        else
            g_ev_l, g_ev_r, g_eq = given_cond_evals[abs(cidx)]
            if cidx > 0
                eq_l = _eval_equal!(st, ev_cl, g_ev_l)
                eq_r = _eval_equal!(st, g_ev_r, ev_cr)
                push!(cond_eq_nodes, _eq_chain!(st.b, h_tr, h_sy, [
                    (vl, ev_cl.val, :sym, eq_cl_vl),
                    (ev_cl.val, g_ev_l.val, eq_l),
                    (g_ev_l.val, g_ev_r.val, g_eq),
                    (g_ev_r.val, ev_cr.val, eq_r),
                    (ev_cr.val, vr, eq_cr_vr)
                ]))
            else
                eq_l = _eval_equal!(st, ev_cl, g_ev_r)
                eq_r = _eval_equal!(st, g_ev_l, ev_cr)
                push!(cond_eq_nodes, _eq_chain!(st.b, h_tr, h_sy, [
                    (vl, ev_cl.val, :sym, eq_cl_vl),
                    (ev_cl.val, g_ev_r.val, eq_l),
                    (g_ev_r.val, g_ev_l.val, :sym, g_eq),
                    (g_ev_l.val, ev_cr.val, eq_r),
                    (ev_cr.val, vr, eq_cr_vr)
                ]))
            end
        end
    end

    lhs_guards = Int[]
    rhs_guards = Int[]
    vl_lhs, eq_lhs_vl = _collect_law_inst!(st, law.lhs, ev_lhs, subst_evals, witnesses, lhs_guards, close_fns)
    vr_rhs, eq_rhs_vr = _collect_law_inst!(st, law.rhs, ev_rhs, subst_evals, witnesses, rhs_guards, close_fns)

    # Instantiate all inner ForAlls (witnesses)
    for w in witnesses
        law_node = _forall_elim!(st.b, law_node, w)
    end

    all_ants = vcat(cond_guards, cond_eq_nodes, lhs_guards, rhs_guards)
    eq_vl_vr = if isempty(all_ants)
        law_node
    else
        _imp_elim!(st.b, law_node, _pack_left_and!(st.b, all_ants))
    end

    # Connect ev_lhs.val = vl_lhs = vr_rhs = ev_rhs.val
    c_key = term_carrier(law.lhs).decl.semantic_key
    h_tr = _hyp!(st.b, st.trans_idx[c_key]); h_sy = _hyp!(st.b, st.sym_idx[c_key])
    eq_lhs_rhs = _eq_chain!(st.b, h_tr, h_sy, [
        (ev_lhs.val, vl_lhs, eq_lhs_vl),
        (vl_lhs, vr_rhs, eq_vl_vr),
        (vr_rhs, ev_rhs.val, :sym, eq_rhs_vr)
    ])

    final_eq = step.direction === :ltr ? eq_lhs_rhs : _eq_sym!(st.b, h_sy, ev_lhs.val, ev_rhs.val, eq_lhs_rhs)

    # Close all ExistsElim scopes from materialization and restore hypothesis counter
    res = final_eq
    for i in length(close_fns):-1:1
        res = close_fns[i](res)
    end
    st.next_hyp = saved_hyp
    resize!(st.ctx_mems, saved_ctx_len)
    return res
end

# Compile a single ProofStep at arbitrary path
function _compile_step!(st::_CompilerState, step::ProofStep, path::Vector{Int},
        ev_from::_EvalNode, ev_to::_EvalNode,
        env::Dict{String, FormalTerm},
        given_cond_evals::Vector{Tuple{_EvalNode, _EvalNode, Int}})
    if isempty(path)
        return _apply_law_root!(st, step, ev_from, ev_to, env, given_cond_evals)
    end
    idx = path[1]
    rest = path[2:end]
    op = ev_from.term.op
    k = operation_key(op)
    h_resp = _hyp!(st.b, st.op_resp_idx[k])

    if op isa UnaryOperation
        eq1 = _compile_step!(st, step, rest, ev_from.children[1], ev_to.children[1], env, given_cond_evals)
        return _map_resp!(st.b, h_resp, ev_from.children[1].val, ev_to.children[1].val, eq1)
    elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
        eq_c1 = idx == 1 ?
            _compile_step!(st, step, rest, ev_from.children[1], ev_to.children[1], env, given_cond_evals) :
            _eval_equal!(st, ev_from.children[1], ev_to.children[1])
        eq_c2 = idx == 2 ?
            _compile_step!(st, step, rest, ev_from.children[2], ev_to.children[2], env, given_cond_evals) :
            _eval_equal!(st, ev_from.children[2], ev_to.children[2])
        A_key = (op isa BinaryOperation ? op.carrier : op.presentation.left_carrier).decl.semantic_key
        B_key = (op isa BinaryOperation ? op.carrier : op.presentation.right_carrier).decl.semantic_key
        ctx = _cur_ctx(st)
        p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym
        eq_p1 = _eq_chain!(st.b, _hyp!(st.b, st.trans_idx[A_key]), _hyp!(st.b, st.sym_idx[A_key]), [
            (apply_term(p1_s, ev_from.witness; context=ctx), ev_from.children[1].val, ev_from.proj_eqs[1]),
            (ev_from.children[1].val, ev_to.children[1].val, eq_c1),
            (ev_to.children[1].val, apply_term(p1_s, ev_to.witness; context=ctx), :sym, ev_to.proj_eqs[1])
        ])
        eq_p2 = _eq_chain!(st.b, _hyp!(st.b, st.trans_idx[B_key]), _hyp!(st.b, st.sym_idx[B_key]), [
            (apply_term(p2_s, ev_from.witness; context=ctx), ev_from.children[2].val, ev_from.proj_eqs[2]),
            (ev_from.children[2].val, ev_to.children[2].val, eq_c2),
            (ev_to.children[2].val, apply_term(p2_s, ev_to.witness; context=ctx), :sym, ev_to.proj_eqs[2])
        ])
        return _op_congruence!(st.b, _hyp!(st.b, st.op_uniq_idx[k]), h_resp, ev_from.witness, ev_to.witness, eq_p1, eq_p2)
    elseif op isa TernaryOperation
        ctx = _cur_ctx(st)
        p_syms = op.presentation.proj_syms
        p_eqs = Int[]
        for i in 1:3
            ck = op.presentation.carriers[i].decl.semantic_key
            eq_ci = i == idx ?
                _compile_step!(st, step, rest, ev_from.children[i], ev_to.children[i], env, given_cond_evals) :
                _eval_equal!(st, ev_from.children[i], ev_to.children[i])
            push!(p_eqs, _eq_chain!(st.b, _hyp!(st.b, st.trans_idx[ck]), _hyp!(st.b, st.sym_idx[ck]), [
                (apply_term(p_syms[i], ev_from.witness; context=ctx), ev_from.children[i].val, ev_from.proj_eqs[i]),
                (ev_from.children[i].val, ev_to.children[i].val, eq_ci),
                (ev_to.children[i].val, apply_term(p_syms[i], ev_to.witness; context=ctx), :sym, ev_to.proj_eqs[i])
            ]))
        end
        ant = _and_intro!(st.b, p_eqs[1], _and_intro!(st.b, p_eqs[2], p_eqs[3]))
        p_eq_q = _imp_elim!(st.b, _forall_elim!(st.b, _forall_elim!(st.b, _hyp!(st.b, st.op_uniq_idx[k]), ev_from.witness), ev_to.witness), ant)
        return _map_resp!(st.b, h_resp, ev_from.witness, ev_to.witness, p_eq_q)
    elseif op isa RelationalOperation
        n = length(ev_from.children)
        c_eqs = Int[
            i == idx ?
                _compile_step!(st, step, rest, ev_from.children[i], ev_to.children[i], env, given_cond_evals) :
                _eval_equal!(st, ev_from.children[i], ev_to.children[i])
            for i in 1:n
        ]
        rn = _hyp!(st.b, st.op_resp_idx[k])
        for ch in ev_from.children; rn = _forall_elim!(st.b, rn, ch.val); end
        for ch in ev_to.children; rn = _forall_elim!(st.b, rn, ch.val); end
        rn = _forall_elim!(st.b, _forall_elim!(st.b, rn, ev_from.val), ev_to.val)
        return _imp_elim!(st.b, rn, _and_intro!(st.b, _pack_left_and!(st.b, c_eqs), _and_intro!(st.b, ev_from.proj_eqs[1], ev_to.proj_eqs[1])))
    end
    error("Unsupported operation in _compile_step!: $(typeof(op))")
end

"""
    compile_equational_proof(spec::GenerativeTheorySpec, trace::EquationalProofTrace;
        key, name) -> (TheorySnapshot, Theorem)

Compile a generic `EquationalProofTrace` into a real `SetSemantics.ProofCertificate`,
verify it with `SetSemantics.checked_proof`, and admit the resulting `KernelChecked`
`Theorem` into `spec.theory`.
"""
function compile_equational_proof(spec::GenerativeTheorySpec, trace::EquationalProofTrace;
        key::String = "gen0.thm.$(hash((alg_term_string(trace.lhs), alg_term_string(trace.rhs))))",
        name::String = "GEN0 proved $(alg_term_string(trace.lhs)) = $(alg_term_string(trace.rhs))")
    trace.status === :proved ||
        throw(ArgumentError("Cannot compile non-proved trace (status = :$(trace.status))"))
    trace.theory_digest == string(theory_digest(spec.theory)) ||
        throw(ArgumentError("ProofTrace theory_digest does not match GenerativeTheorySpec.theory"))

    theory = spec.theory
    target = elaborate_conditional_term_equation(trace.conditions, trace.lhs, trace.rhs)

    # Collect all carriers, operations, and laws needed for premises
    cars = AlgebraicCarrier[]; seen_c = Set{String}()
    ops = UniversalOperation[]; seen_o = Set{String}()
    laws = EquationalLaw[]; seen_l = Set{String}()

    function scan_term!(t::AlgTerm)
        _collect_term_carriers!(cars, seen_c, t)
        _collect_term_ops!(ops, seen_o, t)
    end
    scan_term!(trace.lhs); scan_term!(trace.rhs)
    for (cl, cr) in trace.conditions
        scan_term!(cl); scan_term!(cr)
    end
    # GEN1-E2: Key laws by exact identity (name + evidence ref + formula digest) and verify membership in spec.laws
    _law_id(l::EquationalLaw) = "$(l.name)::$(declaration_ref(l.evidence))::$(semantic_digest(l.formula))"
    allowed_law_ids = Set{String}(_law_id(l) for l in spec.laws)
    for step in trace.steps
        scan_term!(step.from_term); scan_term!(step.to_term)
        scan_term!(step.law.lhs); scan_term!(step.law.rhs)
        for (cl, cr) in step.law.conditions
            scan_term!(cl); scan_term!(cr)
        end
        for v in values(step.substitution)
            scan_term!(v)
        end
        lid = _law_id(step.law)
        lid in allowed_law_ids ||
            throw(ArgumentError("Law '$(step.law.name)' (identity $lid) is not in the authorized GenerativeTheorySpec.laws"))
        if !(lid in seen_l)
            _verify_evidence(theory, step.law.evidence, step.law.formula, "compile_equational_proof law '$(step.law.name)'")
            push!(seen_l, lid)
            push!(laws, step.law)
        end
    end

    # Build premises table
    prems = Any[]
    refl_idx = Dict{String, Int}(); sym_idx = Dict{String, Int}(); trans_idx = Dict{String, Int}()
    for c in cars
        _verify_carrier_in_theory(theory, c, "compile_equational_proof carrier")
        k = c.decl.semantic_key
        push!(prems, AdmissionAssumptionPremise(c.refl_ref)); refl_idx[k] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.sym_ref)); sym_idx[k] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.trans_ref)); trans_idx[k] = length(prems)
    end
    op_resp_idx = Dict{String, Int}(); op_ex_idx = Dict{String, Int}(); op_uniq_idx = Dict{String, Int}()
    for op in ops
        k = operation_key(op)
        if op isa RelationalOperation
            push!(prems, _premise_for(op.respectfulness)); op_resp_idx[k] = length(prems)
            push!(prems, _premise_for(op.totality)); op_ex_idx[k] = length(prems)
            push!(prems, _premise_for(op.functionality)); op_uniq_idx[k] = length(prems)
        else
            push!(prems, AdmissionAssumptionPremise(op.op_resp_ref)); op_resp_idx[k] = length(prems)
            if op isa BinaryOperation || op isa HeterogeneousBinaryOperation || op isa TernaryOperation
                push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists))); op_ex_idx[k] = length(prems)
                push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique))); op_uniq_idx[k] = length(prems)
            elseif op isa NullaryOperation
                push!(prems, _premise_for(op.singleton.nonempty)); op_ex_idx[k] = length(prems)
                push!(prems, _premise_for(op.singleton.unique)); op_uniq_idx[k] = length(prems)
            end
        end
    end
    law_idx = Dict{String, Int}()
    for l in laws
        push!(prems, _premise_for(l.evidence))
        law_idx[_law_id(l)] = length(prems)
    end

    st = _CompilerState(_CertBuilder(), length(prems) + 1, 0, FormalFormula[],
        refl_idx, sym_idx, trans_idx, op_resp_idx, op_ex_idx, op_uniq_idx, law_idx)

    # 1. Introduce all free variables of target
    vars = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    for (cl, cr) in trace.conditions
        _collect_vars!(vars, seen_v, cl); _collect_vars!(vars, seen_v, cr)
    end
    _collect_vars!(vars, seen_v, trace.lhs); _collect_vars!(vars, seen_v, trace.rhs)

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    env = Dict{String, FormalTerm}()
    cur_f = target
    for v in vars
        p = _fresh_param!(st, "gv_$(v.name)")
        push!(fa_stack, (cur_f, p))
        push!(st.ctx_mems, membership_formula(p, v.carrier.symbol))
        env[v.name] = p
        st.next_hyp += 1
        cur_f = substitute_bound(cur_f.body, p)
    end

    # 2. Introduce all product/singleton witnesses of conditions, lhs, rhs (matching elaborate_conditional_term_equation order)
    # Track placeholder guard slots so we can fill in proj_eqs after ImplicationIntro!
    guard_count = Ref(0)
    function intro_term_witnesses!(t::AlgTerm)
        if t isa AlgVar
            return (_EvalNode(t, env[t.name], nothing, Int[], _EvalNode[]), nothing)
        elseif t isa AlgApp
            op = t.op
            if op isa NullaryOperation
                tw = _fresh_param!(st, "gw_t")
                push!(fa_stack, (cur_f, tw))
                push!(st.ctx_mems, membership_formula(tw, op.singleton.carrier.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, tw)
                val = apply_term(op.op_sym, tw; context=_cur_ctx(st))
                return (_EvalNode(t, val, tw, Int[], _EvalNode[]), nothing)
            elseif op isa UnaryOperation
                c1, _ = intro_term_witnesses!(t.args[1])
                val = apply_term(op.op_sym, c1.val; context=_cur_ctx(st))
                return (_EvalNode(t, val, nothing, Int[], _EvalNode[c1]), nothing)
            elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
                c1, _ = intro_term_witnesses!(t.args[1])
                c2, _ = intro_term_witnesses!(t.args[2])
                pw = _fresh_param!(st, "gw_p")
                push!(fa_stack, (cur_f, pw))
                push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, pw)
                guard_count[] += 1
                g_slot = guard_count[]
                val = apply_term(op.op_sym, pw; context=_cur_ctx(st))
                return (_EvalNode(t, val, pw, Int[g_slot], _EvalNode[c1, c2]), g_slot)
            elseif op isa TernaryOperation
                c1, _ = intro_term_witnesses!(t.args[1])
                c2, _ = intro_term_witnesses!(t.args[2])
                c3, _ = intro_term_witnesses!(t.args[3])
                pw = _fresh_param!(st, "gw_p")
                push!(fa_stack, (cur_f, pw))
                push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, pw)
                guard_count[] += 1
                g_slot = guard_count[]
                val = apply_term(op.op_sym, pw; context=_cur_ctx(st))
                return (_EvalNode(t, val, pw, Int[g_slot], _EvalNode[c1, c2, c3]), g_slot)
            elseif op isa RelationalOperation
                children = _EvalNode[]
                for a in t.args
                    ci, _ = intro_term_witnesses!(a)
                    push!(children, ci)
                end
                yw = _fresh_param!(st, "gw_ry")
                push!(fa_stack, (cur_f, yw))
                push!(st.ctx_mems, membership_formula(yw, op.signature.output_sort.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, yw)
                guard_count[] += 1
                g_slot = guard_count[]
                return (_EvalNode(t, yw, yw, Int[g_slot], children), g_slot)
            end
        end
        error("Unsupported AlgTerm in intro_term_witnesses!: $(typeof(t))")
    end

    cond_raw = Tuple{_EvalNode, _EvalNode}[]
    for (cl, cr) in trace.conditions
        ev_cl, _ = intro_term_witnesses!(cl)
        ev_cr, _ = intro_term_witnesses!(cr)
        push!(cond_raw, (ev_cl, ev_cr))
    end
    n_cond_guards = guard_count[]
    n_cond_eqs = length(trace.conditions)

    ev_lhs_raw, _ = intro_term_witnesses!(trace.lhs)
    ev_rhs_raw, _ = intro_term_witnesses!(trace.rhs)
    n_total_ants = guard_count[] + n_cond_eqs

    # 3. Introduce ImplicationIntro if n_total_ants > 0
    has_imp = n_total_ants > 0
    imp_ant_formula = has_imp ? cur_f.antecedent : nothing
    ant_nodes = Int[]
    if has_imp
        ant_hyp = st.next_hyp
        st.next_hyp += 1
        ant_nodes = _unpack_left_and!(st.b, _hyp!(st.b, ant_hyp), n_total_ants)
    end

    # Map guard slots to actual projection equality nodes
    # Order in elaborate_conditional_term_equation:
    #   [cond_guards (1..n_cond_guards), cond_eqs (1..n_cond_eqs), lhs_guards, rhs_guards]
    function resolve_guard_node(slot::Int)
        if slot <= n_cond_guards
            return ant_nodes[slot]
        else
            return ant_nodes[slot + n_cond_eqs]
        end
    end

    function resolve_eval_node(n::_EvalNode)
        new_children = _EvalNode[resolve_eval_node(c) for c in n.children]
        if isempty(n.proj_eqs)
            return _EvalNode(n.term, n.val, n.witness, Int[], new_children)
        end
        g_node = resolve_guard_node(n.proj_eqs[1])
        if n.term.op isa TernaryOperation
            e1 = _and_l!(st.b, g_node)
            e23 = _and_r!(st.b, g_node)
            return _EvalNode(n.term, n.val, n.witness, Int[e1, _and_l!(st.b, e23), _and_r!(st.b, e23)], new_children)
        elseif n.term.op isa RelationalOperation
            return _EvalNode(n.term, n.val, n.witness, Int[g_node], new_children)
        else
            return _EvalNode(n.term, n.val, n.witness, Int[_and_l!(st.b, g_node), _and_r!(st.b, g_node)], new_children)
        end
    end

    given_cond_evals = Tuple{_EvalNode, _EvalNode, Int}[]
    for (i, (ev_cl, ev_cr)) in enumerate(cond_raw)
        push!(given_cond_evals, (resolve_eval_node(ev_cl), resolve_eval_node(ev_cr), ant_nodes[n_cond_guards + i]))
    end
    ev_lhs = resolve_eval_node(ev_lhs_raw)
    ev_rhs = resolve_eval_node(ev_rhs_raw)

    # 4. Compile the step chain ev_lhs -> ... -> ev_rhs
    c_key = term_carrier(trace.lhs).decl.semantic_key
    h_tr = _hyp!(st.b, st.trans_idx[c_key]); h_sy = _hyp!(st.b, st.sym_idx[c_key])

    chain_close_fns = Function[]
    root_eq = if isempty(trace.steps)
        _eval_equal!(st, ev_lhs, ev_rhs)
    else
        # Materialize intermediate terms t_1 .. t_{m-1}, reusing subterm evaluations
        reuse_map = Dict{String, _EvalNode}()
        function _register_reuse!(n::_EvalNode)
            for c in n.children; _register_reuse!(c); end
            ts = _canon_term_key(n.term)
            if !haskey(reuse_map, ts)
                reuse_map[ts] = n
            end
        end
        _register_reuse!(ev_lhs)
        _register_reuse!(ev_rhs)
        evals = _EvalNode[ev_lhs]
        for i in 1:(length(trace.steps) - 1)
            ev_mid, cfn = _materialize_term!(st, trace.steps[i].to_term, env; reuse=reuse_map)
            _register_reuse!(ev_mid)
            push!(evals, ev_mid)
            push!(chain_close_fns, cfn)
        end
        push!(evals, ev_rhs)

        eq_steps = Any[]
        for (i, step) in enumerate(trace.steps)
            step_eq = _compile_step!(st, step, step.path, evals[i], evals[i + 1], env, given_cond_evals)
            push!(eq_steps, (evals[i].val, evals[i + 1].val, step_eq))
        end
        _eq_chain!(st.b, h_tr, h_sy, eq_steps)
    end

    # 5. Close all ExistsElim, ImplicationIntro, and ForAllIntro scopes
    body = root_eq
    for i in length(chain_close_fns):-1:1
        body = chain_close_fns[i](body)
    end
    if has_imp
        body = _imp_intro!(st.b, imp_ant_formula, body)
    end
    for i in length(fa_stack):-1:1
        f_fa, p_fa = fa_stack[i]
        body = _forall_intro!(st.b, f_fa, p_fa, body)
    end

    cert = _prune_certificate(st.b, body)
    checked = checked_proof(theory, target, Tuple(prems), cert)
    return declare_theorem(theory, key, name, target, checked)
end

function _prune_certificate(b::_CertBuilder, root::Int)
    nodes = b.nodes
    old_to_new = Dict{Int, Int}()
    pruned = Any[]

    function visit(idx::Int)::Int
        haskey(old_to_new, idx) && return old_to_new[idx]
        n = nodes[idx]
        new_n = if n isa HypothesisNode
            n
        elseif n isa AndIntroNode
            AndIntroNode(visit(n.left), visit(n.right))
        elseif n isa AndElimLeftNode
            AndElimLeftNode(visit(n.child))
        elseif n isa AndElimRightNode
            AndElimRightNode(visit(n.child))
        elseif n isa ImplicationIntroNode
            ImplicationIntroNode(n.antecedent, visit(n.child))
        elseif n isa ImplicationElimNode
            ImplicationElimNode(visit(n.implication), visit(n.argument))
        elseif n isa ForAllIntroNode
            ForAllIntroNode(n.target, n.eigenvariable, visit(n.child))
        elseif n isa ForAllElimNode
            ForAllElimNode(visit(n.child), n.argument)
        elseif n isa ExistsIntroNode
            ExistsIntroNode(n.target, n.witness, visit(n.child))
        elseif n isa ExistsElimNode
            ExistsElimNode(visit(n.existential), n.eigenvariable, visit(n.branch))
        else
            error("Unsupported proof node in _prune_certificate: $(typeof(n))")
        end
        push!(pruned, new_n)
        new_idx = length(pruned)
        old_to_new[idx] = new_idx
        return new_idx
    end

    new_root = visit(root)
    return ProofCertificate(Tuple(pruned), new_root)
end

# ---------------------------------------------------------------------------
# GEN1-D: Compositional Equational Theorem Chaining & Automatic Lemma Decomposition
# ---------------------------------------------------------------------------

function _collect_eval_wg!(ev::_EvalNode, witnesses::Vector{FormalTerm}, guards::Vector{Int}, b::_CertBuilder)
    t = ev.term
    if t isa AlgVar
        return nothing
    elseif t isa AlgApp
        op = t.op
        if op isa NullaryOperation
            push!(witnesses, ev.witness)
        elseif op isa UnaryOperation
            _collect_eval_wg!(ev.children[1], witnesses, guards, b)
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            _collect_eval_wg!(ev.children[1], witnesses, guards, b)
            _collect_eval_wg!(ev.children[2], witnesses, guards, b)
            push!(witnesses, ev.witness)
            push!(guards, _and_intro!(b, ev.proj_eqs[1], ev.proj_eqs[2]))
        elseif op isa TernaryOperation
            _collect_eval_wg!(ev.children[1], witnesses, guards, b)
            _collect_eval_wg!(ev.children[2], witnesses, guards, b)
            _collect_eval_wg!(ev.children[3], witnesses, guards, b)
            push!(witnesses, ev.witness)
            push!(guards, _and_intro!(b, ev.proj_eqs[1], _and_intro!(b, ev.proj_eqs[2], ev.proj_eqs[3])))
        elseif op isa RelationalOperation
            for c in ev.children
                _collect_eval_wg!(c, witnesses, guards, b)
            end
            push!(witnesses, ev.witness)
            push!(guards, ev.proj_eqs[1])
        end
    end
    return nothing
end

"""
    compose_equational_theorems(theory::TheorySnapshot, t0::AlgTerm, t1::AlgTerm, t2::AlgTerm,
        thm1::Theorem, thm2::Theorem; conditions=Pair{AlgTerm,AlgTerm}[], key, name)
        -> (TheorySnapshot, Theorem)

GEN1-D1: True compositional equational chaining.
Given `KernelChecked` theorems `thm1 : (conds => t0 = t1)` and `thm2 : (conds => t1 = t2)`
admitted in `theory`, produces a `KernelChecked` theorem `conds => t0 = t2` by referencing
`TheoremPremise(thm1)` and `TheoremPremise(thm2)` directly, without re-proving or re-expanding
their internal proofs.
"""
function compose_equational_theorems(theory::TheorySnapshot,
        t0::AlgTerm, t1::AlgTerm, t2::AlgTerm,
        thm1::Theorem, thm2::Theorem;
        conditions::AbstractVector{<:Pair{<:AlgTerm, <:AlgTerm}} = Pair{AlgTerm, AlgTerm}[],
        key::String = "gen1.compose.$(hash((alg_term_string(t0), alg_term_string(t2))))",
        name::String = "Composed $(alg_term_string(t0)) = $(alg_term_string(t2))")
    conds = Pair{AlgTerm, AlgTerm}[cl => cr for (cl, cr) in conditions]
    f1 = elaborate_conditional_term_equation(conds, t0, t1)
    f2 = elaborate_conditional_term_equation(conds, t1, t2)
    _verify_evidence(theory, thm1, f1, "compose_equational_theorems thm1")
    _verify_evidence(theory, thm2, f2, "compose_equational_theorems thm2")

    target = elaborate_conditional_term_equation(conds, t0, t2)

    # Check that all free variables of t1 appear in target (conds, t0, t2)
    vars = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    for (cl, cr) in conds
        _collect_vars!(vars, seen_v, cl); _collect_vars!(vars, seen_v, cr)
    end
    _collect_vars!(vars, seen_v, t0); _collect_vars!(vars, seen_v, t2)
    for v in alg_term_vars(t1)
        haskey(seen_v, v.name) ||
            throw(ArgumentError("Intermediate term t1 contains variable '$(v.name)' not present in target (t0, t2, conditions)"))
    end

    # Minimal premises: trans for output carrier, pair_exists/singleton.nonempty for ops in t1, and TheoremPremise(thm1, thm2)
    out_car = term_carrier(t0)
    _verify_carrier_in_theory(theory, out_car, "compose_equational_theorems output carrier")
    prems = Any[]
    trans_idx = Dict{String, Int}()
    push!(prems, AdmissionAssumptionPremise(out_car.trans_ref))
    trans_idx[out_car.decl.semantic_key] = length(prems)

    ops_mid = _collect_term_ops!(UniversalOperation[], Set{String}(), t1)
    op_ex_idx = Dict{String, Int}()
    for op in ops_mid
        k = operation_key(op)
        if op isa BinaryOperation || op isa HeterogeneousBinaryOperation || op isa TernaryOperation
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)))
            op_ex_idx[k] = length(prems)
        elseif op isa NullaryOperation
            push!(prems, _premise_for(op.singleton.nonempty))
            op_ex_idx[k] = length(prems)
        elseif op isa RelationalOperation
            push!(prems, _premise_for(op.totality))
            op_ex_idx[k] = length(prems)
        end
    end

    push!(prems, TheoremPremise(declaration_ref(thm1))); thm1_idx = length(prems)
    push!(prems, TheoremPremise(declaration_ref(thm2))); thm2_idx = length(prems)

    st = _CompilerState(_CertBuilder(), length(prems) + 1, 0, FormalFormula[],
        Dict{String, Int}(), Dict{String, Int}(), trans_idx,
        Dict{String, Int}(), op_ex_idx, Dict{String, Int}(), Dict{String, Int}())

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    env = Dict{String, FormalTerm}()
    cur_f = target
    for v in vars
        p = _fresh_param!(st, "cv_$(v.name)")
        push!(fa_stack, (cur_f, p))
        push!(st.ctx_mems, membership_formula(p, v.carrier.symbol))
        env[v.name] = p
        st.next_hyp += 1
        cur_f = substitute_bound(cur_f.body, p)
    end

    guard_count = Ref(0)
    function intro_w!(t::AlgTerm)
        if t isa AlgVar
            return (_EvalNode(t, env[t.name], nothing, Int[], _EvalNode[]), nothing)
        elseif t isa AlgApp
            op = t.op
            if op isa NullaryOperation
                tw = _fresh_param!(st, "cw_t")
                push!(fa_stack, (cur_f, tw))
                push!(st.ctx_mems, membership_formula(tw, op.singleton.carrier.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, tw)
                val = apply_term(op.op_sym, tw; context=_cur_ctx(st))
                return (_EvalNode(t, val, tw, Int[], _EvalNode[]), nothing)
            elseif op isa UnaryOperation
                c1, _ = intro_w!(t.args[1])
                val = apply_term(op.op_sym, c1.val; context=_cur_ctx(st))
                return (_EvalNode(t, val, nothing, Int[], _EvalNode[c1]), nothing)
            elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
                c1, _ = intro_w!(t.args[1]); c2, _ = intro_w!(t.args[2])
                pw = _fresh_param!(st, "cw_p")
                push!(fa_stack, (cur_f, pw))
                push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, pw)
                guard_count[] += 1; g_slot = guard_count[]
                val = apply_term(op.op_sym, pw; context=_cur_ctx(st))
                return (_EvalNode(t, val, pw, Int[g_slot], _EvalNode[c1, c2]), g_slot)
            elseif op isa TernaryOperation
                c1, _ = intro_w!(t.args[1]); c2, _ = intro_w!(t.args[2]); c3, _ = intro_w!(t.args[3])
                pw = _fresh_param!(st, "cw_p")
                push!(fa_stack, (cur_f, pw))
                push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, pw)
                guard_count[] += 1; g_slot = guard_count[]
                val = apply_term(op.op_sym, pw; context=_cur_ctx(st))
                return (_EvalNode(t, val, pw, Int[g_slot], _EvalNode[c1, c2, c3]), g_slot)
            elseif op isa RelationalOperation
                children = _EvalNode[]
                for a in t.args
                    ci, _ = intro_w!(a)
                    push!(children, ci)
                end
                yw = _fresh_param!(st, "gw_ry")
                push!(fa_stack, (cur_f, yw))
                push!(st.ctx_mems, membership_formula(yw, op.signature.output_sort.symbol))
                st.next_hyp += 1
                cur_f = substitute_bound(cur_f.body, yw)
                guard_count[] += 1
                g_slot = guard_count[]
                return (_EvalNode(t, yw, yw, Int[g_slot], children), g_slot)
            end
        end
        error("Unsupported AlgTerm in compose_equational_theorems: $(typeof(t))")
    end

    cond_raw = Tuple{_EvalNode, _EvalNode}[]
    for (cl, cr) in conds
        ev_cl, _ = intro_w!(cl); ev_cr, _ = intro_w!(cr)
        push!(cond_raw, (ev_cl, ev_cr))
    end
    n_cond_guards = guard_count[]
    n_cond_eqs = length(conds)

    ev_lhs_raw, _ = intro_w!(t0)
    ev_rhs_raw, _ = intro_w!(t2)
    n_total_ants = guard_count[] + n_cond_eqs

    has_imp = n_total_ants > 0
    imp_ant_formula = has_imp ? cur_f.antecedent : nothing
    ant_nodes = Int[]
    if has_imp
        ant_hyp = st.next_hyp; st.next_hyp += 1
        ant_nodes = _unpack_left_and!(st.b, _hyp!(st.b, ant_hyp), n_total_ants)
    end

    resolve_guard(slot::Int) = slot <= n_cond_guards ? ant_nodes[slot] : ant_nodes[slot + n_cond_eqs]
    function resolve_ev(n::_EvalNode)
        nc = _EvalNode[resolve_ev(c) for c in n.children]
        isempty(n.proj_eqs) && return _EvalNode(n.term, n.val, n.witness, Int[], nc)
        gn = resolve_guard(n.proj_eqs[1])
        if n.term.op isa TernaryOperation
            e1 = _and_l!(st.b, gn); e23 = _and_r!(st.b, gn)
            return _EvalNode(n.term, n.val, n.witness, Int[e1, _and_l!(st.b, e23), _and_r!(st.b, e23)], nc)
        elseif n.term.op isa RelationalOperation
            return _EvalNode(n.term, n.val, n.witness, Int[gn], nc)
        else
            return _EvalNode(n.term, n.val, n.witness, Int[_and_l!(st.b, gn), _and_r!(st.b, gn)], nc)
        end
    end

    cond_evals = Tuple{_EvalNode, _EvalNode, Int}[]
    for (i, (ev_cl, ev_cr)) in enumerate(cond_raw)
        push!(cond_evals, (resolve_ev(ev_cl), resolve_ev(ev_cr), ant_nodes[n_cond_guards + i]))
    end
    ev_lhs = resolve_ev(ev_lhs_raw)
    ev_rhs = resolve_ev(ev_rhs_raw)

    # Materialize intermediate term t1 once, reusing any subterms already in ev_lhs / ev_rhs
    reuse_cache = Dict{String, _EvalNode}()
    _index_eval_nodes!(reuse_cache, ev_lhs)
    _index_eval_nodes!(reuse_cache, ev_rhs)
    ev_mid, cfn_mid = _materialize_term!(st, t1, env; reuse=reuse_cache)

    function inst_thm(thm_hyp_idx::Int, ta::AlgTerm, tb::AlgTerm, eva::_EvalNode, evb::_EvalNode)
        tvars = AlgVar[]; tseen = Dict{String, AlgebraicCarrier}()
        for (cl, cr) in conds
            _collect_vars!(tvars, tseen, cl); _collect_vars!(tvars, tseen, cr)
        end
        _collect_vars!(tvars, tseen, ta); _collect_vars!(tvars, tseen, tb)
        node = _hyp!(st.b, thm_hyp_idx)
        for v in tvars
            node = _forall_elim!(st.b, node, env[v.name])
        end
        ws = FormalTerm[]
        c_guards = Int[]
        c_eqs = Int[]
        for (ev_cl, ev_cr, ceq_n) in cond_evals
            _collect_eval_wg!(ev_cl, ws, c_guards, st.b)
            _collect_eval_wg!(ev_cr, ws, c_guards, st.b)
            push!(c_eqs, ceq_n)
        end
        ga = Int[]; gb = Int[]
        _collect_eval_wg!(eva, ws, ga, st.b)
        _collect_eval_wg!(evb, ws, gb, st.b)
        for w in ws
            node = _forall_elim!(st.b, node, w)
        end
        all_a = vcat(c_guards, c_eqs, ga, gb)
        return isempty(all_a) ? node : _imp_elim!(st.b, node, _pack_left_and!(st.b, all_a))
    end

    eq_01 = inst_thm(thm1_idx, t0, t1, ev_lhs, ev_mid)
    eq_12 = inst_thm(thm2_idx, t1, t2, ev_mid, ev_rhs)
    h_tr = _hyp!(st.b, trans_idx[out_car.decl.semantic_key])
    eq_02 = _eq_trans!(st.b, h_tr, ev_lhs.val, ev_mid.val, ev_rhs.val, eq_01, eq_12)

    body = cfn_mid(eq_02)
    if has_imp
        body = _imp_intro!(st.b, imp_ant_formula, body)
    end
    for i in length(fa_stack):-1:1
        f_fa, p_fa = fa_stack[i]
        body = _forall_intro!(st.b, f_fa, p_fa, body)
    end

    cert = _prune_certificate(st.b, body)
    checked = checked_proof(theory, target, Tuple(prems), cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    compile_equational_proof_compositional(spec::GenerativeTheorySpec, trace::EquationalProofTrace;
        key, name, lemma_prefix) -> (TheorySnapshot, Theorem)

GEN1-D2 (Route B): Compositional compilation with automatic lemma decomposition.
For 0- or 1-step traces, compiles directly via `compile_equational_proof`.
For multi-step traces `t_0 = t_1 = ... = t_m`, compiles each single step as a
`KernelChecked` local lemma `L_i : E(t_{i-1}, t_i)` admitted into the `TheorySnapshot`,
and composes them pairwise via `compose_equational_theorems` (`TheoremPremise`) to
obtain a `KernelChecked` `Theorem` for the original full goal `E(t_0, t_m)`.
"""
function _validate_trace_integrity(trace::EquationalProofTrace)
    trace.status === :proved ||
        throw(ArgumentError("Cannot compile non-proved trace (status = :$(trace.status))"))
    if isempty(trace.steps)
        alg_term_equal(trace.lhs, trace.rhs) ||
            throw(ArgumentError("Empty trace has mismatched lhs ($(alg_term_string(trace.lhs))) and rhs ($(alg_term_string(trace.rhs)))"))
        return nothing
    end
    alg_term_equal(trace.steps[1].from_term, trace.lhs) ||
        throw(ArgumentError("Trace step 1 from_term ($(alg_term_string(trace.steps[1].from_term))) does not match trace.lhs ($(alg_term_string(trace.lhs)))"))
    for i in 2:length(trace.steps)
        prev_to = trace.steps[i-1].to_term
        cur_from = trace.steps[i].from_term
        alg_term_equal(prev_to, cur_from) ||
            throw(ArgumentError("Trace discontinuity between step $(i-1) to_term ($(alg_term_string(prev_to))) and step $(i) from_term ($(alg_term_string(cur_from)))"))
    end
    alg_term_equal(trace.steps[end].to_term, trace.rhs) ||
        throw(ArgumentError("Trace final step to_term ($(alg_term_string(trace.steps[end].to_term))) does not match trace.rhs ($(alg_term_string(trace.rhs)))"))
    return nothing
end

function compile_equational_proof_compositional(spec::GenerativeTheorySpec, trace::EquationalProofTrace;
        key::String = "gen1.comp.$(hash((alg_term_string(trace.lhs), alg_term_string(trace.rhs))))",
        name::String = "GEN1 composed $(alg_term_string(trace.lhs)) = $(alg_term_string(trace.rhs))",
        lemma_prefix::String = "$(key).lemma")
    _validate_trace_integrity(trace)
    if length(trace.steps) <= 1
        th_out, thm_out = compile_equational_proof(spec, trace; key=key, name=name)
        expected = elaborate_conditional_term_equation(trace.conditions, trace.lhs, trace.rhs)
        canonicalize(statement(thm_out)) == canonicalize(expected) ||
            throw(ArgumentError("Compiled theorem statement does not match requested target equation"))
        return th_out, thm_out
    end
    trace.theory_digest == string(theory_digest(spec.theory)) ||
        throw(ArgumentError("ProofTrace theory_digest does not match GenerativeTheorySpec.theory"))

    th_cur = spec.theory
    # Helper to build a spec at th_cur (monotone extension of spec.theory)
    spec_at(th) = GenerativeTheorySpec(_AlgebraToken(), th, spec.carriers, spec.operations, spec.laws)

    # Compile step 1
    s1 = trace.steps[1]
    tr1 = EquationalProofTrace(string(theory_digest(th_cur)), s1.from_term, s1.to_term,
        trace.conditions, ProofStep[s1], :proved, Pair{AlgTerm, AlgTerm}[], (nodes=1, depth=1))
    th_cur, acc_thm = compile_equational_proof(spec_at(th_cur), tr1;
        key="$(lemma_prefix).step1", name="Lemma step 1: $(alg_term_string(s1.from_term)) = $(alg_term_string(s1.to_term))")

    # Compile each remaining step and compose with acc_thm
    for i in 2:length(trace.steps)
        si = trace.steps[i]
        tri = EquationalProofTrace(string(theory_digest(th_cur)), si.from_term, si.to_term,
            trace.conditions, ProofStep[si], :proved, Pair{AlgTerm, AlgTerm}[], (nodes=1, depth=1))
        th_cur, step_thm = compile_equational_proof(spec_at(th_cur), tri;
            key="$(lemma_prefix).step$(i)", name="Lemma step $(i): $(alg_term_string(si.from_term)) = $(alg_term_string(si.to_term))")
        is_last = (i == length(trace.steps))
        c_key = is_last ? key : "$(lemma_prefix).chain$(i)"
        c_name = is_last ? name : "Composed chain 1..$(i): $(alg_term_string(trace.lhs)) = $(alg_term_string(si.to_term))"
        th_cur, acc_thm = compose_equational_theorems(th_cur, trace.lhs, si.from_term, si.to_term,
            acc_thm, step_thm; conditions=trace.conditions, key=c_key, name=c_name)
    end
    expected = elaborate_conditional_term_equation(trace.conditions, trace.lhs, trace.rhs)
    canonicalize(statement(acc_thm)) == canonicalize(expected) ||
        throw(ArgumentError("Compiled compositional theorem statement does not match requested target equation"))
    return th_cur, acc_thm
end


# ---------------------------------------------------------------------------
# GEN1-F: Conditional Theorem Discharging (Prove C, then apply C => P to get P)
# ---------------------------------------------------------------------------

"""
    discharge_conditional_theorem(theory::TheorySnapshot,
        cond_lhs::AlgTerm, cond_rhs::AlgTerm,
        lhs::AlgTerm, rhs::AlgTerm,
        thm_cond::Theorem, thm_rule::Theorem;
        key, name) -> (TheorySnapshot, Theorem)

GEN1-F: Given a `KernelChecked` theorem `thm_cond : cond_lhs = cond_rhs` and a
`KernelChecked` conditional theorem `thm_rule : (cond_lhs = cond_rhs) => (lhs = rhs)`,
discharges the condition via `TheoremPremise` and produces an unconditional
`KernelChecked` theorem `lhs = rhs`.
"""
function discharge_conditional_theorem(theory::TheorySnapshot,
        cond_lhs::AlgTerm, cond_rhs::AlgTerm,
        lhs::AlgTerm, rhs::AlgTerm,
        thm_cond::Theorem, thm_rule::Theorem;
        key::String = "gen1.discharge.$(hash((alg_term_string(lhs), alg_term_string(rhs))))",
        name::String = "Discharged $(alg_term_string(lhs)) = $(alg_term_string(rhs))")
    f_cond = elaborate_conditional_term_equation(Pair{AlgTerm, AlgTerm}[], cond_lhs, cond_rhs)
    f_rule = elaborate_conditional_term_equation(Pair{AlgTerm, AlgTerm}[cond_lhs => cond_rhs], lhs, rhs)
    _verify_evidence(theory, thm_cond, f_cond, "discharge_conditional_theorem thm_cond")
    _verify_evidence(theory, thm_rule, f_rule, "discharge_conditional_theorem thm_rule")

    target = elaborate_conditional_term_equation(Pair{AlgTerm, AlgTerm}[], lhs, rhs)

    vars = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars, seen_v, lhs); _collect_vars!(vars, seen_v, rhs)
    for t in (cond_lhs, cond_rhs)
        for v in alg_term_vars(t)
            haskey(seen_v, v.name) ||
                throw(ArgumentError("Condition term contains variable '$(v.name)' not present in conclusion (lhs, rhs)"))
        end
    end

    ops_c = UniversalOperation[]; seen_o = Set{String}()
    _collect_term_ops!(ops_c, seen_o, cond_lhs)
    _collect_term_ops!(ops_c, seen_o, cond_rhs)

    prems = Any[]
    op_ex_idx = Dict{String, Int}()
    for op in ops_c
        k = operation_key(op)
        if op isa BinaryOperation || op isa HeterogeneousBinaryOperation || op isa TernaryOperation
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)))
            op_ex_idx[k] = length(prems)
        elseif op isa NullaryOperation
            push!(prems, _premise_for(op.singleton.nonempty))
            op_ex_idx[k] = length(prems)
        elseif op isa RelationalOperation
            push!(prems, _premise_for(op.totality))
            op_ex_idx[k] = length(prems)
        end
    end
    push!(prems, TheoremPremise(declaration_ref(thm_cond))); cond_idx = length(prems)
    push!(prems, TheoremPremise(declaration_ref(thm_rule))); rule_idx = length(prems)

    st = _CompilerState(_CertBuilder(), length(prems) + 1, 0, FormalFormula[],
        Dict{String, Int}(), Dict{String, Int}(), Dict{String, Int}(),
        Dict{String, Int}(), op_ex_idx, Dict{String, Int}(), Dict{String, Int}())

    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    env = Dict{String, FormalTerm}()
    cur_f = target
    for v in vars
        p = _fresh_param!(st, "dv_$(v.name)")
        push!(fa_stack, (cur_f, p))
        push!(st.ctx_mems, membership_formula(p, v.carrier.symbol))
        env[v.name] = p; st.next_hyp += 1
        cur_f = substitute_bound(cur_f.body, p)
    end

    guard_count = Ref(0)
    function intro_w!(t::AlgTerm)
        if t isa AlgVar
            return (_EvalNode(t, env[t.name], nothing, Int[], _EvalNode[]), nothing)
        elseif t isa AlgApp
            op = t.op
            if op isa NullaryOperation
                tw = _fresh_param!(st, "dw_t")
                push!(fa_stack, (cur_f, tw)); push!(st.ctx_mems, membership_formula(tw, op.singleton.carrier.symbol))
                st.next_hyp += 1; cur_f = substitute_bound(cur_f.body, tw)
                return (_EvalNode(t, apply_term(op.op_sym, tw; context=_cur_ctx(st)), tw, Int[], _EvalNode[]), nothing)
            elseif op isa UnaryOperation
                c1, _ = intro_w!(t.args[1])
                return (_EvalNode(t, apply_term(op.op_sym, c1.val; context=_cur_ctx(st)), nothing, Int[], _EvalNode[c1]), nothing)
            elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
                c1, _ = intro_w!(t.args[1]); c2, _ = intro_w!(t.args[2])
                pw = _fresh_param!(st, "dw_p")
                push!(fa_stack, (cur_f, pw)); push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                st.next_hyp += 1; cur_f = substitute_bound(cur_f.body, pw)
                guard_count[] += 1; g_slot = guard_count[]
                return (_EvalNode(t, apply_term(op.op_sym, pw; context=_cur_ctx(st)), pw, Int[g_slot], _EvalNode[c1, c2]), g_slot)
            elseif op isa TernaryOperation
                c1, _ = intro_w!(t.args[1]); c2, _ = intro_w!(t.args[2]); c3, _ = intro_w!(t.args[3])
                pw = _fresh_param!(st, "dw_p")
                push!(fa_stack, (cur_f, pw)); push!(st.ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                st.next_hyp += 1; cur_f = substitute_bound(cur_f.body, pw)
                guard_count[] += 1; g_slot = guard_count[]
                return (_EvalNode(t, apply_term(op.op_sym, pw; context=_cur_ctx(st)), pw, Int[g_slot], _EvalNode[c1, c2, c3]), g_slot)
            end
        end
        error("Unsupported AlgTerm in discharge_conditional_theorem: $(typeof(t))")
    end

    ev_lhs_raw, _ = intro_w!(lhs)
    ev_rhs_raw, _ = intro_w!(rhs)
    n_guards = guard_count[]
    has_imp = n_guards > 0
    imp_ant_formula = has_imp ? cur_f.antecedent : nothing
    ant_nodes = Int[]
    if has_imp
        ant_hyp = st.next_hyp; st.next_hyp += 1
        ant_nodes = _unpack_left_and!(st.b, _hyp!(st.b, ant_hyp), n_guards)
    end

    function resolve_ev(n::_EvalNode)
        nc = _EvalNode[resolve_ev(c) for c in n.children]
        isempty(n.proj_eqs) && return _EvalNode(n.term, n.val, n.witness, Int[], nc)
        gn = ant_nodes[n.proj_eqs[1]]
        if n.term.op isa TernaryOperation
            e1 = _and_l!(st.b, gn); e23 = _and_r!(st.b, gn)
            return _EvalNode(n.term, n.val, n.witness, Int[e1, _and_l!(st.b, e23), _and_r!(st.b, e23)], nc)
        elseif n.term.op isa RelationalOperation
            return _EvalNode(n.term, n.val, n.witness, Int[gn], nc)
        else
            return _EvalNode(n.term, n.val, n.witness, Int[_and_l!(st.b, gn), _and_r!(st.b, gn)], nc)
        end
    end
    ev_lhs = resolve_ev(ev_lhs_raw); ev_rhs = resolve_ev(ev_rhs_raw)

    reuse = Dict{String, _EvalNode}()
    _index_eval_nodes!(reuse, ev_lhs); _index_eval_nodes!(reuse, ev_rhs)
    ev_cl, cfn_cl = _materialize_term!(st, cond_lhs, env; reuse=reuse)
    ev_cr, cfn_cr = _materialize_term!(st, cond_rhs, env; reuse=reuse)

    # Instantiate thm_cond to get eq_c : ev_cl.val = ev_cr.val
    cvars = AlgVar[]; cseen = Dict{String, AlgebraicCarrier}()
    _collect_vars!(cvars, cseen, cond_lhs); _collect_vars!(cvars, cseen, cond_rhs)
    c_node = _hyp!(st.b, cond_idx)
    for v in cvars; c_node = _forall_elim!(st.b, c_node, env[v.name]); end
    c_ws = FormalTerm[]; c_gs = Int[]
    _collect_eval_wg!(ev_cl, c_ws, c_gs, st.b)
    _collect_eval_wg!(ev_cr, c_ws, c_gs, st.b)
    for w in c_ws; c_node = _forall_elim!(st.b, c_node, w); end
    eq_c = isempty(c_gs) ? c_node : _imp_elim!(st.b, c_node, _pack_left_and!(st.b, c_gs))

    # Instantiate thm_rule to get ev_lhs.val = ev_rhs.val
    rvars = AlgVar[]; rseen = Dict{String, AlgebraicCarrier}()
    _collect_vars!(rvars, rseen, cond_lhs); _collect_vars!(rvars, rseen, cond_rhs)
    _collect_vars!(rvars, rseen, lhs); _collect_vars!(rvars, rseen, rhs)
    r_node = _hyp!(st.b, rule_idx)
    for v in rvars; r_node = _forall_elim!(st.b, r_node, env[v.name]); end
    r_ws = FormalTerm[]; r_cgs = Int[]; r_lgs = Int[]; r_rgs = Int[]
    _collect_eval_wg!(ev_cl, r_ws, r_cgs, st.b)
    _collect_eval_wg!(ev_cr, r_ws, r_cgs, st.b)
    _collect_eval_wg!(ev_lhs, r_ws, r_lgs, st.b)
    _collect_eval_wg!(ev_rhs, r_ws, r_rgs, st.b)
    for w in r_ws; r_node = _forall_elim!(st.b, r_node, w); end
    all_r_ants = vcat(r_cgs, Int[eq_c], r_lgs, r_rgs)
    eq_lr = _imp_elim!(st.b, r_node, _pack_left_and!(st.b, all_r_ants))

    body = cfn_cl(cfn_cr(eq_lr))
    if has_imp; body = _imp_intro!(st.b, imp_ant_formula, body); end
    for i in length(fa_stack):-1:1
        f_fa, p_fa = fa_stack[i]
        body = _forall_intro!(st.b, f_fa, p_fa, body)
    end

    cert = _prune_certificate(st.b, body)
    checked = checked_proof(theory, target, Tuple(prems), cert)
    return declare_theorem(theory, key, name, target, checked)
end

# ---------------------------------------------------------------------------
# GEN1-E1: Explicit Derivation Status Separation (TRACE_FOUND vs KERNEL_CHECKED)
# ---------------------------------------------------------------------------

struct DerivationResult
    status::Symbol   # :kernel_checked, :compilation_rejected, :trace_found, :search_limit, :unknown, :missing_condition
    trace::EquationalProofTrace
    theory::Union{Nothing, TheorySnapshot}
    theorem::Union{Nothing, Theorem}
    error_message::Union{Nothing, String}
end

"""
    prove_equational_goal(spec::GenerativeTheorySpec, lhs::AlgTerm, rhs::AlgTerm;
        conditions=Pair{AlgTerm,AlgTerm}[], compositional=true, max_depth=4, max_nodes=300,
        key, name) -> DerivationResult

GEN1-E1: End-to-end equational proving that strictly separates search (`:trace_found`)
from kernel verification (`:kernel_checked` vs `:compilation_rejected`).
"""
function prove_equational_goal(spec::GenerativeTheorySpec, lhs::AlgTerm, rhs::AlgTerm;
        conditions::AbstractVector{<:Pair{<:AlgTerm, <:AlgTerm}} = Pair{AlgTerm, AlgTerm}[],
        compositional::Bool = true,
        max_depth::Int = 4,
        max_nodes::Int = 300,
        key::String = "gen1.goal.$(hash((alg_term_string(lhs), alg_term_string(rhs))))",
        name::String = "GEN1 proved $(alg_term_string(lhs)) = $(alg_term_string(rhs))")
    trace = search_equational_proof(spec, lhs, rhs; conditions=conditions, max_depth=max_depth, max_nodes=max_nodes)
    if trace.status !== :proved
        return DerivationResult(trace.status, trace, nothing, nothing, nothing)
    end
    try
        th, thm = compositional ?
            compile_equational_proof_compositional(spec, trace; key=key, name=name) :
            compile_equational_proof(spec, trace; key=key, name=name)
        return DerivationResult(:kernel_checked, trace, th, thm, nothing)
    catch e
        return DerivationResult(:compilation_rejected, trace, nothing, nothing, sprint(showerror, e))
    end
end
