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

# Materialize an AlgTerm using ExistsElim on pair_exists / singleton.nonempty
function _materialize_term!(st::_CompilerState, t::AlgTerm, env::Dict{String, FormalTerm})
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
            c1, close1 = _materialize_term!(st, t.args[1], env)
            val = apply_term(op.op_sym, c1.val; context=_cur_ctx(st))
            return _EvalNode(t, val, nothing, Int[], _EvalNode[c1]), close1
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            c1, close1 = _materialize_term!(st, t.args[1], env)
            c2, close2 = _materialize_term!(st, t.args[2], env)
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
            c1, close1 = _materialize_term!(st, t.args[1], env)
            c2, close2 = _materialize_term!(st, t.args[2], env)
            c3, close3 = _materialize_term!(st, t.args[3], env)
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
        end
    end
    error("Unsupported AlgTerm in _eval_equal!: $(typeof(t))")
end

# Collect witnesses and guard proof nodes for instantiating a law pattern against an _EvalNode
function _collect_law_inst!(st::_CompilerState, pat::AlgTerm, ev::_EvalNode,
        subst_evals::Dict{String, _EvalNode},
        witnesses::Vector{FormalTerm}, guards::Vector{Int})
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
            v1, eq1 = _collect_law_inst!(st, pat.args[1], ev.children[1], subst_evals, witnesses, guards)
            ctx = _cur_ctx(st)
            res_val = apply_term(op.op_sym, v1; context=ctx)
            eq_res = _map_resp!(st.b, _hyp!(st.b, st.op_resp_idx[operation_key(op)]), ev.children[1].val, v1, eq1)
            return res_val, eq_res
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            v1, eq1 = _collect_law_inst!(st, pat.args[1], ev.children[1], subst_evals, witnesses, guards)
            v2, eq2 = _collect_law_inst!(st, pat.args[2], ev.children[2], subst_evals, witnesses, guards)
            push!(witnesses, ev.witness)
            ctx = _cur_ctx(st)
            A_key = (op isa BinaryOperation ? op.carrier : op.presentation.left_carrier).decl.semantic_key
            B_key = (op isa BinaryOperation ? op.carrier : op.presentation.right_carrier).decl.semantic_key
            p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym
            g1 = _eq_trans!(st.b, _hyp!(st.b, st.trans_idx[A_key]),
                apply_term(p1_s, ev.witness; context=ctx), ev.children[1].val, v1, ev.proj_eqs[1], eq1)
            g2 = _eq_trans!(st.b, _hyp!(st.b, st.trans_idx[B_key]),
                apply_term(p2_s, ev.witness; context=ctx), ev.children[2].val, v2, ev.proj_eqs[2], eq2)
            push!(guards, _and_intro!(st.b, g1, g2))
            c_key = term_carrier(pat).decl.semantic_key
            return ev.val, _eq_refl!(st.b, _hyp!(st.b, st.refl_idx[c_key]), ev.val)
        elseif op isa TernaryOperation
            v1, eq1 = _collect_law_inst!(st, pat.args[1], ev.children[1], subst_evals, witnesses, guards)
            v2, eq2 = _collect_law_inst!(st, pat.args[2], ev.children[2], subst_evals, witnesses, guards)
            v3, eq3 = _collect_law_inst!(st, pat.args[3], ev.children[3], subst_evals, witnesses, guards)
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

    # Materialize substitution values (save/restore hypothesis & context scope)
    saved_hyp = st.next_hyp
    saved_ctx_len = length(st.ctx_mems)
    subst_evals = Dict{String, _EvalNode}()
    close_fns = Function[]
    for v in law.variables
        sv, cfn = _materialize_term!(st, step.substitution[v.name], env)
        subst_evals[v.name] = sv
        push!(close_fns, cfn)
    end

    # Instantiate outer ForAlls (law.variables)
    law_node = _hyp!(st.b, st.law_idx[law.name])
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
        vl, eq_cl_vl = _collect_law_inst!(st, cl_pat, ev_cl, subst_evals, witnesses, cond_guards)
        vr, eq_cr_vr = _collect_law_inst!(st, cr_pat, ev_cr, subst_evals, witnesses, cond_guards)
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
    vl_lhs, eq_lhs_vl = _collect_law_inst!(st, law.lhs, ev_lhs, subst_evals, witnesses, lhs_guards)
    vr_rhs, eq_rhs_vr = _collect_law_inst!(st, law.rhs, ev_rhs, subst_evals, witnesses, rhs_guards)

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
    for step in trace.steps
        scan_term!(step.from_term); scan_term!(step.to_term)
        scan_term!(step.law.lhs); scan_term!(step.law.rhs)
        for (cl, cr) in step.law.conditions
            scan_term!(cl); scan_term!(cr)
        end
        for v in values(step.substitution)
            scan_term!(v)
        end
        if !(step.law.name in seen_l)
            _verify_evidence(theory, step.law.evidence, step.law.formula, "compile_equational_proof law '$(step.law.name)'")
            push!(seen_l, step.law.name)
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
        push!(prems, AdmissionAssumptionPremise(op.op_resp_ref)); op_resp_idx[k] = length(prems)
        if op isa BinaryOperation || op isa HeterogeneousBinaryOperation || op isa TernaryOperation
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists))); op_ex_idx[k] = length(prems)
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique))); op_uniq_idx[k] = length(prems)
        elseif op isa NullaryOperation
            push!(prems, _premise_for(op.singleton.nonempty)); op_ex_idx[k] = length(prems)
            push!(prems, _premise_for(op.singleton.unique)); op_uniq_idx[k] = length(prems)
        end
    end
    law_idx = Dict{String, Int}()
    for l in laws
        push!(prems, _premise_for(l.evidence))
        law_idx[l.name] = length(prems)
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
        # Materialize intermediate terms t_1 .. t_{m-1}
        evals = _EvalNode[ev_lhs]
        for i in 1:(length(trace.steps) - 1)
            ev_mid, cfn = _materialize_term!(st, trace.steps[i].to_term, env)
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

    cert = _prune_certificate(st.b, body)
    checked = checked_proof(theory, target, Tuple(prems), cert)
    return declare_theorem(theory, key, name, target, checked)
end
