# JMC-GEN2-D: Automatic Equational Identity Inheritance along Substructures.
#
# Given a `QualifiedRelationalSubalgebra` H of a parent algebra A and ANY pure
# equational identity `law : t = u` verified in A, this module automatically
# generates a `KernelChecked` `Theorem` proving `t_H = u_H` in H, without any
# structure-specific or law-specific code.

"""
    lift_term_to_subalgebra(subalg::QualifiedRelationalSubalgebra, t::AlgTerm) -> AlgTerm

Translate a parent-algebra `AlgTerm` `t` into the corresponding `AlgTerm` `t_H`
over the induced `RelationalOperation`s of `subalg`.
"""
function lift_term_to_subalgebra(subalg::QualifiedRelationalSubalgebra, t::AlgTerm)
    if t isa AlgVar
        inc = subalg.inclusions[t.carrier.decl.semantic_key]
        return AlgVar(t.name, inc.sub_carrier)
    elseif t isa AlgApp
        rel_op = subalg.op_map[operation_key(t.op)]
        lifted_args = Tuple(lift_term_to_subalgebra(subalg, a) for a in t.args)
        return AlgApp(rel_op, lifted_args)
    end
    error("Unsupported AlgTerm in lift_term_to_subalgebra: $(typeof(t))")
end

"""
    inherit_equational_identity(theory::TheorySnapshot,
        subalg::QualifiedRelationalSubalgebra,
        parent_law::EquationalLaw;
        key, name) -> (TheorySnapshot, Theorem)

Automatically inherit a pure equational identity `parent_law` (`isempty(parent_law.conditions)`)
from `subalg.parent_spec` to `subalg.sub_spec`, producing a `KernelChecked` `Theorem`
for `t_H = u_H` in `theory`.
"""
struct _SubNode
    p_term::AlgTerm
    y_term::FormalTerm
    g_slot::Int
    children::Vector{_SubNode}
end

function inherit_equational_identity(theory::TheorySnapshot,
        subalg::QualifiedRelationalSubalgebra,
        parent_law::EquationalLaw;
        key::String = "gen2.inherit.$(parent_law.name)",
        name::String = "Inherited identity $(parent_law.name)")
    _verify_evidence(theory, parent_law.evidence, parent_law.formula, "inherit_equational_identity parent_law")

    t_parent = parent_law.lhs
    u_parent = parent_law.rhs
    conds_parent = parent_law.conditions
    t_sub = lift_term_to_subalgebra(subalg, t_parent)
    u_sub = lift_term_to_subalgebra(subalg, u_parent)
    conds_sub = Pair{AlgTerm, AlgTerm}[
        lift_term_to_subalgebra(subalg, cl) => lift_term_to_subalgebra(subalg, cr)
        for (cl, cr) in conds_parent
    ]
    target = elaborate_conditional_term_equation(conds_sub, t_sub, u_sub)

    out_parent_car = term_carrier(t_parent)
    inc_out = subalg.inclusions[out_parent_car.decl.semantic_key]

    # Collect parent carriers and parent operations appearing in conds, t_parent, u_parent
    p_cars = AlgebraicCarrier[]; seen_c = Set{String}()
    p_ops = UniversalOperation[]; seen_o = Set{String}()
    for (cl, cr) in conds_parent
        _collect_term_carriers!(p_cars, seen_c, cl)
        _collect_term_carriers!(p_cars, seen_c, cr)
        _collect_term_ops!(p_ops, seen_o, cl)
        _collect_term_ops!(p_ops, seen_o, cr)
    end
    _collect_term_carriers!(p_cars, seen_c, t_parent)
    _collect_term_carriers!(p_cars, seen_c, u_parent)
    _collect_term_ops!(p_ops, seen_o, t_parent)
    _collect_term_ops!(p_ops, seen_o, u_parent)

    prems = Any[_premise_for(parent_law.evidence), _premise_for(inc_out.injective_ev)]
    law_idx = 1; inj_idx = 2
    refl_idx = Dict{String, Int}(); sym_idx = Dict{String, Int}(); trans_idx = Dict{String, Int}()
    iota_resp_idx = Dict{String, Int}()
    for c in p_cars
        ck = c.decl.semantic_key
        push!(prems, AdmissionAssumptionPremise(c.refl_ref)); refl_idx[ck] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.sym_ref)); sym_idx[ck] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.trans_ref)); trans_idx[ck] = length(prems)
        push!(prems, AdmissionAssumptionPremise(subalg.inclusions[ck].inclusion_op.op_resp_ref))
        iota_resp_idx[ck] = length(prems)
    end
    op_resp_idx = Dict{String, Int}()
    rel_tot_idx = Dict{String, Int}()
    rel_resp_idx = Dict{String, Int}()
    for op in p_ops
        ok = operation_key(op)
        if op isa RelationalOperation
            push!(prems, _premise_for(op.totality)); rel_tot_idx[ok] = length(prems)
            push!(prems, _premise_for(arity(op) == 0 ? op.functionality : op.respectfulness))
            rel_resp_idx[ok] = length(prems)
        else
            push!(prems, AdmissionAssumptionPremise(op.op_resp_ref))
            op_resp_idx[ok] = length(prems)
        end
    end

    b = _CertBuilder()
    next_h = length(prems) + 1
    fresh_id = Ref(0)
    fresh_p(pfx) = (fresh_id[] += 1; ParameterTerm("$(pfx)_$(fresh_id[])", ObjectKind))
    ctx_mems = FormalFormula[]

    # 1. Introduce all sub-algebra free variables h_i ∈ H_{s_i}
    vars_sub = AlgVar[]; seen_v = Dict{String, AlgebraicCarrier}()
    for (cl, cr) in conds_sub
        _collect_vars!(vars_sub, seen_v, cl)
        _collect_vars!(vars_sub, seen_v, cr)
    end
    _collect_vars!(vars_sub, seen_v, t_sub)
    _collect_vars!(vars_sub, seen_v, u_sub)
    fa_stack = Tuple{FormalFormula, ParameterTerm}[]
    env_sub = Dict{String, FormalTerm}()
    cur_f = target
    for v in vars_sub
        p = fresh_p("ih_$(v.name)")
        push!(fa_stack, (cur_f, p))
        push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env_sub[v.name] = p
        next_h += 1
        cur_f = substitute_bound(cur_f.body, p)
    end

    # 2. Introduce all relational output witnesses y_w ∈ H_T for conds, t_sub, and u_sub
    guard_count = Ref(0)
    function intro_sub!(p_t::AlgTerm)
        if p_t isa AlgVar
            return _SubNode(p_t, env_sub[p_t.name], 0, _SubNode[])
        elseif p_t isa AlgApp
            ch = _SubNode[intro_sub!(a) for a in p_t.args]
            T_sub = subalg.inclusions[term_carrier(p_t).decl.semantic_key].sub_carrier
            yw = fresh_p("iy")
            push!(fa_stack, (cur_f, yw))
            push!(ctx_mems, membership_formula(yw, T_sub.symbol))
            next_h += 1
            cur_f = substitute_bound(cur_f.body, yw)
            guard_count[] += 1
            return _SubNode(p_t, yw, guard_count[], ch)
        end
        error("Unsupported AlgTerm in intro_sub!")
    end

    sn_conds = Tuple{_SubNode, _SubNode}[]
    for (cl, cr) in conds_parent
        push!(sn_conds, (intro_sub!(cl), intro_sub!(cr)))
    end
    n_cond_guards = guard_count[]
    sn_lhs = intro_sub!(t_parent)
    sn_rhs = intro_sub!(u_parent)
    n_guards = guard_count[]
    n_ceqs = length(conds_parent)
    n_total_ants = n_guards + n_ceqs
    has_imp = n_total_ants > 0
    imp_ant = has_imp ? cur_f.antecedent : nothing
    g_nodes = Int[]
    ceq_nodes = Int[]
    if has_imp
        ant_h = next_h; next_h += 1
        all_ant_nodes = _unpack_left_and!(b, _hyp!(b, ant_h), n_total_ants)
        # Order in elaborate_conditional_term_equation: [cond_guards..., ceqs..., lhs_rhs_guards...]
        for i in 1:n_cond_guards
            push!(g_nodes, all_ant_nodes[i])
        end
        for i in 1:n_ceqs
            push!(ceq_nodes, all_ant_nodes[n_cond_guards + i])
        end
        for i in (n_cond_guards + n_ceqs + 1):n_total_ants
            push!(g_nodes, all_ant_nodes[i])
        end
    end

    # 3. Open ExistsElim on each relational guard and collect:
    #    - parent witnesses (in exact order of elaborate_conditional_term_equation)
    #    - parent guards (projection / relational guards for parent_law)
    #    - parent evaluated term `p_val` and proof `eq_iota : ι_T(y_term) =_T p_val`
    p_witnesses = FormalTerm[]
    p_cond_guards = Int[]
    p_body_guards = Int[]
    ex_closes = Function[]

    function unpack_sub!(sn::_SubNode, target_guards::Vector{Int})
        p_t = sn.p_term
        T_car = term_carrier(p_t)
        ck = T_car.decl.semantic_key
        iota_T = subalg.inclusions[ck].inclusion_op.op_sym
        if p_t isa AlgVar
            ctx = FormationContext(ctx_mems...)
            val = apply_term(iota_T, sn.y_term; context=ctx)
            return val, _eq_refl!(b, _hyp!(b, refl_idx[ck]), val)
        elseif p_t isa AlgApp
            op = p_t.op
            g_node = g_nodes[sn.g_slot]
            if op isa NullaryOperation
                tw = fresh_p("ip_tw")
                push!(ctx_mems, membership_formula(tw, op.singleton.carrier.symbol))
                eq_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, g_node, tw, body))
                push!(p_witnesses, tw)
                ctx = FormationContext(ctx_mems...)
                p_val = apply_term(op.op_sym, tw; context=ctx)
                return p_val, _hyp!(b, eq_h)
            elseif op isa UnaryOperation
                c_val, c_eq = unpack_sub!(sn.children[1], target_guards)
                ctx = FormationContext(ctx_mems...)
                iota_A = subalg.inclusions[op.source_carrier.decl.semantic_key].inclusion_op.op_sym
                ia_y = apply_term(iota_A, sn.children[1].y_term; context=ctx)
                op_eq = _map_resp!(b, _hyp!(b, op_resp_idx[operation_key(op)]), ia_y, c_val, c_eq)
                p_val = apply_term(op.op_sym, c_val; context=ctx)
                eq_tot = _eq_trans!(b, _hyp!(b, trans_idx[ck]),
                    apply_term(iota_T, sn.y_term; context=ctx),
                    apply_term(op.op_sym, ia_y; context=ctx), p_val, g_node, op_eq)
                return p_val, eq_tot
            elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
                c1_val, c1_eq = unpack_sub!(sn.children[1], target_guards)
                c2_val, c2_eq = unpack_sub!(sn.children[2], target_guards)
                A_car = operation_signature(op).input_sorts[1]
                B_car = operation_signature(op).input_sorts[2]
                pw = fresh_p("ip_p")
                push!(ctx_mems, membership_formula(pw, op.presentation.product_carrier.symbol))
                conj_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, g_node, pw, body))
                push!(p_witnesses, pw)
                ctx = FormationContext(ctx_mems...)
                h_conj = _hyp!(b, conj_h)
                h_projs = _and_l!(b, h_conj); h_val = _and_r!(b, h_conj)
                iota_A = subalg.inclusions[A_car.decl.semantic_key].inclusion_op.op_sym
                iota_B = subalg.inclusions[B_car.decl.semantic_key].inclusion_op.op_sym
                p1_eq = _eq_trans!(b, _hyp!(b, trans_idx[A_car.decl.semantic_key]),
                    apply_term(op.presentation.proj1_sym, pw; context=ctx),
                    apply_term(iota_A, sn.children[1].y_term; context=ctx), c1_val,
                    _and_l!(b, h_projs), c1_eq)
                p2_eq = _eq_trans!(b, _hyp!(b, trans_idx[B_car.decl.semantic_key]),
                    apply_term(op.presentation.proj2_sym, pw; context=ctx),
                    apply_term(iota_B, sn.children[2].y_term; context=ctx), c2_val,
                    _and_r!(b, h_projs), c2_eq)
                push!(target_guards, _and_intro!(b, p1_eq, p2_eq))
                p_val = apply_term(op.op_sym, pw; context=ctx)
                return p_val, h_val
            elseif op isa RelationalOperation
                n_op = arity(op)
                ok = operation_key(op)
                c_vals = FormalTerm[]; c_eqs = Int[]
                for ch in sn.children
                    cv, ce = unpack_sub!(ch, target_guards)
                    push!(c_vals, cv); push!(c_eqs, ce)
                end
                # g_node: ∃v∈T, M_A(ι(y_1)..ι(y_n), v) ∧ v =_T ι_T(y)
                vw = fresh_p("ip_v")
                push!(ctx_mems, membership_formula(vw, T_car.symbol))
                v_conj_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, g_node, vw, body))

                # Instantiate op.totality at c_vals to obtain w∈T with M_A(c_vals, w)
                tot_n = _hyp!(b, rel_tot_idx[ok])
                for cv in c_vals; tot_n = _forall_elim!(b, tot_n, cv); end
                ww = fresh_p("ip_w")
                push!(ctx_mems, membership_formula(ww, T_car.symbol))
                mw_h = next_h + 1; next_h += 2
                push!(ex_closes, body -> _exists_elim!(b, tot_n, ww, body))
                push!(p_witnesses, ww)
                push!(target_guards, _hyp!(b, mw_h))

                ctx = FormationContext(ctx_mems...)
                mv_n = _and_l!(b, _hyp!(b, v_conj_h))
                v_eq_iy = _and_r!(b, _hyp!(b, v_conj_h))
                v_eq_w = if n_op == 0
                    fn = _forall_elim!(b, _forall_elim!(b, _hyp!(b, rel_resp_idx[ok]), vw), ww)
                    _imp_elim!(b, fn, _and_intro!(b, mv_n, _hyp!(b, mw_h)))
                else
                    rn = _hyp!(b, rel_resp_idx[ok])
                    for i in 1:n_op
                        iota_i = subalg.inclusions[operation_signature(op).input_sorts[i].decl.semantic_key].inclusion_op.op_sym
                        rn = _forall_elim!(b, rn, apply_term(iota_i, sn.children[i].y_term; context=ctx))
                    end
                    for cv in c_vals; rn = _forall_elim!(b, rn, cv); end
                    rn = _forall_elim!(b, _forall_elim!(b, rn, vw), ww)
                    _imp_elim!(b, rn, _and_intro!(b, _pack_left_and!(b, c_eqs), _and_intro!(b, mv_n, _hyp!(b, mw_h))))
                end
                iy = apply_term(iota_T, sn.y_term; context=ctx)
                iy_eq_w = _eq_chain!(b, _hyp!(b, trans_idx[ck]), _hyp!(b, sym_idx[ck]), [
                    (iy, vw, :sym, v_eq_iy),
                    (vw, ww, v_eq_w)
                ])
                return ww, iy_eq_w
            end
        end
        error("Unsupported operation in inherit_equational_identity: $(typeof(p_t))")
    end

    p_cond_eqs = Int[]
    for (idx, (sn_cl, sn_cr)) in enumerate(sn_conds)
        cl_val, cl_eq = unpack_sub!(sn_cl, p_cond_guards)
        cr_val, cr_eq = unpack_sub!(sn_cr, p_cond_guards)
        c_car = term_carrier(sn_cl.p_term)
        c_ck = c_car.decl.semantic_key
        iota_c = subalg.inclusions[c_ck].inclusion_op.op_sym
        ctx = FormationContext(ctx_mems...)
        iy_l = apply_term(iota_c, sn_cl.y_term; context=ctx)
        iy_r = apply_term(iota_c, sn_cr.y_term; context=ctx)
        iota_ceq = _map_resp!(b, _hyp!(b, iota_resp_idx[c_ck]), sn_cl.y_term, sn_cr.y_term, ceq_nodes[idx])
        p_ceq = _eq_chain!(b, _hyp!(b, trans_idx[c_ck]), _hyp!(b, sym_idx[c_ck]), [
            (cl_val, iy_l, :sym, cl_eq),
            (iy_l, iy_r, iota_ceq),
            (iy_r, cr_val, cr_eq)
        ])
        push!(p_cond_eqs, p_ceq)
    end

    lhs_p_val, lhs_eq = unpack_sub!(sn_lhs, p_body_guards)
    rhs_p_val, rhs_eq = unpack_sub!(sn_rhs, p_body_guards)
    p_guards = vcat(p_cond_guards, p_cond_eqs, p_body_guards)

    # 4. Instantiate parent_law at ι(h_i) and p_witnesses!
    ctx = FormationContext(ctx_mems...)
    ln = _hyp!(b, law_idx)
    for v in parent_law.variables
        inc_v = subalg.inclusions[v.carrier.decl.semantic_key]
        ln = _forall_elim!(b, ln, apply_term(inc_v.inclusion_op.op_sym, env_sub[v.name]; context=ctx))
    end
    for w in p_witnesses
        ln = _forall_elim!(b, ln, w)
    end
    p_eq = isempty(p_guards) ? ln : _imp_elim!(b, ln, _pack_left_and!(b, p_guards))

    # 5. Chain ι_T(y_lhs) = lhs_p_val = rhs_p_val = ι_T(y_rhs) and apply ι_T injectivity!
    out_ck = out_parent_car.decl.semantic_key
    iota_out = inc_out.inclusion_op.op_sym
    it_eq = _eq_chain!(b, _hyp!(b, trans_idx[out_ck]), _hyp!(b, sym_idx[out_ck]), [
        (apply_term(iota_out, sn_lhs.y_term; context=ctx), lhs_p_val, lhs_eq),
        (lhs_p_val, rhs_p_val, p_eq),
        (rhs_p_val, apply_term(iota_out, sn_rhs.y_term; context=ctx), :sym, rhs_eq)
    ])
    final_eq = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, inj_idx), sn_lhs.y_term), sn_rhs.y_term), it_eq)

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
