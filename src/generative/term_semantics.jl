# GEN0-A: Multi-Sorted Algebraic Term Semantics & Utilities.
#
# Provides:
# 1. Structural term utilities: equality, size, variables, sorted substitution, path addressing.
# 2. Conditional term equation elaboration (`elaborate_conditional_term_equation`).
# 3. Explicit multi-sorted term evaluation relation `Val_t(ρ, v)` (`term_eval_formula`).
# 4. Meta-level KernelChecked proof generators for:
#    - Evaluation existence: `∀ρ, ∃v∈S_t, Val_t(ρ, v)` (`prove_term_eval_existence`)
#    - Evaluation uniqueness: `∀ρ, ∀v,w∈S_t, (Val_t(ρ, v) ∧ Val_t(ρ, w)) ⇒ v =_{S_t} w` (`prove_term_eval_uniqueness`)

# ---------------------------------------------------------------------------
# 1. Structural Term Utilities
# ---------------------------------------------------------------------------

function alg_term_equal(t1::AlgTerm, t2::AlgTerm)
    if t1 isa AlgVar && t2 isa AlgVar
        return t1.name == t2.name && t1.carrier.decl == t2.carrier.decl
    elseif t1 isa AlgApp && t2 isa AlgApp
        operation_key(t1.op) == operation_key(t2.op) || return false
        length(t1.args) == length(t2.args) || return false
        for (a, b) in zip(t1.args, t2.args)
            alg_term_equal(a, b) || return false
        end
        return true
    end
    return false
end

function alg_term_size(t::AlgTerm)
    if t isa AlgVar
        return 1
    elseif t isa AlgApp
        s = 1
        for a in t.args
            s += alg_term_size(a)
        end
        return s
    end
    error("Unsupported AlgTerm: $(typeof(t))")
end

function alg_term_vars(t::AlgTerm)
    vars = AlgVar[]
    seen = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars, seen, t)
    return vars
end

function alg_term_substitute(t::AlgTerm, subst::Dict{String, AlgTerm})
    if t isa AlgVar
        if haskey(subst, t.name)
            rep = subst[t.name]
            term_carrier(rep).decl == t.carrier.decl ||
                throw(ArgumentError("Sort mismatch substituting '$(t.name)': expected $(t.carrier.decl.semantic_key), got $(term_carrier(rep).decl.semantic_key)"))
            return rep
        end
        return t
    elseif t isa AlgApp
        new_args = Tuple(alg_term_substitute(a, subst) for a in t.args)
        return AlgApp(t.op, new_args)
    end
    error("Unsupported AlgTerm: $(typeof(t))")
end

function alg_term_at(t::AlgTerm, path::Vector{Int})
    cur = t
    for idx in path
        cur isa AlgApp || throw(ArgumentError("Cannot descend into AlgVar along path $(path)"))
        (1 <= idx <= length(cur.args)) || throw(ArgumentError("Invalid path index $(idx) for arity $(length(cur.args))"))
        cur = cur.args[idx]
    end
    return cur
end

function alg_term_replace_at(t::AlgTerm, path::Vector{Int}, replacement::AlgTerm)
    if isempty(path)
        term_carrier(t).decl == term_carrier(replacement).decl ||
            throw(ArgumentError("Sort mismatch in alg_term_replace_at"))
        return replacement
    end
    t isa AlgApp || throw(ArgumentError("Cannot descend into AlgVar along path $(path)"))
    idx = path[1]
    (1 <= idx <= length(t.args)) || throw(ArgumentError("Invalid path index $(idx)"))
    new_args = ntuple(i -> i == idx ? alg_term_replace_at(t.args[i], path[2:end], replacement) : t.args[i], length(t.args))
    return AlgApp(t.op, new_args)
end

function alg_term_paths(t::AlgTerm)
    paths = Vector{Int}[Int[]]
    if t isa AlgApp
        for (i, a) in enumerate(t.args)
            for sub in alg_term_paths(a)
                push!(paths, vcat(Int[i], sub))
            end
        end
    end
    return paths
end

function alg_term_string(t::AlgTerm)
    if t isa AlgVar
        return t.name
    elseif t isa AlgApp
        k = operation_key(t.op)
        short_k = contains(k, ".") ? split(k, ".")[end] : k
        if isempty(t.args)
            return "$(short_k)()"
        else
            return "$(short_k)(" * join([alg_term_string(a) for a in t.args], ", ") * ")"
        end
    end
    return string(t)
end

# ---------------------------------------------------------------------------
# 2. Conditional Term Equation Elaboration
# ---------------------------------------------------------------------------

"""
    elaborate_conditional_term_equation(conditions, lhs, rhs) -> FormalFormula

Elaborate a conditional multi-sorted algebraic equation:
`cond_1 ∧ ... ∧ cond_k ⇒ (lhs = rhs)`
into a closed SetSemantics `FormalFormula`, universally quantified over all free variables
and product/singleton witnesses with capture-avoiding scoping.
When `isempty(conditions)`, reduces identically to `elaborate_term_equation(lhs, rhs)`.
"""
function elaborate_conditional_term_equation(conditions::Vector{Pair{AlgTerm, AlgTerm}},
        lhs::AlgTerm, rhs::AlgTerm)
    if isempty(conditions)
        return elaborate_term_equation(lhs, rhs)
    end
    S_car = term_carrier(lhs)
    S_car.decl == term_carrier(rhs).decl ||
        throw(ArgumentError("Cannot equate terms of different carriers"))

    vars = AlgVar[]
    seen = Dict{String, AlgebraicCarrier}()
    for (cl, cr) in conditions
        term_carrier(cl).decl == term_carrier(cr).decl ||
            throw(ArgumentError("Condition terms have different carriers"))
        _collect_vars!(vars, seen, cl)
        _collect_vars!(vars, seen, cr)
    end
    _collect_vars!(vars, seen, lhs)
    _collect_vars!(vars, seen, rhs)

    function elab_term(t::AlgTerm, env::Dict{String, FormalTerm}, cont)
        if t isa AlgVar
            return cont(env[t.name], FormalFormula[])
        elseif t isa AlgApp
            op = t.op
            if op isa NullaryOperation
                T_sym = op.singleton.carrier.symbol
                return forall_in(T_sym, t_w -> cont(apply_term(op.op_sym, t_w), FormalFormula[]))
            elseif op isa UnaryOperation
                return elab_term(t.args[1], env, (v1, g1) -> cont(apply_term(op.op_sym, v1), g1))
            elseif op isa BinaryOperation
                S = op.carrier.symbol
                P = op.presentation.product_carrier.symbol
                p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym
                return elab_term(t.args[1], env, (v1, g1) ->
                    elab_term(t.args[2], env, (v2, g2) ->
                        forall_in(P, p_w -> begin
                            guard = and_formula(
                                element_equality_formula(S, apply_term(p1, p_w), v1),
                                element_equality_formula(S, apply_term(p2, p_w), v2)
                            )
                            cont(apply_term(op.op_sym, p_w), vcat(g1, g2, FormalFormula[guard]))
                        end)
                    )
                )
            elseif op isa HeterogeneousBinaryOperation
                A = op.presentation.left_carrier.symbol
                B = op.presentation.right_carrier.symbol
                P = op.presentation.product_carrier.symbol
                p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym
                return elab_term(t.args[1], env, (v1, g1) ->
                    elab_term(t.args[2], env, (v2, g2) ->
                        forall_in(P, p_w -> begin
                            guard = and_formula(
                                element_equality_formula(A, apply_term(p1, p_w), v1),
                                element_equality_formula(B, apply_term(p2, p_w), v2)
                            )
                            cont(apply_term(op.op_sym, p_w), vcat(g1, g2, FormalFormula[guard]))
                        end)
                    )
                )
            elseif op isa TernaryOperation
                A, B, C = (c.symbol for c in op.presentation.carriers)
                P = op.presentation.product_carrier.symbol
                p1, p2, p3 = op.presentation.proj_syms
                return elab_term(t.args[1], env, (v1, g1) ->
                    elab_term(t.args[2], env, (v2, g2) ->
                        elab_term(t.args[3], env, (v3, g3) ->
                            forall_in(P, p_w -> begin
                                guard = and_formula(
                                    element_equality_formula(A, apply_term(p1, p_w), v1),
                                    and_formula(
                                        element_equality_formula(B, apply_term(p2, p_w), v2),
                                        element_equality_formula(C, apply_term(p3, p_w), v3)
                                    )
                                )
                                cont(apply_term(op.op_sym, p_w), vcat(g1, g2, g3, FormalFormula[guard]))
                            end)
                        )
                    )
                )
            elseif op isa RelationalOperation
                T_sym = op.signature.output_sort.symbol
                function elab_rel_args(idx::Int, vals::Vector{FormalTerm}, gs::Vector{FormalFormula})
                    if idx > length(t.args)
                        return forall_in(T_sym, y_w -> begin
                            rel_guard = instantiate_relation_schema(op.rel_schema, vals, y_w)
                            cont(y_w, vcat(gs, FormalFormula[rel_guard]))
                        end)
                    end
                    return elab_term(t.args[idx], env, (vi, gi) ->
                        elab_rel_args(idx + 1, vcat(vals, FormalTerm[vi]), vcat(gs, gi))
                    )
                end
                return elab_rel_args(1, FormalTerm[], FormalFormula[])
            end
        end
        error("Unsupported AlgTerm: $(typeof(t))")
    end

    function elab_conds(idx::Int, env::Dict{String, FormalTerm}, acc_guards::Vector{FormalFormula}, acc_ceqs::Vector{FormalFormula})
        if idx > length(conditions)
            return elab_term(lhs, env, (lhs_val, g_l) ->
                elab_term(rhs, env, (rhs_val, g_r) -> begin
                    all_ants = vcat(acc_guards, acc_ceqs, g_l, g_r)
                    eq_f = element_equality_formula(S_car.symbol, lhs_val, rhs_val)
                    ant = foldl((a, b) -> and_formula(a, b), all_ants)
                    return implies_formula(ant, eq_f)
                end)
            )
        end
        cl, cr = conditions[idx]
        Sc = term_carrier(cl).symbol
        return elab_term(cl, env, (vl, gl) ->
            elab_term(cr, env, (vr, gr) -> begin
                ceq = element_equality_formula(Sc, vl, vr)
                elab_conds(idx + 1, env, vcat(acc_guards, gl, gr), vcat(acc_ceqs, FormalFormula[ceq]))
            end)
        )
    end

    function bind_vars(idx::Int, env::Dict{String, FormalTerm})
        if idx > length(vars)
            return elab_conds(1, env, FormalFormula[], FormalFormula[])
        end
        v = vars[idx]
        return forall_in(v.carrier.symbol, x_bound -> begin
            env2 = copy(env)
            env2[v.name] = x_bound
            bind_vars(idx + 1, env2)
        end)
    end

    return bind_vars(1, Dict{String, FormalTerm}())
end

# ---------------------------------------------------------------------------
# 3. Explicit Multi-Sorted Term Evaluation Relation Val_t(ρ, v)
# ---------------------------------------------------------------------------

"""
    term_eval_formula(t::AlgTerm, env::Dict{String, FormalTerm}, result::FormalTerm) -> FormalFormula

Construct the SetSemantics `FormalFormula` for `Val_t(ρ, v)`:
- Variable `x`: `v =_S ρ(x)`
- Nullary `ω()`: `∃t∈T, v =_S ω(t)`
- Unary `ω(t1)`: `∃v1∈A, Val_{t1}(ρ, v1) ∧ v =_B ω(v1)`
- Binary `ω(t1, t2)`: `∃v1∈S, ∃v2∈S, ∃p∈P, Val_{t1}(ρ, v1) ∧ Val_{t2}(ρ, v2) ∧ p1(p) =_S v1 ∧ p2(p) =_S v2 ∧ v =_S ω(p)`
- Heterogeneous binary `ω(t1, t2)`: analogous with distinct sorts `A, B, C`.
- Ternary `ω(t1, t2, t3)`: analogous with `v1, v2, v3, p`.
"""
@inline _ctx_app(f, x, ctx) = ctx === nothing ? apply_term(f, x) : apply_term(f, x; context=ctx)
@inline _ctx_eq(S, a, b, ctx) = ctx === nothing ? element_equality_formula(S, a, b) : element_equality_formula(S, a, b; formation_context=ctx)
@inline _ctx_ex(S, fn, ctx) = ctx === nothing ? exists_in(S, fn) : exists_in(S, fn; context=ctx)

function term_eval_formula(t::AlgTerm, env::Dict{String, FormalTerm}, result::FormalTerm;
        context::Union{Nothing, FormationContext} = nothing)
    S_sym = term_carrier(t).symbol
    if t isa AlgVar
        return _ctx_eq(S_sym, result, env[t.name], context)
    elseif t isa AlgApp
        op = t.op
        if op isa NullaryOperation
            T_sym = op.singleton.carrier.symbol
            return _ctx_ex(T_sym, tw -> _ctx_eq(S_sym, result, _ctx_app(op.op_sym, tw, context), context), context)
        elseif op isa UnaryOperation
            A_sym = op.source_carrier.symbol
            return _ctx_ex(A_sym, v1 ->
                and_formula(
                    term_eval_formula(t.args[1], env, v1; context=context),
                    _ctx_eq(S_sym, result, _ctx_app(op.op_sym, v1, context), context)
                ), context
            )
        elseif op isa BinaryOperation
            A_sym = op.carrier.symbol
            P_sym = op.presentation.product_carrier.symbol
            p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym
            return _ctx_ex(A_sym, v1 ->
                _ctx_ex(A_sym, v2 ->
                    _ctx_ex(P_sym, p ->
                        and_formula(
                            and_formula(
                                term_eval_formula(t.args[1], env, v1; context=context),
                                term_eval_formula(t.args[2], env, v2; context=context)
                            ),
                            and_formula(
                                and_formula(
                                    _ctx_eq(A_sym, _ctx_app(p1, p, context), v1, context),
                                    _ctx_eq(A_sym, _ctx_app(p2, p, context), v2, context)
                                ),
                                _ctx_eq(S_sym, result, _ctx_app(op.op_sym, p, context), context)
                            )
                        ), context
                    ), context
                ), context
            )
        elseif op isa HeterogeneousBinaryOperation
            A_sym = op.presentation.left_carrier.symbol
            B_sym = op.presentation.right_carrier.symbol
            P_sym = op.presentation.product_carrier.symbol
            p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym
            return _ctx_ex(A_sym, v1 ->
                _ctx_ex(B_sym, v2 ->
                    _ctx_ex(P_sym, p ->
                        and_formula(
                            and_formula(
                                term_eval_formula(t.args[1], env, v1; context=context),
                                term_eval_formula(t.args[2], env, v2; context=context)
                            ),
                            and_formula(
                                and_formula(
                                    _ctx_eq(A_sym, _ctx_app(p1, p, context), v1, context),
                                    _ctx_eq(B_sym, _ctx_app(p2, p, context), v2, context)
                                ),
                                _ctx_eq(S_sym, result, _ctx_app(op.op_sym, p, context), context)
                            )
                        ), context
                    ), context
                ), context
            )
        elseif op isa TernaryOperation
            A_sym, B_sym, C_sym = (c.symbol for c in op.presentation.carriers)
            P_sym = op.presentation.product_carrier.symbol
            p1, p2, p3 = op.presentation.proj_syms
            return _ctx_ex(A_sym, v1 ->
                _ctx_ex(B_sym, v2 ->
                    _ctx_ex(C_sym, v3 ->
                        _ctx_ex(P_sym, p ->
                            and_formula(
                                and_formula(
                                    term_eval_formula(t.args[1], env, v1; context=context),
                                    and_formula(
                                        term_eval_formula(t.args[2], env, v2; context=context),
                                        term_eval_formula(t.args[3], env, v3; context=context)
                                    )
                                ),
                                and_formula(
                                    and_formula(
                                        _ctx_eq(A_sym, _ctx_app(p1, p, context), v1, context),
                                        and_formula(
                                            _ctx_eq(B_sym, _ctx_app(p2, p, context), v2, context),
                                            _ctx_eq(C_sym, _ctx_app(p3, p, context), v3, context)
                                        )
                                    ),
                                    _ctx_eq(S_sym, result, _ctx_app(op.op_sym, p, context), context)
                                )
                            ), context
                        ), context
                    ), context
                ), context
            )
        elseif op isa RelationalOperation
            in_sorts = op.signature.input_sorts
            n = length(in_sorts)
            if n == 0
                return instantiate_relation_schema(op.rel_schema, FormalTerm[], result; context=context)
            end
            function bind_rel_args(idx::Int, vs::Vector{FormalTerm})
                if idx > n
                    ev_conj = foldl((a, b) -> and_formula(a, b),
                        [term_eval_formula(t.args[i], env, vs[i]; context=context) for i in 1:n])
                    return and_formula(ev_conj, instantiate_relation_schema(op.rel_schema, vs, result; context=context))
                end
                return _ctx_ex(in_sorts[idx].symbol, vi -> bind_rel_args(idx + 1, vcat(vs, FormalTerm[vi])), context)
            end
            return bind_rel_args(1, FormalTerm[])
        end
    end
    error("Unsupported AlgTerm: $(typeof(t))")
end

"""
    term_eval_existence_formula(t::AlgTerm) -> FormalFormula

Formula: `∀ρ, ∃v∈S_t, Val_t(ρ, v)`.
"""
function term_eval_existence_formula(t::AlgTerm)
    vars = alg_term_vars(t)
    S_sym = term_carrier(t).symbol
    function bind_vars(idx::Int, env::Dict{String, FormalTerm})
        if idx > length(vars)
            return exists_in(S_sym, v -> term_eval_formula(t, env, v))
        end
        v = vars[idx]
        return forall_in(v.carrier.symbol, xb -> begin
            env2 = copy(env); env2[v.name] = xb
            bind_vars(idx + 1, env2)
        end)
    end
    return bind_vars(1, Dict{String, FormalTerm}())
end

"""
    term_eval_uniqueness_formula(t::AlgTerm) -> FormalFormula

Formula: `∀ρ, ∀v∈S_t, ∀w∈S_t, (Val_t(ρ, v) ∧ Val_t(ρ, w)) ⇒ v =_{S_t} w`.
"""
function term_eval_uniqueness_formula(t::AlgTerm)
    vars = alg_term_vars(t)
    S_sym = term_carrier(t).symbol
    function bind_vars(idx::Int, env::Dict{String, FormalTerm})
        if idx > length(vars)
            return forall_in(S_sym, v ->
                forall_in(S_sym, w ->
                    implies_formula(
                        and_formula(term_eval_formula(t, env, v), term_eval_formula(t, env, w)),
                        element_equality_formula(S_sym, v, w)
                    )
                )
            )
        end
        v = vars[idx]
        return forall_in(v.carrier.symbol, xb -> begin
            env2 = copy(env); env2[v.name] = xb
            bind_vars(idx + 1, env2)
        end)
    end
    return bind_vars(1, Dict{String, FormalTerm}())
end

# ---------------------------------------------------------------------------
# 4. Meta-Level KernelChecked Proof Generators for Term Existence & Uniqueness
# ---------------------------------------------------------------------------

function _collect_term_ops!(ops::Vector{UniversalOperation}, seen::Set{String}, t::AlgTerm)
    if t isa AlgApp
        k = operation_key(t.op)
        if !(k in seen)
            push!(seen, k)
            push!(ops, t.op)
        end
        for a in t.args
            _collect_term_ops!(ops, seen, a)
        end
    end
    return ops
end

function _collect_term_carriers!(cars::Vector{AlgebraicCarrier}, seen::Set{String}, t::AlgTerm)
    c = term_carrier(t)
    k = c.decl.semantic_key
    if !(k in seen)
        push!(seen, k)
        push!(cars, c)
    end
    if t isa AlgApp
        for s in input_sorts(operation_signature(t.op))
            ks = s.decl.semantic_key
            if !(ks in seen)
                push!(seen, ks)
                push!(cars, s)
            end
        end
        for a in t.args
            _collect_term_carriers!(cars, seen, a)
        end
    end
    return cars
end

"""
    prove_term_eval_existence(theory::TheorySnapshot, t::AlgTerm; key, name) -> (TheorySnapshot, Theorem)

Meta-level proof generator that produces a `KernelChecked` `Theorem` proving
`∀ρ, ∃v∈S_t, Val_t(ρ, v)` for any well-sorted `AlgTerm`.
"""
function prove_term_eval_existence(theory::TheorySnapshot, t::AlgTerm;
        key::String = "gen0.term_eval_exists.$(hash(alg_term_string(t)))",
        name::String = "Term evaluation existence for $(alg_term_string(t))")
    target = term_eval_existence_formula(t)
    vars = alg_term_vars(t)
    ops = _collect_term_ops!(UniversalOperation[], Set{String}(), t)
    cars = _collect_term_carriers!(AlgebraicCarrier[], Set{String}(), t)

    # Register premises: carrier refl, op pair_exists / singleton.nonempty
    prems = Any[]
    refl_idx = Dict{String, Int}()
    for c in cars
        _verify_carrier_in_theory(theory, c, "prove_term_eval_existence carrier")
        push!(prems, AdmissionAssumptionPremise(c.refl_ref))
        refl_idx[c.decl.semantic_key] = length(prems)
    end
    op_ex_idx = Dict{String, Int}()
    for op in ops
        k = operation_key(op)
        if op isa BinaryOperation
            _verify_binary_op_in_theory(theory, op, "prove_term_eval_existence op")
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)))
            op_ex_idx[k] = length(prems)
        elseif op isa HeterogeneousBinaryOperation
            _verify_het_binary_op_in_theory(theory, op, "prove_term_eval_existence op")
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)))
            op_ex_idx[k] = length(prems)
        elseif op isa NullaryOperation
            push!(prems, _premise_for(op.singleton.nonempty))
            op_ex_idx[k] = length(prems)
        elseif op isa TernaryOperation
            push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_exists)))
            op_ex_idx[k] = length(prems)
        elseif op isa RelationalOperation
            push!(prems, _premise_for(op.totality))
            op_ex_idx[k] = length(prems)
        end
    end

    b = _CertBuilder()
    next_hyp = length(prems) + 1
    fresh_id = Ref(0)
    fresh_param(prefix::String) = (fresh_id[] += 1; ParameterTerm("$(prefix)_$(fresh_id[])", ObjectKind))

    ctx_mems = FormalFormula[]
    var_params = ParameterTerm[]
    env = Dict{String, FormalTerm}()
    fa_formulas = FormalFormula[]

    cur_f = target
    for v in vars
        push!(fa_formulas, cur_f)
        p = fresh_param("te_$(v.name)")
        push!(var_params, p)
        push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env[v.name] = p
        next_hyp += 1
        cur_f = substitute_bound(cur_f.body, p)
    end
    # cur_f is now `∃v∈S_t, Val_t(ρ, v)`

    # Recursive builder: given subterm `sub`, produces `(val_term, proof_node_of_Val_sub)`
    # inside a continuation so ExistsElimNode scopes wrap cleanly!
    function build_eval(sub::AlgTerm, cont)
        c_key = term_carrier(sub).decl.semantic_key
        if sub isa AlgVar
            v_term = env[sub.name]
            eq_node = _eq_refl!(b, _hyp!(b, refl_idx[c_key]), v_term)
            return cont(v_term, eq_node)
        elseif sub isa AlgApp
            op = sub.op
            if op isa NullaryOperation
                ex_ne = _hyp!(b, op_ex_idx[operation_key(op)])
                tw = fresh_param("tw")
                push!(ctx_mems, membership_formula(tw, op.singleton.carrier.symbol))
                next_hyp += 2 # tw∈T, tw=tw
                ctx = FormationContext(ctx_mems...)
                res_term = apply_term(op.op_sym, tw; context=ctx)
                eq_n = _eq_refl!(b, _hyp!(b, refl_idx[c_key]), res_term)
                ex_f = term_eval_formula(sub, env, res_term; context=ctx)
                ex_n = _exists_intro!(b, ex_f, tw, eq_n)
                body_node = cont(res_term, ex_n)
                return _exists_elim!(b, ex_ne, tw, body_node)
            elseif op isa UnaryOperation
                return build_eval(sub.args[1], (v1, p1_node) -> begin
                    ctx = FormationContext(ctx_mems...)
                    res_term = apply_term(op.op_sym, v1; context=ctx)
                    eq_n = _eq_refl!(b, _hyp!(b, refl_idx[c_key]), res_term)
                    conj_n = _and_intro!(b, p1_node, eq_n)
                    ex_f = term_eval_formula(sub, env, res_term; context=ctx)
                    ex_n = _exists_intro!(b, ex_f, v1, conj_n)
                    return cont(res_term, ex_n)
                end)
            elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
                return build_eval(sub.args[1], (v1, p1_node) ->
                    build_eval(sub.args[2], (v2, p2_node) -> begin
                        ex_pair = _forall_elim!(b, _forall_elim!(b, _hyp!(b, op_ex_idx[operation_key(op)]), v1), v2)
                        pw = fresh_param("pw")
                        P_sym = op.presentation.product_carrier.symbol
                        push!(ctx_mems, membership_formula(pw, P_sym))
                        pair_hyp_idx = next_hyp + 1
                        next_hyp += 2 # pw∈P, p1(pw)=v1 ∧ p2(pw)=v2
                        ctx = FormationContext(ctx_mems...)
                        res_term = apply_term(op.op_sym, pw; context=ctx)
                        eq_res = _eq_refl!(b, _hyp!(b, refl_idx[c_key]), res_term)
                        pair_conj = _hyp!(b, pair_hyp_idx)
                        inner_conj = _and_intro!(b, _and_intro!(b, p1_node, p2_node), _and_intro!(b, pair_conj, eq_res))
                        ex_v1 = term_eval_formula(sub, env, res_term; context=ctx)
                        ex_v2 = substitute_bound(ex_v1.body, v1)
                        ex_p  = substitute_bound(ex_v2.body, v2)
                        n_p   = _exists_intro!(b, ex_p, pw, inner_conj)
                        n_v2  = _exists_intro!(b, ex_v2, v2, n_p)
                        n_v1  = _exists_intro!(b, ex_v1, v1, n_v2)
                        body_node = cont(res_term, n_v1)
                        return _exists_elim!(b, ex_pair, pw, body_node)
                    end)
                )
            elseif op isa TernaryOperation
                return build_eval(sub.args[1], (v1, p1_node) ->
                    build_eval(sub.args[2], (v2, p2_node) ->
                        build_eval(sub.args[3], (v3, p3_node) -> begin
                            ex_pair = _forall_elim!(b, _forall_elim!(b, _forall_elim!(b, _hyp!(b, op_ex_idx[operation_key(op)]), v1), v2), v3)
                            pw = fresh_param("pw")
                            P_sym = op.presentation.product_carrier.symbol
                            push!(ctx_mems, membership_formula(pw, P_sym))
                            pair_hyp_idx = next_hyp + 1
                            next_hyp += 2
                            ctx = FormationContext(ctx_mems...)
                            res_term = apply_term(op.op_sym, pw; context=ctx)
                            eq_res = _eq_refl!(b, _hyp!(b, refl_idx[c_key]), res_term)
                            pair_conj = _hyp!(b, pair_hyp_idx)
                            inner_conj = _and_intro!(b,
                                _and_intro!(b, p1_node, _and_intro!(b, p2_node, p3_node)),
                                _and_intro!(b, pair_conj, eq_res))
                            ex_v1 = term_eval_formula(sub, env, res_term; context=ctx)
                            ex_v2 = substitute_bound(ex_v1.body, v1)
                            ex_v3 = substitute_bound(ex_v2.body, v2)
                            ex_p  = substitute_bound(ex_v3.body, v3)
                            n_p   = _exists_intro!(b, ex_p, pw, inner_conj)
                            n_v3  = _exists_intro!(b, ex_v3, v3, n_p)
                            n_v2  = _exists_intro!(b, ex_v2, v2, n_v3)
                            n_v1  = _exists_intro!(b, ex_v1, v1, n_v2)
                            body_node = cont(res_term, n_v1)
                            return _exists_elim!(b, ex_pair, pw, body_node)
                        end)
                    )
                )
            elseif op isa RelationalOperation
                n = length(sub.args)
                T_sym = op.signature.output_sort.symbol
                function eval_rel_args(idx::Int, vs::Vector{FormalTerm}, pns::Vector{Int})
                    if idx > n
                        ex_y = _hyp!(b, op_ex_idx[operation_key(op)])
                        for vi in vs
                            ex_y = _forall_elim!(b, ex_y, vi)
                        end
                        yw = fresh_param("ry")
                        push!(ctx_mems, membership_formula(yw, T_sym))
                        rel_hyp_idx = next_hyp + 1
                        next_hyp += 2 # yw∈T, M_ω(vs..., yw)
                        ctx = FormationContext(ctx_mems...)
                        val_node = if n == 0
                            _hyp!(b, rel_hyp_idx)
                        else
                            ev_conj = pns[1]
                            for j in 2:n
                                ev_conj = _and_intro!(b, ev_conj, pns[j])
                            end
                            inner = _and_intro!(b, ev_conj, _hyp!(b, rel_hyp_idx))
                            ex_fs = FormalFormula[term_eval_formula(sub, env, yw; context=ctx)]
                            for j in 1:(n-1)
                                push!(ex_fs, substitute_bound(ex_fs[end].body, vs[j]))
                            end
                            cur_n = inner
                            for j in n:-1:1
                                cur_n = _exists_intro!(b, ex_fs[j], vs[j], cur_n)
                            end
                            cur_n
                        end
                        body_node = cont(yw, val_node)
                        return _exists_elim!(b, ex_y, yw, body_node)
                    end
                    return build_eval(sub.args[idx], (vi, pi_node) ->
                        eval_rel_args(idx + 1, vcat(vs, FormalTerm[vi]), vcat(pns, Int[pi_node]))
                    )
                end
                return eval_rel_args(1, FormalTerm[], Int[])
            end
        end
        error("Unsupported AlgTerm: $(typeof(sub))")
    end

    root = build_eval(t, (res_term, val_node) -> _exists_intro!(b, cur_f, res_term, val_node))
    for i in length(vars):-1:1
        root = _forall_intro!(b, fa_formulas[i], var_params[i], root)
    end

    cert = _prune_certificate(b, root)
    checked = checked_proof(theory, target, Tuple(prems), cert)
    return declare_theorem(theory, key, name, target, checked)
end

"""
    prove_term_eval_uniqueness(theory::TheorySnapshot, t::AlgTerm; key, name) -> (TheorySnapshot, Theorem)

Meta-level proof generator that produces a `KernelChecked` `Theorem` proving
`∀ρ, ∀v,w∈S_t, (Val_t(ρ, v) ∧ Val_t(ρ, w)) ⇒ v =_{S_t} w` for any well-sorted `AlgTerm`.
"""
function prove_term_eval_uniqueness(theory::TheorySnapshot, t::AlgTerm;
        key::String = "gen0.term_eval_unique.$(hash(alg_term_string(t)))",
        name::String = "Term evaluation uniqueness for $(alg_term_string(t))")
    target = term_eval_uniqueness_formula(t)
    vars = alg_term_vars(t)
    ops = _collect_term_ops!(UniversalOperation[], Set{String}(), t)
    cars = _collect_term_carriers!(AlgebraicCarrier[], Set{String}(), t)

    prems = Any[]
    sym_idx = Dict{String, Int}()
    trans_idx = Dict{String, Int}()
    for c in cars
        _verify_carrier_in_theory(theory, c, "prove_term_eval_uniqueness carrier")
        push!(prems, AdmissionAssumptionPremise(c.sym_ref))
        sym_idx[c.decl.semantic_key] = length(prems)
        push!(prems, AdmissionAssumptionPremise(c.trans_ref))
        trans_idx[c.decl.semantic_key] = length(prems)
    end
    op_resp_idx = Dict{String, Int}()
    op_uniq_idx = Dict{String, Int}()
    for op in ops
        k = operation_key(op)
        if op isa RelationalOperation
            push!(prems, _premise_for(op.respectfulness))
            op_resp_idx[k] = length(prems)
            push!(prems, _premise_for(op.functionality))
            op_uniq_idx[k] = length(prems)
        else
            push!(prems, AdmissionAssumptionPremise(op.op_resp_ref))
            op_resp_idx[k] = length(prems)
            if op isa BinaryOperation
                push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)))
                op_uniq_idx[k] = length(prems)
            elseif op isa HeterogeneousBinaryOperation
                push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)))
                op_uniq_idx[k] = length(prems)
            elseif op isa NullaryOperation
                push!(prems, _premise_for(op.singleton.unique))
                op_uniq_idx[k] = length(prems)
            elseif op isa TernaryOperation
                push!(prems, TopLevelAxiomPremise(declaration_ref(op.presentation.pair_unique)))
                op_uniq_idx[k] = length(prems)
            end
        end
    end

    b = _CertBuilder()
    next_hyp = length(prems) + 1
    fresh_id = Ref(0)
    fresh_param(prefix::String) = (fresh_id[] += 1; ParameterTerm("$(prefix)_$(fresh_id[])", ObjectKind))

    ctx_mems = FormalFormula[]
    var_params = ParameterTerm[]
    env = Dict{String, FormalTerm}()
    fa_formulas = FormalFormula[]

    cur_f = target
    for v in vars
        push!(fa_formulas, cur_f)
        p = fresh_param("tu_$(v.name)")
        push!(var_params, p)
        push!(ctx_mems, membership_formula(p, v.carrier.symbol))
        env[v.name] = p
        next_hyp += 1
        cur_f = substitute_bound(cur_f.body, p)
    end

    # ∀v∈S_t, ∀w∈S_t, (Val_t(ρ,v) ∧ Val_t(ρ,w)) ⇒ v = w
    fa_v_f = cur_f
    pv = fresh_param("tu_v")
    push!(ctx_mems, membership_formula(pv, term_carrier(t).symbol))
    next_hyp += 1
    fa_w_f = substitute_bound(fa_v_f.body, pv)
    pw = fresh_param("tu_w")
    push!(ctx_mems, membership_formula(pw, term_carrier(t).symbol))
    next_hyp += 1
    imp_f = substitute_bound(fa_w_f.body, pw)
    ant_idx = next_hyp
    next_hyp += 1

    # Recursive uniqueness prover: given `sub`, terms `v_term, w_term`, and proof nodes `nv` of `Val_sub(ρ, v_term)`
    # and `nw` of `Val_sub(ρ, w_term)`, calls `cont(eq_vw_node)` inside any ExistsElim scopes.
    function prove_uniq(sub::AlgTerm, v_term::FormalTerm, w_term::FormalTerm, nv::Int, nw::Int, cont)
        c_key = term_carrier(sub).decl.semantic_key
        h_sym = _hyp!(b, sym_idx[c_key])
        h_trans = _hyp!(b, trans_idx[c_key])
        if sub isa AlgVar
            x_term = env[sub.name]
            eq_vw = _eq_chain!(b, h_trans, h_sym, [(v_term, x_term, nv), (x_term, w_term, :sym, nw)])
            return cont(eq_vw)
        elseif sub isa AlgApp
            op = sub.op
            k = operation_key(op)
            h_resp = _hyp!(b, op_resp_idx[k])
            if op isa NullaryOperation
                T_sym = op.singleton.carrier.symbol
                t1 = fresh_param("ut1")
                push!(ctx_mems, membership_formula(t1, T_sym))
                h_v_eq = next_hyp + 1; next_hyp += 2
                t2 = fresh_param("ut2")
                push!(ctx_mems, membership_formula(t2, T_sym))
                h_w_eq = next_hyp + 1; next_hyp += 2
                ctx = FormationContext(ctx_mems...)
                ot1 = apply_term(op.op_sym, t1; context=ctx)
                ot2 = apply_term(op.op_sym, t2; context=ctx)
                t1_eq_t2 = _forall_elim!(b, _forall_elim!(b, _hyp!(b, op_uniq_idx[k]), t1), t2)
                ot1_eq_ot2 = _map_resp!(b, h_resp, t1, t2, t1_eq_t2)
                eq_vw = _eq_chain!(b, h_trans, h_sym, [
                    (v_term, ot1, _hyp!(b, h_v_eq)),
                    (ot1, ot2, ot1_eq_ot2),
                    (ot2, w_term, :sym, _hyp!(b, h_w_eq))
                ])
                body = cont(eq_vw)
                return _exists_elim!(b, nv, t1, _exists_elim!(b, nw, t2, body))
            elseif op isa UnaryOperation
                A_sym = op.source_carrier.symbol
                v1 = fresh_param("uv1")
                push!(ctx_mems, membership_formula(v1, A_sym))
                hv1 = next_hyp + 1; next_hyp += 2
                w1 = fresh_param("uw1")
                push!(ctx_mems, membership_formula(w1, A_sym))
                hw1 = next_hyp + 1; next_hyp += 2
                body = prove_uniq(sub.args[1], v1, w1, _and_l!(b, _hyp!(b, hv1)), _and_l!(b, _hyp!(b, hw1)), eq_1 -> begin
                    ctx = FormationContext(ctx_mems...)
                    ov1 = apply_term(op.op_sym, v1; context=ctx)
                    ow1 = apply_term(op.op_sym, w1; context=ctx)
                    ov1_ow1 = _map_resp!(b, h_resp, v1, w1, eq_1)
                    eq_vw = _eq_chain!(b, h_trans, h_sym, [
                        (v_term, ov1, _and_r!(b, _hyp!(b, hv1))),
                        (ov1, ow1, ov1_ow1),
                        (ow1, w_term, :sym, _and_r!(b, _hyp!(b, hw1)))
                    ])
                    return cont(eq_vw)
                end)
                return _exists_elim!(b, nv, v1, _exists_elim!(b, nw, w1, body))
            elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
                A_car = op isa BinaryOperation ? op.carrier : op.presentation.left_carrier
                B_car = op isa BinaryOperation ? op.carrier : op.presentation.right_carrier
                P_sym = op.presentation.product_carrier.symbol
                p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym

                v1 = fresh_param("uv1"); push!(ctx_mems, membership_formula(v1, A_car.symbol)); hv1_ex = next_hyp + 1; next_hyp += 2
                v2 = fresh_param("uv2"); push!(ctx_mems, membership_formula(v2, B_car.symbol)); hv2_ex = next_hyp + 1; next_hyp += 2
                pv_p = fresh_param("upv"); push!(ctx_mems, membership_formula(pv_p, P_sym)); hpv = next_hyp + 1; next_hyp += 2

                w1 = fresh_param("uw1"); push!(ctx_mems, membership_formula(w1, A_car.symbol)); hw1_ex = next_hyp + 1; next_hyp += 2
                w2 = fresh_param("uw2"); push!(ctx_mems, membership_formula(w2, B_car.symbol)); hw2_ex = next_hyp + 1; next_hyp += 2
                pw_p = fresh_param("upw"); push!(ctx_mems, membership_formula(pw_p, P_sym)); hpw = next_hyp + 1; next_hyp += 2

                hv_vals = _and_l!(b, _hyp!(b, hpv)); hv_rest = _and_r!(b, _hyp!(b, hpv))
                hw_vals = _and_l!(b, _hyp!(b, hpw)); hw_rest = _and_r!(b, _hyp!(b, hpw))

                body = prove_uniq(sub.args[1], v1, w1, _and_l!(b, hv_vals), _and_l!(b, hw_vals), eq_1 ->
                    prove_uniq(sub.args[2], v2, w2, _and_r!(b, hv_vals), _and_r!(b, hw_vals), eq_2 -> begin
                        ctx = FormationContext(ctx_mems...)
                        p1pv = apply_term(p1_s, pv_p; context=ctx); p2pv = apply_term(p2_s, pv_p; context=ctx)
                        p1pw = apply_term(p1_s, pw_p; context=ctx); p2pw = apply_term(p2_s, pw_p; context=ctx)
                        opv  = apply_term(op.op_sym, pv_p; context=ctx); opw = apply_term(op.op_sym, pw_p; context=ctx)

                        hA_sym = _hyp!(b, sym_idx[A_car.decl.semantic_key])
                        hA_tr  = _hyp!(b, trans_idx[A_car.decl.semantic_key])
                        hB_sym = _hyp!(b, sym_idx[B_car.decl.semantic_key])
                        hB_tr  = _hyp!(b, trans_idx[B_car.decl.semantic_key])

                        eq_p1 = _eq_chain!(b, hA_tr, hA_sym, [
                            (p1pv, v1, _and_l!(b, _and_l!(b, hv_rest))),
                            (v1, w1, eq_1),
                            (w1, p1pw, :sym, _and_l!(b, _and_l!(b, hw_rest)))
                        ])
                        eq_p2 = _eq_chain!(b, hB_tr, hB_sym, [
                            (p2pv, v2, _and_r!(b, _and_l!(b, hv_rest))),
                            (v2, w2, eq_2),
                            (w2, p2pw, :sym, _and_r!(b, _and_l!(b, hw_rest)))
                        ])
                        opv_opw = _op_congruence!(b, _hyp!(b, op_uniq_idx[k]), h_resp, pv_p, pw_p, eq_p1, eq_p2)
                        eq_vw = _eq_chain!(b, h_trans, h_sym, [
                            (v_term, opv, _and_r!(b, hv_rest)),
                            (opv, opw, opv_opw),
                            (opw, w_term, :sym, _and_r!(b, hw_rest))
                        ])
                        return cont(eq_vw)
                    end)
                )
                return _exists_elim!(b, nv, v1,
                    _exists_elim!(b, _hyp!(b, hv1_ex), v2,
                        _exists_elim!(b, _hyp!(b, hv2_ex), pv_p,
                            _exists_elim!(b, nw, w1,
                                _exists_elim!(b, _hyp!(b, hw1_ex), w2,
                                    _exists_elim!(b, _hyp!(b, hw2_ex), pw_p, body))))))
            elseif op isa RelationalOperation
                n = length(sub.args)
                if n == 0
                    fn_node = _forall_elim!(b, _forall_elim!(b, _hyp!(b, op_uniq_idx[k]), v_term), w_term)
                    eq_vw = _imp_elim!(b, fn_node, _and_intro!(b, nv, nw))
                    return cont(eq_vw)
                end
                in_sorts = op.signature.input_sorts
                vs = ParameterTerm[]; ws = ParameterTerm[]
                hv_hyps = Int[]; hw_hyps = Int[]
                for i in 1:n
                    vi = fresh_param("rv$(i)")
                    push!(vs, vi); push!(ctx_mems, membership_formula(vi, in_sorts[i].symbol))
                    push!(hv_hyps, next_hyp + 1); next_hyp += 2
                end
                for i in 1:n
                    wi = fresh_param("rw$(i)")
                    push!(ws, wi); push!(ctx_mems, membership_formula(wi, in_sorts[i].symbol))
                    push!(hw_hyps, next_hyp + 1); next_hyp += 2
                end
                hv_body = _hyp!(b, hv_hyps[end])
                hw_body = _hyp!(b, hw_hyps[end])
                # Unpack left-nested ev_conj of length n
                function unpack_n(node::Int, count::Int)
                    res = Vector{Int}(undef, count)
                    cur = node
                    for j in count:-1:2
                        res[j] = _and_r!(b, cur)
                        cur = _and_l!(b, cur)
                    end
                    res[1] = cur
                    return res
                end
                ev_vs = unpack_n(_and_l!(b, hv_body), n)
                rel_v = _and_r!(b, hv_body)
                ev_ws = unpack_n(_and_l!(b, hw_body), n)
                rel_w = _and_r!(b, hw_body)

                function prove_arg_eqs(idx::Int, eq_nodes::Vector{Int})
                    if idx > n
                        eq_conj = eq_nodes[1]
                        for j in 2:n
                            eq_conj = _and_intro!(b, eq_conj, eq_nodes[j])
                        end
                        rn = _hyp!(b, op_resp_idx[k])
                        for vi in vs; rn = _forall_elim!(b, rn, vi); end
                        for wi in ws; rn = _forall_elim!(b, rn, wi); end
                        rn = _forall_elim!(b, _forall_elim!(b, rn, v_term), w_term)
                        eq_vw = _imp_elim!(b, rn, _and_intro!(b, eq_conj, _and_intro!(b, rel_v, rel_w)))
                        return cont(eq_vw)
                    end
                    return prove_uniq(sub.args[idx], vs[idx], ws[idx], ev_vs[idx], ev_ws[idx], eq_i ->
                        prove_arg_eqs(idx + 1, vcat(eq_nodes, Int[eq_i]))
                    )
                end
                body = prove_arg_eqs(1, Int[])
                cur_n = body
                for i in n:-1:2
                    cur_n = _exists_elim!(b, _hyp!(b, hw_hyps[i-1]), ws[i], cur_n)
                end
                cur_n = _exists_elim!(b, nw, ws[1], cur_n)
                for i in n:-1:2
                    cur_n = _exists_elim!(b, _hyp!(b, hv_hyps[i-1]), vs[i], cur_n)
                end
                return _exists_elim!(b, nv, vs[1], cur_n)
            end
        end
        error("Unsupported AlgTerm in prove_term_eval_uniqueness: $(typeof(sub))")
    end

    root = prove_uniq(t, pv, pw, _and_l!(b, _hyp!(b, ant_idx)), _and_r!(b, _hyp!(b, ant_idx)), eq_n -> eq_n)
    root = _imp_intro!(b, imp_f.antecedent, root)
    root = _forall_intro!(b, fa_w_f, pw, root)
    root = _forall_intro!(b, fa_v_f, pv, root)
    for i in length(vars):-1:1
        root = _forall_intro!(b, fa_formulas[i], var_params[i], root)
    end

    cert = _prune_certificate(b, root)
    checked = checked_proof(theory, target, Tuple(prems), cert)
    return declare_theorem(theory, key, name, target, checked)
end
