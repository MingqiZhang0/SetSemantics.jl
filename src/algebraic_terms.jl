# Stage ALG-U3: Multi-Sorted Algebraic Term Tree & Elaboration to SetSemantics FormalFormula.
#
# This layer is an untrusted frontend syntax for nested algebraic expressions such as:
#   (a · b) · c,  a · (b + c),  inv(a · b),  r · (s · v)
# Elaboration produces genuine SetSemantics `FormalFormula`s (checked by the existing kernel;
# no second trusted kernel is introduced).

abstract type AlgTerm end

struct AlgVar <: AlgTerm
    name::String
    carrier::AlgebraicCarrier
end

struct AlgApp <: AlgTerm
    op::UniversalOperation
    args::Tuple{Vararg{AlgTerm}}

    function AlgApp(op::UniversalOperation, args::Tuple{Vararg{AlgTerm}})
        sig = operation_signature(op)
        length(args) == arity(sig) ||
            throw(ArgumentError("Arity mismatch for operation $(operation_key(op)): expected $(arity(sig)), got $(length(args))"))
        for (i, (arg, expected_sort)) in enumerate(zip(args, input_sorts(sig)))
            term_carrier(arg).decl == expected_sort.decl ||
                throw(ArgumentError("Sort mismatch at argument $(i) of $(operation_key(op)): expected $(expected_sort.decl.semantic_key), got $(term_carrier(arg).decl.semantic_key)"))
        end
        return new(op, args)
    end
end

alg_var(name::String, carrier::AlgebraicCarrier) = AlgVar(name, carrier)
alg_app(op::UniversalOperation, args::AlgTerm...) = AlgApp(op, Tuple(args))

term_carrier(v::AlgVar) = v.carrier
term_carrier(a::AlgApp) = output_sort(operation_signature(a.op))

function _collect_vars!(vars::Vector{AlgVar}, seen::Dict{String, AlgebraicCarrier}, t::AlgTerm)
    if t isa AlgVar
        if haskey(seen, t.name)
            seen[t.name].decl == t.carrier.decl ||
                throw(ArgumentError("Variable '$(t.name)' used with incompatible carriers"))
        else
            seen[t.name] = t.carrier
            push!(vars, t)
        end
    elseif t isa AlgApp
        for a in t.args
            _collect_vars!(vars, seen, a)
        end
    end
    return vars
end

"""
    elaborate_term_equation(lhs::AlgTerm, rhs::AlgTerm) -> FormalFormula

Elaborate an algebraic equation `lhs = rhs` into a closed SetSemantics `FormalFormula`,
universally quantified over all free variables and product/singleton witnesses with
capture-avoiding parameter scoping.
"""
function elaborate_term_equation(lhs::AlgTerm, rhs::AlgTerm)
    S_car = term_carrier(lhs)
    S_car.decl == term_carrier(rhs).decl ||
        throw(ArgumentError("Cannot equate terms of different carriers: $(S_car.decl.semantic_key) vs $(term_carrier(rhs).decl.semantic_key)"))

    vars = AlgVar[]
    seen = Dict{String, AlgebraicCarrier}()
    _collect_vars!(vars, seen, lhs)
    _collect_vars!(vars, seen, rhs)

    # Recursively build nested forall_in over free variables, then elaborate lhs & rhs
    function bind_vars(idx::Int, env::Dict{String, FormalTerm})
        if idx > length(vars)
            return elab_term(lhs, env, (lhs_val, guards1) ->
                elab_term(rhs, env, (rhs_val, guards2) -> begin
                    all_guards = vcat(guards1, guards2)
                    eq_f = element_equality_formula(S_car.symbol, lhs_val, rhs_val)
                    if isempty(all_guards)
                        return eq_f
                    else
                        ant = foldl((a, b) -> and_formula(a, b), all_guards)
                        return implies_formula(ant, eq_f)
                    end
                end)
            )
        end
        v = vars[idx]
        return forall_in(v.carrier.symbol, x_bound -> begin
            env2 = copy(env)
            env2[v.name] = x_bound
            bind_vars(idx + 1, env2)
        end)
    end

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

    return bind_vars(1, Dict{String, FormalTerm}())
end
