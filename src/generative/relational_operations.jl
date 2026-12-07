# JMC-GEN2-A: Functional-Relation Representation of Mathematical Operations.
#
# A `RelationalOperation` represents a total, functional (modulo target setoid equality),
# and input-compatible (respectful) mathematical operation `ω : S_1 × ... × S_n → T`
# via an immutable SetSemantics relation schema `M_ω(x_1, ..., x_n, y)` without
# requiring a `MapDeclaration` or unauthorized Choice.
#
# Security & Immutability invariant:
# `M_ω` is stored as a closed `FormalFormula` schema:
#   `∀x_1∈S_1, ..., ∀x_n∈S_n, ∀y∈T, M_ω(x_1, ..., x_n, y)`.
# No Julia callback is stored as mathematical authority; all obligation formulas and
# `Val_t` instantiations are derived deterministically via `substitute_bound`.

"""
    build_relation_schema(sig::OperationSignature, rel_builder::Function) -> FormalFormula

Freeze a relation builder `rel_builder(x_1, ..., x_n, y) -> FormalFormula` into an immutable
closed SetSemantics `FormalFormula` schema:
`∀x_1∈S_1, ..., ∀x_n∈S_n, ∀y∈T, M_ω(x_1, ..., x_n, y)`.
The Julia function is discarded immediately after freezing.
"""
function build_relation_schema(sig::OperationSignature, rel_builder::Function)
    in_sorts = sig.input_sorts
    T_sym = sig.output_sort.symbol
    function bind_args(idx::Int, acc::Vector{FormalTerm})
        if idx > length(in_sorts)
            return forall_in(T_sym, y -> rel_builder(acc..., y))
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_args(idx + 1, vcat(acc, FormalTerm[x])))
    end
    return bind_args(1, FormalTerm[])
end

"""
    verify_relation_schema_domains(sig::OperationSignature, rel_schema::FormalFormula)

Verify that `rel_schema` has exact outer `ForAllInFormula` binders matching
`(S_1, ..., S_n, T)` from `sig`.
"""
function verify_relation_schema_domains(sig::OperationSignature, rel_schema::FormalFormula)
    expected_syms = vcat([c.symbol for c in sig.input_sorts], [sig.output_sort.symbol])
    cur = rel_schema
    for (i, sym) in enumerate(expected_syms)
        cur isa ForAllInFormula ||
            throw(ArgumentError("Relation schema missing ForAllInFormula binder at position $(i)"))
        cur.domain == sym ||
            throw(ArgumentError("Relation schema domain mismatch at position $(i)"))
        cur = cur.body
    end
    return true
end

function _subst_schema_term(t::FormalTerm, env::Vector{FormalTerm}, depth::Int, ctx::Union{Nothing, FormationContext})
    if t isa BoundVariableTerm
        idx = t.index
        m = length(env)
        if idx >= depth && idx < depth + m
            return env[m - (idx - depth)]
        end
        return t
    elseif t isa MapApplicationTerm
        m_t = _subst_schema_term(t.map, env, depth, ctx)
        a_t = _subst_schema_term(t.argument, env, depth, ctx)
        return ctx === nothing ? apply_term(m_t, a_t) : apply_term(m_t, a_t; context=ctx)
    elseif t isa DeclaredConstantTerm || t isa FormalMapSymbol || t isa FormalRelationSymbol || t isa ParameterTerm || t isa SetSemantics._SurfaceVariableTerm
        return t
    end
    throw(ArgumentError("Unsupported FormalTerm node in _subst_schema_term (fail-closed): $(typeof(t))"))
end

function _subst_schema_formula(f::FormalFormula, env::Vector{FormalTerm}, depth::Int, ctx::Union{Nothing, FormationContext})
    if f isa ElementEqualityFormula
        c_t = _subst_schema_term(f.context, env, depth, ctx)
        l_t = _subst_schema_term(f.left, env, depth, ctx)
        r_t = _subst_schema_term(f.right, env, depth, ctx)
        return ctx === nothing ? element_equality_formula(c_t, l_t, r_t) : element_equality_formula(c_t, l_t, r_t; formation_context=ctx)
    elseif f isa MembershipFormula
        return membership_formula(
            _subst_schema_term(f.element, env, depth, ctx),
            _subst_schema_term(f.set, env, depth, ctx))
    elseif f isa RelationFormula
        r_t = _subst_schema_term(f.relation, env, depth, ctx)
        l_t = _subst_schema_term(f.left, env, depth, ctx)
        rg_t = _subst_schema_term(f.right, env, depth, ctx)
        return ctx === nothing ? relation_formula(r_t, l_t, rg_t) : relation_formula(r_t, l_t, rg_t; formation_context=ctx)
    elseif f isa AndFormula
        return and_formula(_subst_schema_formula(f.left, env, depth, ctx), _subst_schema_formula(f.right, env, depth, ctx))
    elseif f isa OrFormula
        return or_formula(_subst_schema_formula(f.left, env, depth, ctx), _subst_schema_formula(f.right, env, depth, ctx))
    elseif f isa ImpliesFormula
        return implies_formula(_subst_schema_formula(f.antecedent, env, depth, ctx), _subst_schema_formula(f.consequent, env, depth, ctx))
    elseif f isa ExistsInFormula
        dom = _subst_schema_term(f.domain, env, depth, ctx)
        return ctx === nothing ?
            exists_in(dom, v -> _subst_schema_formula(f.body, vcat(env, FormalTerm[v]), depth, ctx)) :
            exists_in(dom, v -> _subst_schema_formula(f.body, vcat(env, FormalTerm[v]), depth, ctx); context=ctx)
    elseif f isa ForAllInFormula
        dom = _subst_schema_term(f.domain, env, depth, ctx)
        return ctx === nothing ?
            forall_in(dom, v -> _subst_schema_formula(f.body, vcat(env, FormalTerm[v]), depth, ctx)) :
            forall_in(dom, v -> _subst_schema_formula(f.body, vcat(env, FormalTerm[v]), depth, ctx); context=ctx)
    end
    throw(ArgumentError("Unsupported FormalFormula node in _subst_schema_formula (fail-closed): $(typeof(f))"))
end

"""
    instantiate_relation_schema(rel_schema::FormalFormula,
        inputs::AbstractVector{<:FormalTerm}, out::FormalTerm; context=nothing) -> FormalFormula

Deterministically instantiate `M_ω(t_1, ..., t_n, y)` from a frozen `rel_schema`.
Works safely with both surface binder variables and core `ParameterTerm`s.
"""
function instantiate_relation_schema(rel_schema::FormalFormula,
        inputs::AbstractVector{<:FormalTerm}, out::FormalTerm;
        context::Union{Nothing, FormationContext} = nothing)
    cur = rel_schema
    for i in 1:length(inputs)
        cur isa ForAllInFormula ||
            throw(ArgumentError("Relation schema has fewer binders than input count (failed at input $(i))"))
        cur = cur.body
    end
    cur isa ForAllInFormula ||
        throw(ArgumentError("Relation schema missing output binder"))
    body = cur.body
    env = FormalTerm[inputs..., out]
    return _subst_schema_formula(body, env, 0, context)
end

function instantiate_relation_schema(rel_schema::FormalFormula,
        inputs::Tuple{Vararg{FormalTerm}}, out::FormalTerm)
    return instantiate_relation_schema(rel_schema, FormalTerm[inputs...], out)
end

# ---------------------------------------------------------------------------
# Mathematical Contract Formulas for Relational Operations
# ---------------------------------------------------------------------------

"""
    relational_totality_formula(sig::OperationSignature, rel_schema::FormalFormula) -> FormalFormula

Formula: `∀x_1∈S_1, ..., ∀x_n∈S_n, ∃y∈T, M_ω(x_1, ..., x_n, y)`.
"""
function relational_totality_formula(sig::OperationSignature, rel_schema::FormalFormula)
    verify_relation_schema_domains(sig, rel_schema)
    in_sorts = sig.input_sorts
    T_sym = sig.output_sort.symbol
    function bind_in(idx::Int, xs::Vector{FormalTerm})
        if idx > length(in_sorts)
            return exists_in(T_sym, y -> instantiate_relation_schema(rel_schema, xs, y))
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_in(idx + 1, vcat(xs, FormalTerm[x])))
    end
    return bind_in(1, FormalTerm[])
end

"""
    relational_functionality_formula(sig::OperationSignature, rel_schema::FormalFormula) -> FormalFormula

Formula:
`∀x_1∈S_1, ..., ∀x_n∈S_n, ∀y_1∈T, ∀y_2∈T, (M_ω(x_1,...,x_n,y_1) ∧ M_ω(x_1,...,x_n,y_2)) ⇒ y_1 =_T y_2`.
"""
function relational_functionality_formula(sig::OperationSignature, rel_schema::FormalFormula)
    verify_relation_schema_domains(sig, rel_schema)
    in_sorts = sig.input_sorts
    T_sym = sig.output_sort.symbol
    function bind_in(idx::Int, xs::Vector{FormalTerm})
        if idx > length(in_sorts)
            return forall_in(T_sym, y1 ->
                forall_in(T_sym, y2 ->
                    implies_formula(
                        and_formula(
                            instantiate_relation_schema(rel_schema, xs, y1),
                            instantiate_relation_schema(rel_schema, xs, y2)
                        ),
                        element_equality_formula(T_sym, y1, y2)
                    )
                )
            )
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_in(idx + 1, vcat(xs, FormalTerm[x])))
    end
    return bind_in(1, FormalTerm[])
end

"""
    relational_respectfulness_formula(sig::OperationSignature, rel_schema::FormalFormula) -> FormalFormula

Input compatibility modulo setoid equality:
- For arity 0: coincides with `relational_functionality_formula`.
- For arity n ≥ 1:
  `∀x_1∈S_1,...,∀x_n∈S_n, ∀x'_1∈S_1,...,∀x'_n∈S_n, ∀y∈T, ∀y'∈T,`
  `  ((x_1 =_{S_1} x'_1 ∧ ... ∧ x_n =_{S_n} x'_n) ∧ (M_ω(x_1,...,x_n,y) ∧ M_ω(x'_1,...,x'_n,y'))) ⇒ y =_T y'`.
"""
function relational_respectfulness_formula(sig::OperationSignature, rel_schema::FormalFormula)
    verify_relation_schema_domains(sig, rel_schema)
    in_sorts = sig.input_sorts
    n = length(in_sorts)
    if n == 0
        return relational_functionality_formula(sig, rel_schema)
    end
    T_sym = sig.output_sort.symbol
    function bind_x(idx::Int, xs::Vector{FormalTerm})
        if idx > n
            return bind_xp(1, xs, FormalTerm[])
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_x(idx + 1, vcat(xs, FormalTerm[x])))
    end
    function bind_xp(idx::Int, xs::Vector{FormalTerm}, xps::Vector{FormalTerm})
        if idx > n
            return forall_in(T_sym, y ->
                forall_in(T_sym, yp -> begin
                    eqs = [element_equality_formula(in_sorts[i].symbol, xs[i], xps[i]) for i in 1:n]
                    eq_conj = foldl((a, b) -> and_formula(a, b), eqs)
                    rel_conj = and_formula(
                        instantiate_relation_schema(rel_schema, xs, y),
                        instantiate_relation_schema(rel_schema, xps, yp)
                    )
                    implies_formula(and_formula(eq_conj, rel_conj), element_equality_formula(T_sym, y, yp))
                end)
            )
        end
        return forall_in(in_sorts[idx].symbol, xp -> bind_xp(idx + 1, xs, vcat(xps, FormalTerm[xp])))
    end
    return bind_x(1, FormalTerm[])
end

# ---------------------------------------------------------------------------
# Candidate vs Qualified Relational Operation Types
# ---------------------------------------------------------------------------

"""
    RelationalOperationCandidate

An unqualified candidate relational operation with explicit unresolved obligations.
Cannot be used as a qualified `UniversalOperation` in algebraic terms or derivations.
"""
struct RelationalOperationCandidate
    key::String
    name::String
    signature::OperationSignature
    rel_schema::FormalFormula
    missing_obligations::Vector{Symbol}
    status::Symbol
end

function relational_operation_candidate(key::String, name::String,
        sig::OperationSignature, rel_schema::FormalFormula;
        missing_obligations::Vector{Symbol} = Symbol[:totality, :functionality, :respectfulness])
    verify_relation_schema_domains(sig, rel_schema)
    return RelationalOperationCandidate(key, name, sig, rel_schema, copy(missing_obligations), :candidate)
end

"""
    RelationalOperation

A qualified functional-relation mathematical operation `ω : S_1 × ... × S_n → T`
backed by a frozen SetSemantics `rel_schema` and verified `AlgebraicEvidence` for:
- totality (`∀x, ∃y, M_ω(x, y)`),
- functionality modulo equality (`M_ω(x, y_1) ∧ M_ω(x, y_2) ⇒ y_1 =_T y_2`),
- input compatibility / respectfulness (`x = x' ∧ M_ω(x, y) ∧ M_ω(x', y') ⇒ y =_T y'`).

Note: `RelationalOperation` is a setoid-extensional relational operation, NOT a
`MapDeclaration` or representative-choosing function.
"""
struct RelationalOperation
    key::String
    name::String
    signature::OperationSignature
    rel_schema::FormalFormula
    totality::AlgebraicEvidence
    functionality::AlgebraicEvidence
    respectfulness::AlgebraicEvidence
    theory_digest::String

    function RelationalOperation(::_AlgebraToken, key::String, name::String,
            signature::OperationSignature, rel_schema::FormalFormula,
            totality::AlgebraicEvidence, functionality::AlgebraicEvidence,
            respectfulness::AlgebraicEvidence, theory_digest::String)
        return new(key, name, signature, rel_schema, totality, functionality, respectfulness, theory_digest)
    end
end

operation_signature(op::RelationalOperation) = op.signature
operation_key(op::RelationalOperation) = op.key
arity(op::RelationalOperation) = arity(op.signature)

const UniversalOperation = Union{NullaryOperation, UnaryOperation, BinaryOperation, HeterogeneousBinaryOperation, TernaryOperation, RelationalOperation}

"""
    qualify_relational_operation(theory::TheorySnapshot, key::String, name::String,
        sig::OperationSignature, rel_schema::FormalFormula,
        totality_ev::AlgebraicEvidence, functionality_ev::AlgebraicEvidence,
        respectfulness_ev::AlgebraicEvidence) -> RelationalOperation

Verify all carriers, schema domains, and totality/functionality/respectfulness
evidences against `theory`, returning a qualified `RelationalOperation`.
"""
function qualify_relational_operation(theory::TheorySnapshot, key::String, name::String,
        sig::OperationSignature, rel_schema::FormalFormula,
        totality_ev::AlgebraicEvidence, functionality_ev::AlgebraicEvidence,
        respectfulness_ev::AlgebraicEvidence)
    for (i, c) in enumerate(sig.input_sorts)
        _verify_carrier_in_theory(theory, c, "RelationalOperation '$(key)' input carrier $(i)")
    end
    _verify_carrier_in_theory(theory, sig.output_sort, "RelationalOperation '$(key)' output carrier")
    verify_relation_schema_domains(sig, rel_schema)
    _verify_evidence(theory, totality_ev, relational_totality_formula(sig, rel_schema),
        "RelationalOperation '$(key)' totality")
    _verify_evidence(theory, functionality_ev, relational_functionality_formula(sig, rel_schema),
        "RelationalOperation '$(key)' functionality")
    _verify_evidence(theory, respectfulness_ev, relational_respectfulness_formula(sig, rel_schema),
        "RelationalOperation '$(key)' respectfulness")
    return RelationalOperation(_AlgebraToken(), key, name, sig, rel_schema,
        totality_ev, functionality_ev, respectfulness_ev, string(theory_digest(theory)))
end

"""
    operation_graph_schema(op) -> FormalFormula

Extract the frozen mathematical graph relation schema `M_ω(x_1,...,x_n,y)` for any
`UniversalOperation` (map-based or relational).
"""
function operation_graph_schema(op::RelationalOperation)
    return op.rel_schema
end

function operation_graph_schema(op::NullaryOperation)
    sig = operation_signature(op)
    T_sing = op.singleton.carrier.symbol
    S_sym = op.carrier.symbol
    return build_relation_schema(sig, y ->
        exists_in(T_sing, tw -> element_equality_formula(S_sym, y, apply_term(op.op_sym, tw)))
    )
end

function operation_graph_schema(op::UnaryOperation)
    sig = operation_signature(op)
    T_sym = op.target_carrier.symbol
    return build_relation_schema(sig, (x, y) ->
        element_equality_formula(T_sym, y, apply_term(op.op_sym, x))
    )
end

function operation_graph_schema(op::Union{BinaryOperation, HeterogeneousBinaryOperation})
    sig = operation_signature(op)
    A_sym = sig.input_sorts[1].symbol
    B_sym = sig.input_sorts[2].symbol
    T_sym = sig.output_sort.symbol
    P_sym = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym; p2 = op.presentation.proj2_sym
    return build_relation_schema(sig, (x1, x2, y) ->
        exists_in(P_sym, p ->
            and_formula(
                and_formula(
                    element_equality_formula(A_sym, apply_term(p1, p), x1),
                    element_equality_formula(B_sym, apply_term(p2, p), x2)
                ),
                element_equality_formula(T_sym, y, apply_term(op.op_sym, p))
            )
        )
    )
end

function operation_graph_schema(op::TernaryOperation)
    sig = operation_signature(op)
    A_sym, B_sym, C_sym = (c.symbol for c in sig.input_sorts)
    T_sym = sig.output_sort.symbol
    P_sym = op.presentation.product_carrier.symbol
    p1, p2, p3 = op.presentation.proj_syms
    return build_relation_schema(sig, (x1, x2, x3, y) ->
        exists_in(P_sym, p ->
            and_formula(
                and_formula(
                    element_equality_formula(A_sym, apply_term(p1, p), x1),
                    and_formula(
                        element_equality_formula(B_sym, apply_term(p2, p), x2),
                        element_equality_formula(C_sym, apply_term(p3, p), x3)
                    )
                ),
                element_equality_formula(T_sym, y, apply_term(op.op_sym, p))
            )
        )
    )
end

# ---------------------------------------------------------------------------
# JMC-GEN2B-B: Output Saturation of Functional Relations
# ---------------------------------------------------------------------------

"""
    saturated_relation_schema(sig::OperationSignature, rel_schema::FormalFormula) -> FormalFormula

Construct the output-saturated functional relation schema `M̄`:
`M̄(x_1, ..., x_n, y)  ⇔  ∃v∈T, M(x_1, ..., x_n, v) ∧ v =_T y`.
"""
function saturated_relation_schema(sig::OperationSignature, rel_schema::FormalFormula)
    verify_relation_schema_domains(sig, rel_schema)
    T_sym = sig.output_sort.symbol
    return build_relation_schema(sig, (args...) -> begin
        xs = FormalTerm[args[1:end-1]...]
        y = args[end]
        exists_in(T_sym, v ->
            and_formula(
                instantiate_relation_schema(rel_schema, xs, v),
                element_equality_formula(T_sym, v, y)
            )
        )
    end)
end

"""
    relational_output_saturation_formula(sig::OperationSignature, rel_schema::FormalFormula) -> FormalFormula

Formula:
`∀x_1∈S_1,...,∀x_n∈S_n, ∀y_1∈T, ∀y_2∈T, (M(x_1,...,x_n,y_1) ∧ y_1 =_T y_2) ⇒ M(x_1,...,x_n,y_2)`.
"""
function relational_output_saturation_formula(sig::OperationSignature, rel_schema::FormalFormula)
    verify_relation_schema_domains(sig, rel_schema)
    in_sorts = sig.input_sorts
    T_sym = sig.output_sort.symbol
    function bind_in(idx::Int, xs::Vector{FormalTerm})
        if idx > length(in_sorts)
            return forall_in(T_sym, y1 ->
                forall_in(T_sym, y2 ->
                    implies_formula(
                        and_formula(
                            instantiate_relation_schema(rel_schema, xs, y1),
                            element_equality_formula(T_sym, y1, y2)
                        ),
                        instantiate_relation_schema(rel_schema, xs, y2)
                    )
                )
            )
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_in(idx + 1, vcat(xs, FormalTerm[x])))
    end
    return bind_in(1, FormalTerm[])
end

"""
    relational_graph_inclusion_formula(sig::OperationSignature,
        raw_schema::FormalFormula, sat_schema::FormalFormula) -> FormalFormula

Formula: `∀x_1∈S_1,...,∀x_n∈S_n, ∀y∈T, M(x, y) ⇒ M̄(x, y)`.
"""
function relational_graph_inclusion_formula(sig::OperationSignature,
        raw_schema::FormalFormula, sat_schema::FormalFormula)
    verify_relation_schema_domains(sig, raw_schema)
    verify_relation_schema_domains(sig, sat_schema)
    in_sorts = sig.input_sorts
    T_sym = sig.output_sort.symbol
    function bind_in(idx::Int, xs::Vector{FormalTerm})
        if idx > length(in_sorts)
            return forall_in(T_sym, y ->
                implies_formula(
                    instantiate_relation_schema(raw_schema, xs, y),
                    instantiate_relation_schema(sat_schema, xs, y)
                )
            )
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_in(idx + 1, vcat(xs, FormalTerm[x])))
    end
    return bind_in(1, FormalTerm[])
end

"""
    relational_same_value_formula(sig::OperationSignature,
        raw_schema::FormalFormula, sat_schema::FormalFormula) -> FormalFormula

Formula: `∀x_1∈S_1,...,∀x_n∈S_n, ∀y∈T, ∀y'∈T, (M̄(x, y) ∧ M(x, y')) ⇒ y =_T y'`.
Expresses that `M` and `M̄` define the exact same equivalence-class-valued operation
without claiming `M` and `M̄` are pointwise logically equivalent.
"""
function relational_same_value_formula(sig::OperationSignature,
        raw_schema::FormalFormula, sat_schema::FormalFormula)
    verify_relation_schema_domains(sig, raw_schema)
    verify_relation_schema_domains(sig, sat_schema)
    in_sorts = sig.input_sorts
    T_sym = sig.output_sort.symbol
    function bind_in(idx::Int, xs::Vector{FormalTerm})
        if idx > length(in_sorts)
            return forall_in(T_sym, y ->
                forall_in(T_sym, yp ->
                    implies_formula(
                        and_formula(
                            instantiate_relation_schema(sat_schema, xs, y),
                            instantiate_relation_schema(raw_schema, xs, yp)
                        ),
                        element_equality_formula(T_sym, y, yp)
                    )
                )
            )
        end
        return forall_in(in_sorts[idx].symbol, x -> bind_in(idx + 1, vcat(xs, FormalTerm[x])))
    end
    return bind_in(1, FormalTerm[])
end

"""
    prove_saturated_relation_properties(theory::TheorySnapshot, op::RelationalOperation;
        key_prefix::String = "gen2b.sat.<op>")
        -> NamedTuple

For any qualified `RelationalOperation` `op` with relation `M`, constructs its
output-saturated relation `M̄(x, y) ⇔ ∃v∈T, M(x, v) ∧ v =_T y` and generates
`KernelChecked` theorems proving:
1. `totality` of `M̄`
2. `respectfulness` of `M̄`
3. `functionality` of `M̄`
4. `output_saturation` of `M̄`
5. `graph_inclusion`: `M(x, y) ⇒ M̄(x, y)`
6. `same_value`: `M̄(x, y) ∧ M(x, y') ⇒ y =_T y'`
Returns `(theory, sat_op, totality, functionality, respectfulness, output_saturation, graph_inclusion, same_value)`.
"""
function prove_saturated_relation_properties(theory::TheorySnapshot, op::RelationalOperation;
        key_prefix::String = "gen2b.sat.$(operation_key(op))")
    sig = op.signature
    n = arity(sig)
    T_car = sig.output_sort
    M_raw = op.rel_schema
    M_sat = saturated_relation_schema(sig, M_raw)

    # 1. Totality of M̄
    tot_target = relational_totality_formula(sig, M_sat)
    t1, tot_thm = let
        prems = (_premise_for(op.totality), AdmissionAssumptionPremise(T_car.refl_ref))
        b = _CertBuilder()
        next_h = 3
        xs = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = tot_target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("st_x$(i)", ObjectKind)
            push!(xs, xi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        ex_y_f = cur_f
        v = ParameterTerm("st_v", ObjectKind)
        mv_h = next_h + 1
        tot_n = _hyp!(b, 1)
        for xi in xs; tot_n = _forall_elim!(b, tot_n, xi); end
        v_eq_v = _eq_refl!(b, _hyp!(b, 2), v)
        conj = _and_intro!(b, _hyp!(b, mv_h), v_eq_v)
        ex_v_f = substitute_bound(ex_y_f.body, v)
        n_v = _exists_intro!(b, ex_v_f, v, conj)
        n_y = _exists_intro!(b, ex_y_f, v, n_v)
        body = _exists_elim!(b, tot_n, v, n_y)
        for i in n:-1:1
            body = _forall_intro!(b, fa_fs[i], xs[i], body)
        end
        declare_theorem(theory, "$(key_prefix).totality", "Saturated totality for $(op.key)",
            tot_target, checked_proof(theory, tot_target, prems, _finish(b, body)))
    end

    # 2. Functionality of M̄
    func_target = relational_functionality_formula(sig, M_sat)
    t2, func_thm = let
        prems = (
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            _premise_for(op.functionality)
        )
        b = _CertBuilder()
        next_h = 4
        xs = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = func_target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("sf_x$(i)", ObjectKind)
            push!(xs, xi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        fa_y1 = cur_f; y1 = ParameterTerm("sf_y1", ObjectKind); next_h += 1
        fa_y2 = substitute_bound(fa_y1.body, y1); y2 = ParameterTerm("sf_y2", ObjectKind); next_h += 1
        imp_f = substitute_bound(fa_y2.body, y2)
        ant_h = next_h; next_h += 1
        v1 = ParameterTerm("sf_v1", ObjectKind); c1_h = next_h + 1; next_h += 2
        v2 = ParameterTerm("sf_v2", ObjectKind); c2_h = next_h + 1; next_h += 2
        fn = _hyp!(b, 3)
        for xi in xs; fn = _forall_elim!(b, fn, xi); end
        fn = _forall_elim!(b, _forall_elim!(b, fn, v1), v2)
        v1_eq_v2 = _imp_elim!(b, fn, _and_intro!(b, _and_l!(b, _hyp!(b, c1_h)), _and_l!(b, _hyp!(b, c2_h))))
        y1_eq_y2 = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (y1, v1, :sym, _and_r!(b, _hyp!(b, c1_h))),
            (v1, v2, v1_eq_v2),
            (v2, y2, _and_r!(b, _hyp!(b, c2_h)))
        ])
        body = _exists_elim!(b, _and_l!(b, _hyp!(b, ant_h)), v1,
            _exists_elim!(b, _and_r!(b, _hyp!(b, ant_h)), v2, y1_eq_y2))
        body = _forall_intro!(b, fa_y1, y1, _forall_intro!(b, fa_y2, y2, _imp_intro!(b, imp_f.antecedent, body)))
        for i in n:-1:1
            body = _forall_intro!(b, fa_fs[i], xs[i], body)
        end
        declare_theorem(t1, "$(key_prefix).functionality", "Saturated functionality for $(op.key)",
            func_target, checked_proof(t1, func_target, prems, _finish(b, body)))
    end

    # 3. Respectfulness of M̄
    resp_target = relational_respectfulness_formula(sig, M_sat)
    t3, resp_thm = if n == 0
        prems = (TheoremPremise(declaration_ref(func_thm)),)
        b = _CertBuilder()
        declare_theorem(t2, "$(key_prefix).respectfulness", "Saturated respectfulness for $(op.key)",
            resp_target, checked_proof(t2, resp_target, prems, _finish(b, _hyp!(b, 1))))
    else
        prems = (
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            _premise_for(op.respectfulness)
        )
        b = _CertBuilder()
        next_h = 4
        xs = ParameterTerm[]; xps = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = resp_target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("sr_x$(i)", ObjectKind)
            push!(xs, xi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        for i in 1:n
            push!(fa_fs, cur_f)
            xpi = ParameterTerm("sr_xp$(i)", ObjectKind)
            push!(xps, xpi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xpi)
        end
        fa_y = cur_f; y = ParameterTerm("sr_y", ObjectKind); next_h += 1
        fa_yp = substitute_bound(fa_y.body, y); yp = ParameterTerm("sr_yp", ObjectKind); next_h += 1
        imp_f = substitute_bound(fa_yp.body, yp)
        ant_h = next_h; next_h += 1
        v1 = ParameterTerm("sr_v1", ObjectKind); c1_h = next_h + 1; next_h += 2
        v2 = ParameterTerm("sr_v2", ObjectKind); c2_h = next_h + 1; next_h += 2
        eqs_n = _and_l!(b, _hyp!(b, ant_h))
        rels_n = _and_r!(b, _hyp!(b, ant_h))
        rn = _hyp!(b, 3)
        for xi in xs; rn = _forall_elim!(b, rn, xi); end
        for xpi in xps; rn = _forall_elim!(b, rn, xpi); end
        rn = _forall_elim!(b, _forall_elim!(b, rn, v1), v2)
        v1_eq_v2 = _imp_elim!(b, rn, _and_intro!(b, eqs_n,
            _and_intro!(b, _and_l!(b, _hyp!(b, c1_h)), _and_l!(b, _hyp!(b, c2_h)))))
        y_eq_yp = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (y, v1, :sym, _and_r!(b, _hyp!(b, c1_h))),
            (v1, v2, v1_eq_v2),
            (v2, yp, _and_r!(b, _hyp!(b, c2_h)))
        ])
        body = _exists_elim!(b, _and_l!(b, rels_n), v1,
            _exists_elim!(b, _and_r!(b, rels_n), v2, y_eq_yp))
        body = _forall_intro!(b, fa_y, y, _forall_intro!(b, fa_yp, yp, _imp_intro!(b, imp_f.antecedent, body)))
        all_p = vcat(xs, xps)
        for i in length(all_p):-1:1
            body = _forall_intro!(b, fa_fs[i], all_p[i], body)
        end
        declare_theorem(t2, "$(key_prefix).respectfulness", "Saturated respectfulness for $(op.key)",
            resp_target, checked_proof(t2, resp_target, prems, _finish(b, body)))
    end

    # 4. Output saturation of M̄
    sat_target = relational_output_saturation_formula(sig, M_sat)
    t4, sat_thm = let
        prems = (AdmissionAssumptionPremise(T_car.trans_ref),)
        b = _CertBuilder()
        next_h = 2
        xs = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = sat_target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("so_x$(i)", ObjectKind)
            push!(xs, xi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        fa_y1 = cur_f; y1 = ParameterTerm("so_y1", ObjectKind); next_h += 1
        fa_y2 = substitute_bound(fa_y1.body, y1); y2 = ParameterTerm("so_y2", ObjectKind); next_h += 1
        imp_f = substitute_bound(fa_y2.body, y2)
        ant_h = next_h; next_h += 1
        v = ParameterTerm("so_v", ObjectKind); cv_h = next_h + 1
        v_eq_y2 = _eq_trans!(b, _hyp!(b, 1), v, y1, y2, _and_r!(b, _hyp!(b, cv_h)), _and_r!(b, _hyp!(b, ant_h)))
        conj = _and_intro!(b, _and_l!(b, _hyp!(b, cv_h)), v_eq_y2)
        n_ex = _exists_intro!(b, imp_f.consequent, v, conj)
        body = _exists_elim!(b, _and_l!(b, _hyp!(b, ant_h)), v, n_ex)
        body = _forall_intro!(b, fa_y1, y1, _forall_intro!(b, fa_y2, y2, _imp_intro!(b, imp_f.antecedent, body)))
        for i in n:-1:1
            body = _forall_intro!(b, fa_fs[i], xs[i], body)
        end
        declare_theorem(t3, "$(key_prefix).output_saturation", "Output saturation for $(op.key)",
            sat_target, checked_proof(t3, sat_target, prems, _finish(b, body)))
    end

    # 5. Graph inclusion M(x, y) ⇒ M̄(x, y)
    incl_target = relational_graph_inclusion_formula(sig, M_raw, M_sat)
    t5, incl_thm = let
        prems = (AdmissionAssumptionPremise(T_car.refl_ref),)
        b = _CertBuilder()
        next_h = 2
        xs = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = incl_target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("si_x$(i)", ObjectKind)
            push!(xs, xi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        fa_y = cur_f; y = ParameterTerm("si_y", ObjectKind); next_h += 1
        imp_f = substitute_bound(fa_y.body, y)
        ant_h = next_h
        conj = _and_intro!(b, _hyp!(b, ant_h), _eq_refl!(b, _hyp!(b, 1), y))
        body = _forall_intro!(b, fa_y, y, _imp_intro!(b, imp_f.antecedent, _exists_intro!(b, imp_f.consequent, y, conj)))
        for i in n:-1:1
            body = _forall_intro!(b, fa_fs[i], xs[i], body)
        end
        declare_theorem(t4, "$(key_prefix).graph_inclusion", "Graph inclusion M => M_bar for $(op.key)",
            incl_target, checked_proof(t4, incl_target, prems, _finish(b, body)))
    end

    # 6. Same equivalence-class value: M̄(x, y) ∧ M(x, y') ⇒ y =_T y'
    same_target = relational_same_value_formula(sig, M_raw, M_sat)
    t6, same_thm = let
        prems = (
            AdmissionAssumptionPremise(T_car.sym_ref),
            AdmissionAssumptionPremise(T_car.trans_ref),
            _premise_for(op.functionality)
        )
        b = _CertBuilder()
        next_h = 4
        xs = ParameterTerm[]; fa_fs = FormalFormula[]; cur_f = same_target
        for i in 1:n
            push!(fa_fs, cur_f)
            xi = ParameterTerm("sv_x$(i)", ObjectKind)
            push!(xs, xi); next_h += 1
            cur_f = substitute_bound(cur_f.body, xi)
        end
        fa_y = cur_f; y = ParameterTerm("sv_y", ObjectKind); next_h += 1
        fa_yp = substitute_bound(fa_y.body, y); yp = ParameterTerm("sv_yp", ObjectKind); next_h += 1
        imp_f = substitute_bound(fa_yp.body, yp)
        ant_h = next_h; next_h += 1
        v = ParameterTerm("sv_v", ObjectKind); cv_h = next_h + 1
        fn = _hyp!(b, 3)
        for xi in xs; fn = _forall_elim!(b, fn, xi); end
        fn = _forall_elim!(b, _forall_elim!(b, fn, v), yp)
        v_eq_yp = _imp_elim!(b, fn, _and_intro!(b, _and_l!(b, _hyp!(b, cv_h)), _and_r!(b, _hyp!(b, ant_h))))
        y_eq_yp = _eq_chain!(b, _hyp!(b, 2), _hyp!(b, 1), [
            (y, v, :sym, _and_r!(b, _hyp!(b, cv_h))),
            (v, yp, v_eq_yp)
        ])
        body = _exists_elim!(b, _and_l!(b, _hyp!(b, ant_h)), v, y_eq_yp)
        body = _forall_intro!(b, fa_y, y, _forall_intro!(b, fa_yp, yp, _imp_intro!(b, imp_f.antecedent, body)))
        for i in n:-1:1
            body = _forall_intro!(b, fa_fs[i], xs[i], body)
        end
        declare_theorem(t5, "$(key_prefix).same_value", "Same equivalence-class value for $(op.key)",
            same_target, checked_proof(t5, same_target, prems, _finish(b, body)))
    end

    sat_op = qualify_relational_operation(t6, "$(key_prefix).op", "Saturated $(op.name)",
        sig, M_sat, tot_thm, func_thm, resp_thm)
    return (theory=t6, sat_op=sat_op, totality=tot_thm, functionality=func_thm,
        respectfulness=resp_thm, output_saturation=sat_thm,
        graph_inclusion=incl_thm, same_value=same_thm)
end
