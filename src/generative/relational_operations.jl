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
    end
    return t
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
            _subst_schema_term(f.carrier, env, depth, ctx))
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
    error("Unsupported formula node in _subst_schema_formula: $(typeof(f))")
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
