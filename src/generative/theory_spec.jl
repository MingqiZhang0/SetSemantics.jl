# GEN0-B: Definition-Driven Mathematical Theory Specification & Verified Law Registration.
#
# Completely structure-name-agnostic: works for any user-defined carriers, operations,
# axioms, and theorems admitted in a SetSemantics `TheorySnapshot`.
# Every `EquationalLaw` is verified against `theory` via `_verify_evidence` so no
# unverified rewrite rule can ever gain mathematical authority.

struct EquationalLaw
    name::String
    evidence::AlgebraicEvidence
    variables::Vector{AlgVar}
    lhs::AlgTerm
    rhs::AlgTerm
    conditions::Vector{Pair{AlgTerm, AlgTerm}}
    bidirectional::Bool
    formula::FormalFormula

    function EquationalLaw(::_AlgebraToken, name::String, evidence::AlgebraicEvidence,
            variables::Vector{AlgVar}, lhs::AlgTerm, rhs::AlgTerm,
            conditions::Vector{Pair{AlgTerm, AlgTerm}}, bidirectional::Bool,
            formula::FormalFormula)
        return new(name, evidence, variables, lhs, rhs, conditions, bidirectional, formula)
    end
end

"""
    register_equational_law(theory, name, evidence, lhs, rhs; conditions=Pair{AlgTerm,AlgTerm}[], bidirectional=true)
        -> EquationalLaw

Register an existing `Axiom` or `Theorem` from `theory` as a verified `EquationalLaw`.
Strictly checks that:
1. `lhs` and `rhs` have the same output sort, and each condition pair has matching sorts.
2. `evidence` is admitted in `theory`.
3. `canonicalize(statement(evidence)) == canonicalize(elaborate_conditional_term_equation(conditions, lhs, rhs))`.
"""
function register_equational_law(theory::TheorySnapshot, name::String,
        evidence::AlgebraicEvidence, lhs::AlgTerm, rhs::AlgTerm;
        conditions::AbstractVector{<:Pair{<:AlgTerm, <:AlgTerm}} = Pair{AlgTerm, AlgTerm}[],
        bidirectional::Bool = true)
    conds = Pair{AlgTerm, AlgTerm}[cl => cr for (cl, cr) in conditions]
    expected = elaborate_conditional_term_equation(conds, lhs, rhs)
    _verify_evidence(theory, evidence, expected, "EquationalLaw '$(name)'")
    vars = AlgVar[]
    seen = Dict{String, AlgebraicCarrier}()
    for (cl, cr) in conds
        _collect_vars!(vars, seen, cl)
        _collect_vars!(vars, seen, cr)
    end
    _collect_vars!(vars, seen, lhs)
    _collect_vars!(vars, seen, rhs)
    return EquationalLaw(_AlgebraToken(), name, evidence, vars, lhs, rhs, conds, bidirectional, expected)
end

"""
    declare_equational_law(theory, key, name, lhs, rhs; conditions=Pair{AlgTerm,AlgTerm}[], bidirectional=true)
        -> (TheorySnapshot, EquationalLaw)

Declare a new equational (or conditional equational) axiom in `theory` and immediately
return the verified `EquationalLaw`.
"""
function declare_equational_law(theory::TheorySnapshot, key::String, name::String,
        lhs::AlgTerm, rhs::AlgTerm;
        conditions::AbstractVector{<:Pair{<:AlgTerm, <:AlgTerm}} = Pair{AlgTerm, AlgTerm}[],
        bidirectional::Bool = true)
    conds = Pair{AlgTerm, AlgTerm}[cl => cr for (cl, cr) in conditions]
    formula = elaborate_conditional_term_equation(conds, lhs, rhs)
    t1, ax = declare_axiom(theory, key, name, formula)
    law = register_equational_law(t1, name, ax, lhs, rhs; conditions=conds, bidirectional=bidirectional)
    return t1, law
end

struct GenerativeTheorySpec
    theory::TheorySnapshot
    carriers::Vector{AlgebraicCarrier}
    operations::Vector{UniversalOperation}
    laws::Vector{EquationalLaw}

    function GenerativeTheorySpec(::_AlgebraToken, theory::TheorySnapshot,
            carriers::Vector{AlgebraicCarrier},
            operations::Vector{UniversalOperation},
            laws::Vector{EquationalLaw})
        return new(theory, carriers, operations, laws)
    end
end

function _verify_universal_op_in_theory(theory::TheorySnapshot, op::UniversalOperation, label::String)
    if op isa BinaryOperation
        _verify_binary_op_in_theory(theory, op, label)
    elseif op isa HeterogeneousBinaryOperation
        _verify_het_binary_op_in_theory(theory, op, label)
    elseif op isa UnaryOperation
        _verify_carrier_in_theory(theory, op.source_carrier, "$(label) source")
        _verify_carrier_in_theory(theory, op.target_carrier, "$(label) target")
        _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, op.source_carrier.decl, op.target_carrier.decl, label)
    elseif op isa NullaryOperation
        _verify_carrier_in_theory(theory, op.singleton.carrier, "$(label) singleton")
        _verify_carrier_in_theory(theory, op.carrier, "$(label) target")
        _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, op.singleton.carrier.decl, op.carrier.decl, label)
        _verify_evidence(theory, op.singleton.nonempty, statement(op.singleton.nonempty), "$(label) singleton.nonempty")
        _verify_evidence(theory, op.singleton.unique, statement(op.singleton.unique), "$(label) singleton.unique")
    elseif op isa RelationalOperation
        for (i, c) in enumerate(op.signature.input_sorts)
            _verify_carrier_in_theory(theory, c, "$(label) relational input $(i)")
        end
        _verify_carrier_in_theory(theory, op.signature.output_sort, "$(label) relational output")
        _verify_evidence(theory, op.totality, relational_totality_formula(op.signature, op.rel_schema), "$(label) totality")
        _verify_evidence(theory, op.functionality, relational_functionality_formula(op.signature, op.rel_schema), "$(label) functionality")
        _verify_evidence(theory, op.respectfulness, relational_respectfulness_formula(op.signature, op.rel_schema), "$(label) respectfulness")
    elseif op isa TernaryOperation
        for c in op.presentation.carriers
            _verify_carrier_in_theory(theory, c, "$(label) input carrier")
        end
        _verify_carrier_in_theory(theory, op.presentation.product_carrier, "$(label) product carrier")
        _verify_carrier_in_theory(theory, op.output_carrier, "$(label) output carrier")
        _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, op.presentation.product_carrier.decl, op.output_carrier.decl, label)
        _verify_evidence(theory, op.presentation.pair_exists, statement(op.presentation.pair_exists), "$(label) pair_exists")
        _verify_evidence(theory, op.presentation.pair_unique, statement(op.presentation.pair_unique), "$(label) pair_unique")
    end
    return op
end

"""
    generative_theory_spec(theory, carriers, operations, laws) -> GenerativeTheorySpec

Construct a verified, structure-name-agnostic `GenerativeTheorySpec` bound to `theory`.
Re-verifies every carrier, operation, and `EquationalLaw` against `theory`.
"""
function generative_theory_spec(theory::TheorySnapshot,
        carriers::AbstractVector,
        operations::AbstractVector,
        laws::AbstractVector)
    for c in carriers
        _verify_carrier_in_theory(theory, c, "GenerativeTheorySpec carrier")
    end
    for op in operations
        _verify_universal_op_in_theory(theory, op, "GenerativeTheorySpec operation $(operation_key(op))")
    end
    for law in laws
        _verify_evidence(theory, law.evidence, law.formula, "GenerativeTheorySpec law '$(law.name)'")
    end
    return GenerativeTheorySpec(_AlgebraToken(), theory,
        AlgebraicCarrier[c for c in carriers],
        UniversalOperation[op for op in operations],
        EquationalLaw[l for l in laws])
end
