# Stage ALG0: Algebraic carriers and binary operations via Abstract Setoid Product Presentation.
#
# In SetSemantics v0.3 RC, `map_candidate` requires admitted `SetDeclaration` endpoints
# (`DeclarationRef`), whereas `ProductSetTerm` is a `FormalTerm` rather than a `SetDeclaration`.
# Therefore, `Algebra.jl` Phase 1 represents a binary operation μ : S × S → S using an explicit
# Abstract Setoid Product Presentation:
#   - Carrier set S (SetDeclaration with explicit setoid obligations)
#   - Product presentation carrier P (SetDeclaration with explicit setoid obligations)
#   - Total projections p1 : P → S, p2 : P → S (MapDeclaration with respectfulness)
#   - Total operation map mu : P → S (MapDeclaration with respectfulness)
#   - Explicit product presentation axioms:
#       pair_exists : ∀a∈S, ∀b∈S, ∃p∈P, p1(p) =_S a ∧ p2(p) =_S b
#       pair_unique : ∀p∈P, ∀q∈P, (p1(p) =_S p1(q) ∧ p2(p) =_S p2(q)) ⇒ p =_P q
#
# P is NOT falsely claimed to be a ZFC-constructed Cartesian product; its presentation axioms
# are explicitly declared as Axioms in the TheorySnapshot and tracked by SetSemantics provenance.

struct AlgebraicCarrier
    decl::SetDeclaration
    symbol::FormalTerm
    refl_ref::Any
    sym_ref::Any
    trans_ref::Any
end

struct ProductPresentation
    carrier::AlgebraicCarrier
    product_carrier::AlgebraicCarrier
    proj1::MapDeclaration
    proj2::MapDeclaration
    proj1_sym::FormalTerm
    proj2_sym::FormalTerm
    proj1_resp_ref::Any
    proj2_resp_ref::Any
    pair_exists::Axiom
    pair_unique::Axiom
end

struct BinaryOperation
    presentation::ProductPresentation
    carrier::AlgebraicCarrier
    op_map::MapDeclaration
    op_sym::FormalTerm
    op_resp_ref::Any
end

function _admit_set_with_setoid(theory::TheorySnapshot, key::String, name::String)
    cand = set_candidate(theory, key, name, ObjectKind)
    obs = Tuple(assume_obligation(theory, cand, first(o)) for o in required_obligations(cand))
    t_new, decl = admit_mathematical(theory, cand, obs)
    assumps = admission_assumption_refs(t_new, decl)
    refl_ref = only(filter(r -> r.label == "setoid.reflexivity", assumps))
    sym_ref = only(filter(r -> r.label == "setoid.symmetry", assumps))
    trans_ref = only(filter(r -> r.label == "setoid.transitivity", assumps))
    return t_new, AlgebraicCarrier(decl, formal_symbol(decl), refl_ref, sym_ref, trans_ref)
end

function _admit_total_map(theory::TheorySnapshot, key::String, name::String,
        src::SetDeclaration, tgt::SetDeclaration)
    cand = map_candidate(theory, key, name, src, src, tgt)
    obs = Tuple(assume_obligation(theory, cand, first(o)) for o in required_obligations(theory, cand))
    t_new, decl = admit_mathematical(theory, cand, obs)
    assumps = admission_assumption_refs(t_new, decl)
    resp_ref = only(filter(r -> r.label == "map.respectfulness", assumps))
    return t_new, decl, formal_symbol(decl), resp_ref
end

"""
    algebraic_carrier(theory::TheorySnapshot, key::String, name::String) -> (TheorySnapshot, AlgebraicCarrier)

Admit an abstract algebraic carrier set `S` into `theory` with explicit setoid equality assumptions.
"""
function algebraic_carrier(theory::TheorySnapshot, key::String, name::String)
    return _admit_set_with_setoid(theory, key, name)
end

"""
    product_existence_formula(S_sym, P_sym, p1_sym, p2_sym)

Formula: `∀a∈S, ∀b∈S, ∃p∈P, p1(p) =_S a ∧ p2(p) =_S b`.
"""
function product_existence_formula(S_sym::FormalTerm, P_sym::FormalTerm,
        p1_sym::FormalTerm, p2_sym::FormalTerm)
    return forall_in(S_sym, a ->
        forall_in(S_sym, b ->
            exists_in(P_sym, p ->
                and_formula(
                    element_equality_formula(S_sym, apply_term(p1_sym, p), a),
                    element_equality_formula(S_sym, apply_term(p2_sym, p), b)
                )
            )
        )
    )
end

"""
    product_uniqueness_formula(S_sym, P_sym, p1_sym, p2_sym)

Formula: `∀p∈P, ∀q∈P, (p1(p) =_S p1(q) ∧ p2(p) =_S p2(q)) ⇒ p =_P q`.
"""
function product_uniqueness_formula(S_sym::FormalTerm, P_sym::FormalTerm,
        p1_sym::FormalTerm, p2_sym::FormalTerm)
    return forall_in(P_sym, p ->
        forall_in(P_sym, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(S_sym, apply_term(p1_sym, p), apply_term(p1_sym, q)),
                    element_equality_formula(S_sym, apply_term(p2_sym, p), apply_term(p2_sym, q))
                ),
                element_equality_formula(P_sym, p, q)
            )
        )
    )
end

"""
    binary_operation(theory::TheorySnapshot, carrier::AlgebraicCarrier, prefix::String, name::String)
        -> (TheorySnapshot, BinaryOperation)

Admit a total, setoid-respectful binary operation `μ : S × S → S` via an explicit
Abstract Setoid Product Presentation `(P, p1, p2, μ_P, pair_exists, pair_unique)`.
"""
function binary_operation(theory::TheorySnapshot, carrier::AlgebraicCarrier,
        prefix::String, name::String)
    t1, P_carrier = _admit_set_with_setoid(theory, "$(prefix).P", "$(name) product presentation P")
    t2, p1, p1_sym, p1_resp = _admit_total_map(t1, "$(prefix).p1", "$(name) first projection p1", P_carrier.decl, carrier.decl)
    t3, p2, p2_sym, p2_resp = _admit_total_map(t2, "$(prefix).p2", "$(name) second projection p2", P_carrier.decl, carrier.decl)
    t4, mu, mu_sym, mu_resp = _admit_total_map(t3, "$(prefix).mu", "$(name) operation map mu", P_carrier.decl, carrier.decl)

    ex_f = product_existence_formula(carrier.symbol, P_carrier.symbol, p1_sym, p2_sym)
    t5, pair_ex = declare_axiom(t4, "$(prefix).pair_exists", "$(name) product presentation existence", ex_f)

    un_f = product_uniqueness_formula(carrier.symbol, P_carrier.symbol, p1_sym, p2_sym)
    t6, pair_un = declare_axiom(t5, "$(prefix).pair_unique", "$(name) product presentation uniqueness", un_f)

    pres = ProductPresentation(carrier, P_carrier, p1, p2, p1_sym, p2_sym, p1_resp, p2_resp, pair_ex, pair_un)
    op = BinaryOperation(pres, carrier, mu, mu_sym, mu_resp)
    return t6, op
end
