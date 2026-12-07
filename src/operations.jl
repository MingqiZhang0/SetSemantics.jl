# Stage ALG0 & ALG-C: Algebraic carriers and binary operations via Abstract Setoid Product Presentation.
#
# In SetSemantics v0.3 RC, `map_candidate` requires admitted `SetDeclaration` endpoints
# (`DeclarationRef`), whereas `ProductSetTerm` is a `FormalTerm` rather than a `SetDeclaration`.
# Therefore, `Algebra.jl` represents a binary operation μ : S × S → S using an explicit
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
#
# ALG-C02: Qualified algebraic descriptors use an internal `_AlgebraToken` inner constructor so
# that public Julia type constructors cannot bypass mathematical qualification checks.

struct _AlgebraToken end

const AlgebraicEvidence = Union{Axiom, Theorem}

function _verify_evidence(theory::TheorySnapshot, ev::AlgebraicEvidence, expected::FormalFormula, label::String)
    looked_up = lookup(theory, declaration_ref(ev))
    looked_up == ev || throw(ArgumentError("$(label) evidence is not admitted in the provided TheorySnapshot"))
    canonicalize(statement(ev)) == canonicalize(expected) ||
        throw(ArgumentError("$(label) evidence statement does not match required mathematical formula"))
    return ev
end

const QualifiedCarrierDeclaration = AbstractCarrierDeclaration

struct AlgebraicCarrier
    decl::AbstractCarrierDeclaration
    symbol::FormalTerm
    refl_ref::Any
    sym_ref::Any
    trans_ref::Any

    function AlgebraicCarrier(::_AlgebraToken, decl::AbstractCarrierDeclaration, symbol::FormalTerm,
            refl_ref, sym_ref, trans_ref)
        return new(decl, symbol, refl_ref, sym_ref, trans_ref)
    end
end

SetSemantics.carrier_provenance_kind(c::AlgebraicCarrier) = SetSemantics.carrier_provenance_kind(c.decl)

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

    function ProductPresentation(::_AlgebraToken, carrier::AlgebraicCarrier,
            product_carrier::AlgebraicCarrier, proj1::MapDeclaration, proj2::MapDeclaration,
            proj1_sym::FormalTerm, proj2_sym::FormalTerm, proj1_resp_ref, proj2_resp_ref,
            pair_exists::Axiom, pair_unique::Axiom)
        return new(carrier, product_carrier, proj1, proj2, proj1_sym, proj2_sym,
            proj1_resp_ref, proj2_resp_ref, pair_exists, pair_unique)
    end
end

struct BinaryOperation
    presentation::ProductPresentation
    carrier::AlgebraicCarrier
    op_map::MapDeclaration
    op_sym::FormalTerm
    op_resp_ref::Any

    function BinaryOperation(::_AlgebraToken, presentation::ProductPresentation,
            carrier::AlgebraicCarrier, op_map::MapDeclaration, op_sym::FormalTerm, op_resp_ref)
        return new(presentation, carrier, op_map, op_sym, op_resp_ref)
    end
end

"""
    operation_key(op) -> String

Return the canonical semantic key identifying the operation map of `op`.
Used for structure and theorem identity so multiple operations on the same carrier never collide.
"""
operation_key(op::BinaryOperation) = op.op_map.semantic_key

function _verify_carrier_in_theory(theory::TheorySnapshot, c::AlgebraicCarrier, label::String="carrier")
    looked_up = lookup(theory, declaration_ref(c.decl))
    looked_up == c.decl || throw(ArgumentError("$(label) SetDeclaration is not admitted in the provided TheorySnapshot"))
    formal_symbol(c.decl) == c.symbol || throw(ArgumentError("$(label) formal_symbol mismatch"))
    assumps = admission_assumption_refs(theory, c.decl)
    (c.refl_ref in assumps && c.refl_ref.label == "setoid.reflexivity") ||
        throw(ArgumentError("$(label) missing valid setoid.reflexivity assumption"))
    (c.sym_ref in assumps && c.sym_ref.label == "setoid.symmetry") ||
        throw(ArgumentError("$(label) missing valid setoid.symmetry assumption"))
    (c.trans_ref in assumps && c.trans_ref.label == "setoid.transitivity") ||
        throw(ArgumentError("$(label) missing valid setoid.transitivity assumption"))
    return c
end

function _verify_total_map_in_theory(theory::TheorySnapshot, m::MapDeclaration, resp_ref,
        src::QualifiedCarrierDeclaration, tgt::QualifiedCarrierDeclaration, label::String="map")
    looked_up = lookup(theory, declaration_ref(m))
    looked_up == m || throw(ArgumentError("$(label) MapDeclaration is not admitted in the provided TheorySnapshot"))
    m.source_ref == declaration_ref(src) &&
        m.domain_ref == declaration_ref(src) &&
        m.target_ref == declaration_ref(tgt) ||
        throw(ArgumentError("$(label) must be a total map with matching source/domain/target carriers"))
    assumps = admission_assumption_refs(theory, m)
    (resp_ref in assumps && resp_ref.label == "map.respectfulness") ||
        throw(ArgumentError("$(label) missing valid map.respectfulness assumption"))
    return m
end

function _verify_binary_op_in_theory(theory::TheorySnapshot, op::BinaryOperation, label::String="binary operation")
    _verify_carrier_in_theory(theory, op.carrier, "$(label) carrier")
    pres = op.presentation
    pres.carrier.decl == op.carrier.decl || throw(ArgumentError("$(label) presentation carrier mismatch"))
    _verify_carrier_in_theory(theory, pres.product_carrier, "$(label) product carrier")
    _verify_total_map_in_theory(theory, pres.proj1, pres.proj1_resp_ref, pres.product_carrier.decl, op.carrier.decl, "$(label) proj1")
    _verify_total_map_in_theory(theory, pres.proj2, pres.proj2_resp_ref, pres.product_carrier.decl, op.carrier.decl, "$(label) proj2")
    _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, pres.product_carrier.decl, op.carrier.decl, "$(label) op_map")
    formal_symbol(op.op_map) == op.op_sym || throw(ArgumentError("$(label) op_sym mismatch"))
    lookup(theory, declaration_ref(pres.pair_exists)) == pres.pair_exists ||
        throw(ArgumentError("$(label) pair_exists axiom not admitted in TheorySnapshot"))
    lookup(theory, declaration_ref(pres.pair_unique)) == pres.pair_unique ||
        throw(ArgumentError("$(label) pair_unique axiom not admitted in TheorySnapshot"))
    return op
end

function _admit_set_with_setoid(theory::TheorySnapshot, key::String, name::String)
    cand = set_candidate(theory, key, name, ObjectKind)
    obs = Tuple(assume_obligation(theory, cand, first(o)) for o in required_obligations(cand))
    t_new, decl = admit_mathematical(theory, cand, obs)
    assumps = admission_assumption_refs(t_new, decl)
    refl_ref = only(filter(r -> r.label == "setoid.reflexivity", assumps))
    sym_ref = only(filter(r -> r.label == "setoid.symmetry", assumps))
    trans_ref = only(filter(r -> r.label == "setoid.transitivity", assumps))
    return t_new, AlgebraicCarrier(_AlgebraToken(), decl, formal_symbol(decl), refl_ref, sym_ref, trans_ref)
end

function _admit_total_map(theory::TheorySnapshot, key::String, name::String,
        src::QualifiedCarrierDeclaration, tgt::QualifiedCarrierDeclaration)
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
Note: `SetDeclaration` admission does NOT imply nonemptiness; inhabitedness must be established separately.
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
    _verify_carrier_in_theory(theory, carrier, "binary_operation carrier")
    t1, P_carrier = _admit_set_with_setoid(theory, "$(prefix).P", "$(name) product presentation P")
    t2, p1, p1_sym, p1_resp = _admit_total_map(t1, "$(prefix).p1", "$(name) first projection p1", P_carrier.decl, carrier.decl)
    t3, p2, p2_sym, p2_resp = _admit_total_map(t2, "$(prefix).p2", "$(name) second projection p2", P_carrier.decl, carrier.decl)
    t4, mu, mu_sym, mu_resp = _admit_total_map(t3, "$(prefix).mu", "$(name) operation map mu", P_carrier.decl, carrier.decl)

    ex_f = product_existence_formula(carrier.symbol, P_carrier.symbol, p1_sym, p2_sym)
    t5, pair_ex = declare_axiom(t4, "$(prefix).pair_exists", "$(name) product presentation existence", ex_f)

    un_f = product_uniqueness_formula(carrier.symbol, P_carrier.symbol, p1_sym, p2_sym)
    t6, pair_un = declare_axiom(t5, "$(prefix).pair_unique", "$(name) product presentation uniqueness", un_f)

    pres = ProductPresentation(_AlgebraToken(), carrier, P_carrier, p1, p2, p1_sym, p2_sym, p1_resp, p2_resp, pair_ex, pair_un)
    op = BinaryOperation(_AlgebraToken(), pres, carrier, mu, mu_sym, mu_resp)
    return t6, op
end

"""
    binary_operation(theory::TheorySnapshot, pres::ProductPresentation, prefix::String, name::String)
        -> (TheorySnapshot, BinaryOperation)

Admit a total, setoid-respectful binary operation `μ : P → S` reusing an existing
qualified `ProductPresentation` (such as an ST1-constructed Cartesian product `S × S`).
"""
function binary_operation(theory::TheorySnapshot, pres::ProductPresentation,
        prefix::String, name::String)
    _verify_carrier_in_theory(theory, pres.carrier, "binary_operation carrier")
    _verify_carrier_in_theory(theory, pres.product_carrier, "binary_operation product carrier")
    t1, mu, mu_sym, mu_resp = _admit_total_map(
        theory, "$(prefix).mu", "$(name) operation map mu",
        pres.product_carrier.decl, pres.carrier.decl)
    op = BinaryOperation(_AlgebraToken(), pres, pres.carrier, mu, mu_sym, mu_resp)
    return t1, op
end
