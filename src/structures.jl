# Stage ALG1: Abstract Algebraic Structure Hierarchy (Magma -> Semigroup -> Monoid -> Group).
#
# Structures are immutable descriptors combining:
#   - carrier & binary operation (BinaryOperation)
#   - explicit algebraic data (identity object, inverse map)
#   - explicit, verified axiom/theorem evidence (Axiom or Theorem whose statement MUST
#     match the exact canonical formula; no `is_group = true` flags!).
#
# Forgetful projections (`forget_to_magma`, `forget_to_semigroup`, `forget_to_monoid`)
# preserve exact evidence and provenance without inventing stronger properties.

const AlgebraicEvidence = Union{Axiom, Theorem}

function _verify_evidence(theory::TheorySnapshot, ev::AlgebraicEvidence, expected::FormalFormula, label::String)
    looked_up = lookup(theory, declaration_ref(ev))
    looked_up == ev || throw(ArgumentError("$(label) evidence is not admitted in the provided TheorySnapshot"))
    canonicalize(statement(ev)) == canonicalize(expected) ||
        throw(ArgumentError("$(label) evidence statement does not match required mathematical formula"))
    return ev
end

struct Magma
    carrier::AlgebraicCarrier
    op::BinaryOperation
end

function magma(carrier::AlgebraicCarrier, op::BinaryOperation)
    op.carrier.decl == carrier.decl ||
        throw(ArgumentError("BinaryOperation carrier does not match Magma carrier"))
    return Magma(carrier, op)
end

struct Semigroup
    magma::Magma
    associativity::AlgebraicEvidence
end

function semigroup(theory::TheorySnapshot, m::Magma, assoc_ev::AlgebraicEvidence)
    _verify_evidence(theory, assoc_ev, associativity_formula(m.op), "associativity")
    return Semigroup(m, assoc_ev)
end

"""
    declare_semigroup(theory, m::Magma, prefix::String, name::String) -> (TheorySnapshot, Semigroup)

Declare associativity as an explicit `Axiom` in `theory` and construct a validated `Semigroup`.
"""
function declare_semigroup(theory::TheorySnapshot, m::Magma, prefix::String, name::String)
    t1, assoc_ax = declare_axiom(theory, "$(prefix).associativity", "$(name) associativity", associativity_formula(m.op))
    return t1, semigroup(t1, m, assoc_ax)
end

struct Monoid
    semigroup::Semigroup
    identity_map::MapDeclaration
    identity_sym::FormalTerm
    identity_resp_ref::Any
    identity_constant::AlgebraicEvidence
    left_identity::AlgebraicEvidence
    right_identity::AlgebraicEvidence
end

function monoid(theory::TheorySnapshot, sg::Semigroup,
        id_map::MapDeclaration, id_resp_ref,
        id_const::AlgebraicEvidence,
        left_id::AlgebraicEvidence, right_id::AlgebraicEvidence)
    S_decl = sg.magma.carrier.decl
    id_map.source_ref == declaration_ref(S_decl) &&
        id_map.domain_ref == declaration_ref(S_decl) &&
        id_map.target_ref == declaration_ref(S_decl) ||
        throw(ArgumentError("Identity map must be a total endomap S -> S"))
    id_sym = formal_symbol(id_map)
    S_sym = sg.magma.carrier.symbol
    _verify_evidence(theory, id_const, constant_map_formula(S_sym, id_sym), "identity constantness")
    _verify_evidence(theory, left_id, monoid_left_identity_formula(sg.magma.op, id_sym), "left identity")
    _verify_evidence(theory, right_id, monoid_right_identity_formula(sg.magma.op, id_sym), "right identity")
    return Monoid(sg, id_map, id_sym, id_resp_ref, id_const, left_id, right_id)
end

"""
    declare_monoid(theory, sg::Semigroup, prefix::String, name::String) -> (TheorySnapshot, Monoid)

Declare a constant total identity map `e : S → S` (satisfying `∀x,y∈S, e(x) =_S e(y)`)
and left/right identity axioms in `theory`, returning a `Monoid`.
"""
function declare_monoid(theory::TheorySnapshot, sg::Semigroup, prefix::String, name::String)
    S_decl = sg.magma.carrier.decl
    S_sym = sg.magma.carrier.symbol
    t1, e_map, e_sym, e_resp = _admit_total_map(theory, "$(prefix).e", "$(name) constant identity map e", S_decl, S_decl)
    t2, e_const = declare_axiom(t1, "$(prefix).e_const", "$(name) identity constantness", constant_map_formula(S_sym, e_sym))
    t3, l_id = declare_axiom(t2, "$(prefix).left_identity", "$(name) left identity", monoid_left_identity_formula(sg.magma.op, e_sym))
    t4, r_id = declare_axiom(t3, "$(prefix).right_identity", "$(name) right identity", monoid_right_identity_formula(sg.magma.op, e_sym))
    return t4, monoid(t4, sg, e_map, e_resp, e_const, l_id, r_id)
end

struct Group
    monoid::Monoid
    inverse_map::MapDeclaration
    inverse_sym::FormalTerm
    inverse_resp_ref::Any
    left_inverse::AlgebraicEvidence
    right_inverse::AlgebraicEvidence
end

function group(theory::TheorySnapshot, mon::Monoid,
        inv_map::MapDeclaration, inv_resp_ref,
        left_inv::AlgebraicEvidence, right_inv::AlgebraicEvidence)
    S_decl = mon.semigroup.magma.carrier.decl
    inv_map.source_ref == declaration_ref(S_decl) &&
        inv_map.domain_ref == declaration_ref(S_decl) &&
        inv_map.target_ref == declaration_ref(S_decl) ||
        throw(ArgumentError("Inverse map must be a total endomap S -> S"))
    inv_sym = formal_symbol(inv_map)
    op = mon.semigroup.magma.op
    _verify_evidence(theory, left_inv, left_inverse_formula(op, mon.identity_sym, inv_sym), "left inverse")
    _verify_evidence(theory, right_inv, right_inverse_formula(op, mon.identity_sym, inv_sym), "right inverse")
    return Group(mon, inv_map, inv_sym, inv_resp_ref, left_inv, right_inv)
end

"""
    declare_group(theory, mon::Monoid, prefix::String, name::String) -> (TheorySnapshot, Group)

Declare an explicit total inverse map `inv : S → S` (Option A: explicit inverse operation,
avoiding implicit Axiom of Choice) and left/right inverse axioms in `theory`, returning a `Group`.
"""
function declare_group(theory::TheorySnapshot, mon::Monoid, prefix::String, name::String)
    S_decl = mon.semigroup.magma.carrier.decl
    t1, inv_decl, inv_sym, inv_resp = _admit_total_map(theory, "$(prefix).inv", "$(name) inverse map inv", S_decl, S_decl)
    op = mon.semigroup.magma.op
    t2, l_inv = declare_axiom(t1, "$(prefix).left_inverse", "$(name) left inverse", left_inverse_formula(op, mon.identity_sym, inv_sym))
    t3, r_inv = declare_axiom(t2, "$(prefix).right_inverse", "$(name) right inverse", right_inverse_formula(op, mon.identity_sym, inv_sym))
    return t3, group(t3, mon, inv_decl, inv_resp, l_inv, r_inv)
end

# Forgetful projections
forget_to_magma(m::Magma) = m
forget_to_magma(sg::Semigroup) = sg.magma
forget_to_magma(mon::Monoid) = mon.semigroup.magma
forget_to_magma(g::Group) = g.monoid.semigroup.magma

forget_to_semigroup(sg::Semigroup) = sg
forget_to_semigroup(mon::Monoid) = mon.semigroup
forget_to_semigroup(g::Group) = g.monoid.semigroup

forget_to_monoid(mon::Monoid) = mon
forget_to_monoid(g::Group) = g.monoid

algebra_carrier(x::Union{Magma, Semigroup, Monoid, Group}) = forget_to_magma(x).carrier
operation(x::Union{Magma, Semigroup, Monoid, Group}) = forget_to_magma(x).op
