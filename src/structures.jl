# Stage ALG1, ALG-C & ALG-G3: Abstract Algebraic Structure Hierarchy
# (Magma -> Semigroup -> Monoid -> Group -> AbelianGroup).
#
# Mathematical Conventions (explicitly recorded):
#   - Magma & Semigroup: allow empty carriers (standard universal algebra / Bourbaki convention).
#   - Monoid, Group, AbelianGroup: REQUIRE inhabitedness (`∃x∈S, x =_S x`) as explicit evidence
#     (`nonempty::AlgebraicEvidence`). An empty setoid cannot be qualified as a Monoid or Group.
#   - Every structure is an immutable qualified descriptor with a private `_AlgebraToken` inner
#     constructor so public Julia constructors cannot bypass qualification checks.
#   - Forgetful projections (`forget_to_magma`, `forget_to_semigroup`, `forget_to_monoid`,
#     `forget_to_group`) preserve exact evidence and provenance without inventing stronger properties.
#   - `Base.:(==)` is NOT overloaded to claim extensional equality or algebraic isomorphism;
#     use `structure_identity(x)` for exact structural descriptor + evidence identity.

# `AlgebraicEvidence` and `_verify_evidence` are defined in `operations.jl`.

struct Magma
    carrier::AlgebraicCarrier
    op::BinaryOperation

    function Magma(::_AlgebraToken, carrier::AlgebraicCarrier, op::BinaryOperation)
        return new(carrier, op)
    end
end

function magma(carrier::AlgebraicCarrier, op::BinaryOperation)
    op.carrier.decl == carrier.decl ||
        throw(ArgumentError("BinaryOperation carrier does not match Magma carrier"))
    return Magma(_AlgebraToken(), carrier, op)
end

function magma(theory::TheorySnapshot, carrier::AlgebraicCarrier, op::BinaryOperation)
    _verify_carrier_in_theory(theory, carrier, "Magma carrier")
    _verify_binary_op_in_theory(theory, op, "Magma operation")
    op.carrier.decl == carrier.decl ||
        throw(ArgumentError("BinaryOperation carrier does not match Magma carrier"))
    return Magma(_AlgebraToken(), carrier, op)
end

struct Semigroup
    magma::Magma
    associativity::AlgebraicEvidence

    function Semigroup(::_AlgebraToken, magma::Magma, associativity::AlgebraicEvidence)
        return new(magma, associativity)
    end
end

function semigroup(theory::TheorySnapshot, m::Magma, assoc_ev::AlgebraicEvidence)
    _verify_carrier_in_theory(theory, m.carrier, "Semigroup carrier")
    _verify_binary_op_in_theory(theory, m.op, "Semigroup operation")
    _verify_evidence(theory, assoc_ev, associativity_formula(m.op), "associativity")
    return Semigroup(_AlgebraToken(), m, assoc_ev)
end

"""
    declare_semigroup(theory, m::Magma, prefix::String, name::String) -> (TheorySnapshot, Semigroup)

Declare associativity as an explicit `Axiom` in `theory` and construct a validated `Semigroup`.
"""
function declare_semigroup(theory::TheorySnapshot, m::Magma, prefix::String, name::String)
    _verify_carrier_in_theory(theory, m.carrier, "declare_semigroup carrier")
    _verify_binary_op_in_theory(theory, m.op, "declare_semigroup operation")
    t1, assoc_ax = declare_axiom(theory, "$(prefix).associativity", "$(name) associativity", associativity_formula(m.op))
    return t1, semigroup(t1, m, assoc_ax)
end

struct Monoid
    semigroup::Semigroup
    nonempty::AlgebraicEvidence
    identity_map::MapDeclaration
    identity_sym::FormalTerm
    identity_resp_ref::Any
    identity_constant::AlgebraicEvidence
    left_identity::AlgebraicEvidence
    right_identity::AlgebraicEvidence

    function Monoid(::_AlgebraToken, semigroup::Semigroup, nonempty::AlgebraicEvidence,
            identity_map::MapDeclaration, identity_sym::FormalTerm, identity_resp_ref,
            identity_constant::AlgebraicEvidence, left_identity::AlgebraicEvidence,
            right_identity::AlgebraicEvidence)
        return new(semigroup, nonempty, identity_map, identity_sym, identity_resp_ref,
            identity_constant, left_identity, right_identity)
    end
end

function monoid(theory::TheorySnapshot, sg::Semigroup,
        nonempty_ev::AlgebraicEvidence,
        id_map::MapDeclaration, id_resp_ref,
        id_const::AlgebraicEvidence,
        left_id::AlgebraicEvidence, right_id::AlgebraicEvidence)
    _verify_carrier_in_theory(theory, sg.magma.carrier, "Monoid carrier")
    _verify_binary_op_in_theory(theory, sg.magma.op, "Monoid operation")
    _verify_evidence(theory, sg.associativity, associativity_formula(sg.magma.op), "Monoid associativity")
    S_decl = sg.magma.carrier.decl
    S_sym = sg.magma.carrier.symbol
    _verify_evidence(theory, nonempty_ev, carrier_nonempty_formula(S_sym), "Monoid nonemptiness")
    _verify_total_map_in_theory(theory, id_map, id_resp_ref, S_decl, S_decl, "Monoid identity map")
    id_sym = formal_symbol(id_map)
    _verify_evidence(theory, id_const, constant_map_formula(S_sym, id_sym), "identity constantness")
    _verify_evidence(theory, left_id, monoid_left_identity_formula(sg.magma.op, id_sym), "left identity")
    _verify_evidence(theory, right_id, monoid_right_identity_formula(sg.magma.op, id_sym), "right identity")
    return Monoid(_AlgebraToken(), sg, nonempty_ev, id_map, id_sym, id_resp_ref, id_const, left_id, right_id)
end

"""
    declare_monoid(theory, sg::Semigroup, prefix::String, name::String; nonempty=nothing)
        -> (TheorySnapshot, Monoid)

Declare an abstract Monoid over `sg`:
- If `nonempty === nothing`, explicitly declares an inhabitedness axiom `∃x∈S, x =_S x`.
- If `nonempty` is supplied (an existing `Axiom` or `Theorem`), verifies and reuses it.
- Declares a constant total identity map `e : S → S` and left/right identity axioms.
"""
function declare_monoid(theory::TheorySnapshot, sg::Semigroup, prefix::String, name::String;
        nonempty::Union{Nothing, AlgebraicEvidence}=nothing)
    S_decl = sg.magma.carrier.decl
    S_sym = sg.magma.carrier.symbol
    if nonempty === nothing
        t0, ne_ev = declare_axiom(theory, "$(prefix).nonempty", "$(name) nonemptiness", carrier_nonempty_formula(S_sym))
    else
        _verify_evidence(theory, nonempty, carrier_nonempty_formula(S_sym), "Monoid nonemptiness")
        t0, ne_ev = theory, nonempty
    end
    t1, e_map, e_sym, e_resp = _admit_total_map(t0, "$(prefix).e", "$(name) constant identity map e", S_decl, S_decl)
    t2, e_const = declare_axiom(t1, "$(prefix).e_const", "$(name) identity constantness", constant_map_formula(S_sym, e_sym))
    t3, l_id = declare_axiom(t2, "$(prefix).left_identity", "$(name) left identity", monoid_left_identity_formula(sg.magma.op, e_sym))
    t4, r_id = declare_axiom(t3, "$(prefix).right_identity", "$(name) right identity", monoid_right_identity_formula(sg.magma.op, e_sym))
    return t4, monoid(t4, sg, ne_ev, e_map, e_resp, e_const, l_id, r_id)
end

struct Group
    monoid::Monoid
    inverse_map::MapDeclaration
    inverse_sym::FormalTerm
    inverse_resp_ref::Any
    left_inverse::AlgebraicEvidence
    right_inverse::AlgebraicEvidence

    function Group(::_AlgebraToken, monoid::Monoid, inverse_map::MapDeclaration,
            inverse_sym::FormalTerm, inverse_resp_ref,
            left_inverse::AlgebraicEvidence, right_inverse::AlgebraicEvidence)
        return new(monoid, inverse_map, inverse_sym, inverse_resp_ref, left_inverse, right_inverse)
    end
end

function group(theory::TheorySnapshot, mon::Monoid,
        inv_map::MapDeclaration, inv_resp_ref,
        left_inv::AlgebraicEvidence, right_inv::AlgebraicEvidence)
    S_decl = mon.semigroup.magma.carrier.decl
    S_sym = mon.semigroup.magma.carrier.symbol
    op = mon.semigroup.magma.op
    _verify_carrier_in_theory(theory, mon.semigroup.magma.carrier, "Group carrier")
    _verify_binary_op_in_theory(theory, op, "Group operation")
    _verify_evidence(theory, mon.nonempty, carrier_nonempty_formula(S_sym), "Group nonemptiness")
    _verify_evidence(theory, mon.semigroup.associativity, associativity_formula(op), "Group associativity")
    _verify_total_map_in_theory(theory, mon.identity_map, mon.identity_resp_ref, S_decl, S_decl, "Group identity map")
    _verify_evidence(theory, mon.identity_constant, constant_map_formula(S_sym, mon.identity_sym), "Group identity constantness")
    _verify_evidence(theory, mon.left_identity, monoid_left_identity_formula(op, mon.identity_sym), "Group left identity")
    _verify_evidence(theory, mon.right_identity, monoid_right_identity_formula(op, mon.identity_sym), "Group right identity")
    _verify_total_map_in_theory(theory, inv_map, inv_resp_ref, S_decl, S_decl, "Group inverse map")
    inv_sym = formal_symbol(inv_map)
    _verify_evidence(theory, left_inv, left_inverse_formula(op, mon.identity_sym, inv_sym), "left inverse")
    _verify_evidence(theory, right_inv, right_inverse_formula(op, mon.identity_sym, inv_sym), "right inverse")
    return Group(_AlgebraToken(), mon, inv_map, inv_sym, inv_resp_ref, left_inv, right_inv)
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

struct AbelianGroup
    group::Group
    commutativity::AlgebraicEvidence

    function AbelianGroup(::_AlgebraToken, group::Group, commutativity::AlgebraicEvidence)
        return new(group, commutativity)
    end
end

"""
    abelian_group(theory::TheorySnapshot, g::Group, comm_ev::AlgebraicEvidence) -> AbelianGroup

Qualify an existing `Group` as an `AbelianGroup` given verified commutativity evidence
(`Axiom` or `Theorem`) for `operation(g)` in `theory`.
"""
function abelian_group(theory::TheorySnapshot, g::Group, comm_ev::AlgebraicEvidence)
    op = operation(g)
    _verify_carrier_in_theory(theory, algebra_carrier(g), "AbelianGroup carrier")
    _verify_binary_op_in_theory(theory, op, "AbelianGroup operation")
    _verify_evidence(theory, comm_ev, commutativity_formula(op), "commutativity")
    return AbelianGroup(_AlgebraToken(), g, comm_ev)
end

"""
    declare_abelian_group(theory::TheorySnapshot, g::Group, prefix::String, name::String)
        -> (TheorySnapshot, AbelianGroup)

Declare commutativity as an explicit `Axiom` in `theory` and return a qualified `AbelianGroup`.
"""
function declare_abelian_group(theory::TheorySnapshot, g::Group, prefix::String, name::String)
    op = operation(g)
    t1, comm_ax = declare_axiom(theory, "$(prefix).commutativity", "$(name) commutativity", commutativity_formula(op))
    return t1, abelian_group(t1, g, comm_ax)
end

# Forgetful projections
forget_to_magma(m::Magma) = m
forget_to_magma(sg::Semigroup) = sg.magma
forget_to_magma(mon::Monoid) = mon.semigroup.magma
forget_to_magma(g::Group) = g.monoid.semigroup.magma
forget_to_magma(ag::AbelianGroup) = ag.group.monoid.semigroup.magma

forget_to_semigroup(sg::Semigroup) = sg
forget_to_semigroup(mon::Monoid) = mon.semigroup
forget_to_semigroup(g::Group) = g.monoid.semigroup
forget_to_semigroup(ag::AbelianGroup) = ag.group.monoid.semigroup

forget_to_monoid(mon::Monoid) = mon
forget_to_monoid(g::Group) = g.monoid
forget_to_monoid(ag::AbelianGroup) = ag.group.monoid

forget_to_group(g::Group) = g
forget_to_group(ag::AbelianGroup) = ag.group

const AlgebraicStructure = Union{Magma, Semigroup, Monoid, Group, AbelianGroup}

algebra_carrier(x::AlgebraicStructure) = forget_to_magma(x).carrier
operation(x::AlgebraicStructure) = forget_to_magma(x).op

"""
    structure_identity(x::AlgebraicStructure)

Return a canonical structural identity NamedTuple binding the exact carrier, operation,
and evidence `DeclarationRef`s. Distinct from extensional equality and algebraic isomorphism.
"""
function structure_identity(m::Magma)
    return (kind = :Magma,
            carrier = declaration_ref(m.carrier.decl),
            operation = declaration_ref(m.op.op_map))
end

function structure_identity(sg::Semigroup)
    return (kind = :Semigroup,
            carrier = declaration_ref(sg.magma.carrier.decl),
            operation = declaration_ref(sg.magma.op.op_map),
            associativity = declaration_ref(sg.associativity))
end

function structure_identity(mon::Monoid)
    return (kind = :Monoid,
            carrier = declaration_ref(mon.semigroup.magma.carrier.decl),
            operation = declaration_ref(mon.semigroup.magma.op.op_map),
            nonempty = declaration_ref(mon.nonempty),
            identity_map = declaration_ref(mon.identity_map),
            left_identity = declaration_ref(mon.left_identity),
            right_identity = declaration_ref(mon.right_identity))
end

function structure_identity(g::Group)
    return (kind = :Group,
            carrier = declaration_ref(g.monoid.semigroup.magma.carrier.decl),
            operation = declaration_ref(g.monoid.semigroup.magma.op.op_map),
            nonempty = declaration_ref(g.monoid.nonempty),
            identity_map = declaration_ref(g.monoid.identity_map),
            inverse_map = declaration_ref(g.inverse_map),
            left_inverse = declaration_ref(g.left_inverse),
            right_inverse = declaration_ref(g.right_inverse))
end

function structure_identity(ag::AbelianGroup)
    return (kind = :AbelianGroup,
            group = structure_identity(ag.group),
            commutativity = declaration_ref(ag.commutativity))
end
