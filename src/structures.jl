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
(`Axiom` or `Theorem`) for `operation(g)` in `theory`. Verifies full `Group` dependency
closure in `theory` (P2A-C01).
"""
function abelian_group(theory::TheorySnapshot, g::Group, comm_ev::AlgebraicEvidence)
    _verify_group_in_theory(theory, g, "AbelianGroup")
    op = operation(g)
    _verify_evidence(theory, comm_ev, commutativity_formula(op), "commutativity")
    return AbelianGroup(_AlgebraToken(), g, comm_ev)
end

"""
    declare_abelian_group(theory::TheorySnapshot, g::Group, prefix::String, name::String)
        -> (TheorySnapshot, AbelianGroup)

Declare commutativity as an explicit `Axiom` in `theory` and return a qualified `AbelianGroup`.
"""
function declare_abelian_group(theory::TheorySnapshot, g::Group, prefix::String, name::String)
    _verify_group_in_theory(theory, g, "declare_abelian_group")
    op = operation(g)
    t1, comm_ax = declare_axiom(theory, "$(prefix).commutativity", "$(name) commutativity", commutativity_formula(op))
    return t1, abelian_group(t1, g, comm_ax)
end

# ---------------------------------------------------------------------------
# Stage P2A-S: CommutativeSemigroup & CommutativeMonoid
# ---------------------------------------------------------------------------

struct CommutativeSemigroup
    semigroup::Semigroup
    commutativity::AlgebraicEvidence

    function CommutativeSemigroup(::_AlgebraToken, semigroup::Semigroup, commutativity::AlgebraicEvidence)
        return new(semigroup, commutativity)
    end
end

function commutative_semigroup(theory::TheorySnapshot, sg::Semigroup, comm_ev::AlgebraicEvidence)
    _verify_semigroup_in_theory(theory, sg, "CommutativeSemigroup")
    _verify_evidence(theory, comm_ev, commutativity_formula(operation(sg)), "CommutativeSemigroup commutativity")
    return CommutativeSemigroup(_AlgebraToken(), sg, comm_ev)
end

function declare_commutative_semigroup(theory::TheorySnapshot, sg::Semigroup, prefix::String, name::String)
    _verify_semigroup_in_theory(theory, sg, "declare_commutative_semigroup")
    t1, comm_ax = declare_axiom(theory, "$(prefix).commutativity", "$(name) commutativity", commutativity_formula(operation(sg)))
    return t1, commutative_semigroup(t1, sg, comm_ax)
end

struct CommutativeMonoid
    monoid::Monoid
    commutativity::AlgebraicEvidence

    function CommutativeMonoid(::_AlgebraToken, monoid::Monoid, commutativity::AlgebraicEvidence)
        return new(monoid, commutativity)
    end
end

function commutative_monoid(theory::TheorySnapshot, mon::Monoid, comm_ev::AlgebraicEvidence)
    _verify_monoid_in_theory(theory, mon, "CommutativeMonoid")
    _verify_evidence(theory, comm_ev, commutativity_formula(operation(mon)), "CommutativeMonoid commutativity")
    return CommutativeMonoid(_AlgebraToken(), mon, comm_ev)
end

function declare_commutative_monoid(theory::TheorySnapshot, mon::Monoid, prefix::String, name::String)
    _verify_monoid_in_theory(theory, mon, "declare_commutative_monoid")
    t1, comm_ax = declare_axiom(theory, "$(prefix).commutativity", "$(name) commutativity", commutativity_formula(operation(mon)))
    return t1, commutative_monoid(t1, mon, comm_ax)
end

# ---------------------------------------------------------------------------
# Stage P2A-C01: Reusable Structure Qualification Validators
# ---------------------------------------------------------------------------

function _verify_magma_in_theory(theory::TheorySnapshot, m::Magma, label::String="Magma")
    _verify_carrier_in_theory(theory, m.carrier, "$(label) carrier")
    _verify_binary_op_in_theory(theory, m.op, "$(label) operation")
    m.op.carrier.decl == m.carrier.decl ||
        throw(ArgumentError("$(label) operation carrier does not match Magma carrier"))
    return m
end

function _verify_semigroup_in_theory(theory::TheorySnapshot, sg::Semigroup, label::String="Semigroup")
    _verify_magma_in_theory(theory, sg.magma, label)
    _verify_evidence(theory, sg.associativity, associativity_formula(sg.magma.op), "$(label) associativity")
    return sg
end

function _verify_commutative_semigroup_in_theory(theory::TheorySnapshot, csg::CommutativeSemigroup, label::String="CommutativeSemigroup")
    _verify_semigroup_in_theory(theory, csg.semigroup, label)
    _verify_evidence(theory, csg.commutativity, commutativity_formula(operation(csg.semigroup)), "$(label) commutativity")
    return csg
end

function _verify_monoid_in_theory(theory::TheorySnapshot, mon::Monoid, label::String="Monoid")
    _verify_semigroup_in_theory(theory, mon.semigroup, label)
    S_decl = mon.semigroup.magma.carrier.decl
    S_sym = mon.semigroup.magma.carrier.symbol
    op = mon.semigroup.magma.op
    _verify_evidence(theory, mon.nonempty, carrier_nonempty_formula(S_sym), "$(label) nonemptiness")
    _verify_total_map_in_theory(theory, mon.identity_map, mon.identity_resp_ref, S_decl, S_decl, "$(label) identity map")
    formal_symbol(mon.identity_map) == mon.identity_sym || throw(ArgumentError("$(label) identity_sym mismatch"))
    _verify_evidence(theory, mon.identity_constant, constant_map_formula(S_sym, mon.identity_sym), "$(label) identity constantness")
    _verify_evidence(theory, mon.left_identity, monoid_left_identity_formula(op, mon.identity_sym), "$(label) left identity")
    _verify_evidence(theory, mon.right_identity, monoid_right_identity_formula(op, mon.identity_sym), "$(label) right identity")
    return mon
end

function _verify_commutative_monoid_in_theory(theory::TheorySnapshot, cmon::CommutativeMonoid, label::String="CommutativeMonoid")
    _verify_monoid_in_theory(theory, cmon.monoid, label)
    _verify_evidence(theory, cmon.commutativity, commutativity_formula(operation(cmon.monoid)), "$(label) commutativity")
    return cmon
end

function _verify_group_in_theory(theory::TheorySnapshot, g::Group, label::String="Group")
    _verify_monoid_in_theory(theory, g.monoid, label)
    S_decl = algebra_carrier(g).decl
    op = operation(g)
    _verify_total_map_in_theory(theory, g.inverse_map, g.inverse_resp_ref, S_decl, S_decl, "$(label) inverse map")
    formal_symbol(g.inverse_map) == g.inverse_sym || throw(ArgumentError("$(label) inverse_sym mismatch"))
    _verify_evidence(theory, g.left_inverse, left_inverse_formula(op, g.monoid.identity_sym, g.inverse_sym), "$(label) left inverse")
    _verify_evidence(theory, g.right_inverse, right_inverse_formula(op, g.monoid.identity_sym, g.inverse_sym), "$(label) right inverse")
    return g
end

function _verify_abelian_group_in_theory(theory::TheorySnapshot, ag::AbelianGroup, label::String="AbelianGroup")
    _verify_group_in_theory(theory, ag.group, label)
    _verify_evidence(theory, ag.commutativity, commutativity_formula(operation(ag.group)), "$(label) commutativity")
    return ag
end

# ---------------------------------------------------------------------------
# Stage P2A-C02: Identity / Inverse Operation Correspondence & Adapters
# ---------------------------------------------------------------------------

struct IdentityCorrespondence
    nullary_op::NullaryOperation
    monoid::Monoid
    correspondence::AlgebraicEvidence

    function IdentityCorrespondence(::_AlgebraToken, nullary_op::NullaryOperation,
            monoid::Monoid, correspondence::AlgebraicEvidence)
        return new(nullary_op, monoid, correspondence)
    end
end

"""
    qualify_identity_correspondence(theory, null_op::NullaryOperation, mon::Monoid, corr_ev::AlgebraicEvidence)
        -> IdentityCorrespondence

Qualify mathematical correspondence `∀t∈T, ∀x∈S, c(t) =_S e(x)` between a `NullaryOperation`
`c : T → S` and a `Monoid`'s constant identity map `e : S → S`.
"""
function qualify_identity_correspondence(theory::TheorySnapshot, null_op::NullaryOperation,
        mon::Monoid, corr_ev::AlgebraicEvidence)
    _verify_nullary_op_in_theory(theory, null_op, "IdentityCorrespondence nullary op")
    _verify_monoid_in_theory(theory, mon, "IdentityCorrespondence monoid")
    S = algebra_carrier(mon)
    null_op.carrier.decl == S.decl ||
        throw(ArgumentError("NullaryOperation target carrier does not match Monoid carrier"))
    expected = nullary_constant_correspondence_formula(null_op.singleton.carrier.symbol, S.symbol, null_op.op_sym, mon.identity_sym)
    _verify_evidence(theory, corr_ev, expected, "IdentityCorrespondence")
    return IdentityCorrespondence(_AlgebraToken(), null_op, mon, corr_ev)
end

"""
    qualify_inverse_unary_operation(theory::TheorySnapshot, g::Group) -> UnaryOperation

Adapt a qualified `Group`'s admitted inverse map `inv : S → S` into a `UnaryOperation`
for use in multi-sorted `AlgTerm` expressions.
"""
function qualify_inverse_unary_operation(theory::TheorySnapshot, g::Group)
    _verify_group_in_theory(theory, g, "qualify_inverse_unary_operation")
    S = algebra_carrier(g)
    return qualify_unary_operation(theory, S, S, g.inverse_map, g.inverse_resp_ref)
end

"""
    qualify_identity_unary_operation(theory::TheorySnapshot, mon::Monoid) -> UnaryOperation

Adapt a qualified `Monoid`'s constant identity map `e : S → S` into a `UnaryOperation`
for use in multi-sorted `AlgTerm` expressions.
"""
function qualify_identity_unary_operation(theory::TheorySnapshot, mon::Monoid)
    _verify_monoid_in_theory(theory, mon, "qualify_identity_unary_operation")
    S = algebra_carrier(mon)
    return qualify_unary_operation(theory, S, S, mon.identity_map, mon.identity_resp_ref)
end

# Forgetful projections
forget_to_magma(m::Magma) = m
forget_to_magma(sg::Semigroup) = sg.magma
forget_to_magma(csg::CommutativeSemigroup) = csg.semigroup.magma
forget_to_magma(mon::Monoid) = mon.semigroup.magma
forget_to_magma(cmon::CommutativeMonoid) = cmon.monoid.semigroup.magma
forget_to_magma(g::Group) = g.monoid.semigroup.magma
forget_to_magma(ag::AbelianGroup) = ag.group.monoid.semigroup.magma

forget_to_semigroup(sg::Semigroup) = sg
forget_to_semigroup(csg::CommutativeSemigroup) = csg.semigroup
forget_to_semigroup(mon::Monoid) = mon.semigroup
forget_to_semigroup(cmon::CommutativeMonoid) = cmon.monoid.semigroup
forget_to_semigroup(g::Group) = g.monoid.semigroup
forget_to_semigroup(ag::AbelianGroup) = ag.group.monoid.semigroup

forget_to_monoid(mon::Monoid) = mon
forget_to_monoid(cmon::CommutativeMonoid) = cmon.monoid
forget_to_monoid(g::Group) = g.monoid
forget_to_monoid(ag::AbelianGroup) = ag.group.monoid

forget_to_commutative_semigroup(csg::CommutativeSemigroup) = csg
forget_to_commutative_semigroup(cmon::CommutativeMonoid) =
    CommutativeSemigroup(_AlgebraToken(), cmon.monoid.semigroup, cmon.commutativity)
forget_to_commutative_semigroup(ag::AbelianGroup) =
    CommutativeSemigroup(_AlgebraToken(), ag.group.monoid.semigroup, ag.commutativity)

forget_to_commutative_monoid(cmon::CommutativeMonoid) = cmon
forget_to_commutative_monoid(ag::AbelianGroup) =
    CommutativeMonoid(_AlgebraToken(), ag.group.monoid, ag.commutativity)

forget_to_group(g::Group) = g
forget_to_group(ag::AbelianGroup) = ag.group

const AlgebraicStructure = Union{Magma, Semigroup, CommutativeSemigroup, Monoid, CommutativeMonoid, Group, AbelianGroup}

algebra_carrier(x::AlgebraicStructure) = forget_to_magma(x).carrier
operation(x::AlgebraicStructure) = forget_to_magma(x).op

"""
    structure_identity(x::AlgebraicStructure)

Return a canonical structural identity NamedTuple binding the exact carrier, operation,
product presentation, and full evidence `DeclarationRef` closure (P2A-C03).
Distinct from extensional equality and algebraic isomorphism.
"""
function structure_identity(m::Magma)
    return (kind = :Magma,
            carrier = declaration_ref(m.carrier.decl),
            operation = declaration_ref(m.op.op_map),
            product_carrier = declaration_ref(m.op.presentation.product_carrier.decl),
            pair_exists = declaration_ref(m.op.presentation.pair_exists),
            pair_unique = declaration_ref(m.op.presentation.pair_unique))
end

function structure_identity(sg::Semigroup)
    return (kind = :Semigroup,
            magma = structure_identity(sg.magma),
            associativity = declaration_ref(sg.associativity))
end

function structure_identity(csg::CommutativeSemigroup)
    return (kind = :CommutativeSemigroup,
            semigroup = structure_identity(csg.semigroup),
            commutativity = declaration_ref(csg.commutativity))
end

function structure_identity(mon::Monoid)
    return (kind = :Monoid,
            semigroup = structure_identity(mon.semigroup),
            nonempty = declaration_ref(mon.nonempty),
            identity_map = declaration_ref(mon.identity_map),
            identity_constant = declaration_ref(mon.identity_constant),
            left_identity = declaration_ref(mon.left_identity),
            right_identity = declaration_ref(mon.right_identity))
end

function structure_identity(cmon::CommutativeMonoid)
    return (kind = :CommutativeMonoid,
            monoid = structure_identity(cmon.monoid),
            commutativity = declaration_ref(cmon.commutativity))
end

function structure_identity(g::Group)
    return (kind = :Group,
            monoid = structure_identity(g.monoid),
            inverse_map = declaration_ref(g.inverse_map),
            left_inverse = declaration_ref(g.left_inverse),
            right_inverse = declaration_ref(g.right_inverse))
end

function structure_identity(ag::AbelianGroup)
    return (kind = :AbelianGroup,
            group = structure_identity(ag.group),
            commutativity = declaration_ref(ag.commutativity))
end
