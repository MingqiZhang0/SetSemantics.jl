# Stages P2A-SR & P2A-R: Semiring, CommutativeSemiring, Ring, UnitalRing, CommutativeRing.
#
# Mathematical Conventions (explicitly recorded):
#   - `Semiring`: (R, +, ·, 0, 1) where (R, +, 0) is a CommutativeMonoid, (R, ·, 1) is a Monoid,
#     multiplication distributes over addition on both sides, AND zero absorption (0·a = 0, a·0 = 0)
#     is explicitly required (since a general semiring lacks additive inverses/cancellation).
#   - `CommutativeSemiring`: a `Semiring` with verified multiplicative commutativity.
#   - `Ring`: (R, +, ·, 0, -) where (R, +, 0, -) is an AbelianGroup, (R, ·) is a Semigroup,
#     and multiplication distributes over addition on both sides. Does NOT require a multiplicative
#     identity (rng convention), and does NOT assume zero absorption as an axiom (zero absorption
#     is proved as KernelChecked theorems RT1/RT2 in `src/theorems/ring_theorems.jl`).
#   - `UnitalRing`: a `Ring` together with a `Monoid` structure on the same multiplicative semigroup
#     (providing `1`). Zero rings (`0 = 1`) are allowed in `UnitalRing`; non-triviality `0 ≠ 1` is
#     an explicit separate contract (`nontrivial_ring_formula` in `src/fields.jl`).
#   - `CommutativeRing`: a `UnitalRing` with verified multiplicative commutativity (standard
#     commutative algebra convention, e.g., Atiyah-Macdonald / Bourbaki).

# ---------------------------------------------------------------------------
# Zero Absorption Formulas (Axioms for Semiring; Theorem Targets for Ring)
# ---------------------------------------------------------------------------

"""
    left_zero_absorption_formula(mul_op::BinaryOperation, zero_sym::FormalTerm)

Formula: `∀p∈P_·, p1(p) =_R 0(p2(p)) ⇒ mul(p) =_R 0(p2(p))` (i.e., `0 · a =_R 0`).
"""
function left_zero_absorption_formula(mul_op::BinaryOperation, zero_sym::FormalTerm)
    R = mul_op.carrier.symbol
    P = mul_op.presentation.product_carrier.symbol
    p1 = mul_op.presentation.proj1_sym; p2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(R, apply_term(p1, p), apply_term(zero_sym, apply_term(p2, p))),
            element_equality_formula(R, apply_term(mul, p), apply_term(zero_sym, apply_term(p2, p)))
        )
    )
end

"""
    right_zero_absorption_formula(mul_op::BinaryOperation, zero_sym::FormalTerm)

Formula: `∀p∈P_·, p2(p) =_R 0(p1(p)) ⇒ mul(p) =_R 0(p1(p))` (i.e., `a · 0 =_R 0`).
"""
function right_zero_absorption_formula(mul_op::BinaryOperation, zero_sym::FormalTerm)
    R = mul_op.carrier.symbol
    P = mul_op.presentation.product_carrier.symbol
    p1 = mul_op.presentation.proj1_sym; p2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(R, apply_term(p2, p), apply_term(zero_sym, apply_term(p1, p))),
            element_equality_formula(R, apply_term(mul, p), apply_term(zero_sym, apply_term(p1, p)))
        )
    )
end

# ---------------------------------------------------------------------------
# Stage P2A-SR: Semiring & CommutativeSemiring
# ---------------------------------------------------------------------------

struct Semiring
    additive::CommutativeMonoid
    multiplicative::Monoid
    left_distributivity::AlgebraicEvidence
    right_distributivity::AlgebraicEvidence
    left_zero_absorption::AlgebraicEvidence
    right_zero_absorption::AlgebraicEvidence

    function Semiring(::_AlgebraToken, additive::CommutativeMonoid, multiplicative::Monoid,
            left_distributivity::AlgebraicEvidence, right_distributivity::AlgebraicEvidence,
            left_zero_absorption::AlgebraicEvidence, right_zero_absorption::AlgebraicEvidence)
        return new(additive, multiplicative, left_distributivity, right_distributivity,
            left_zero_absorption, right_zero_absorption)
    end
end

function semiring(theory::TheorySnapshot, add_cmon::CommutativeMonoid, mul_mon::Monoid,
        ldist::AlgebraicEvidence, rdist::AlgebraicEvidence,
        lzero::AlgebraicEvidence, rzero::AlgebraicEvidence)
    _verify_commutative_monoid_in_theory(theory, add_cmon, "Semiring additive")
    _verify_monoid_in_theory(theory, mul_mon, "Semiring multiplicative")
    algebra_carrier(add_cmon).decl == algebra_carrier(mul_mon).decl ||
        throw(ArgumentError("Semiring additive and multiplicative structures must share the same carrier"))
    add_op = operation(add_cmon); mul_op = operation(mul_mon)
    zero_sym = add_cmon.monoid.identity_sym
    _verify_evidence(theory, ldist, left_distributivity_formula(add_op, mul_op), "Semiring left distributivity")
    _verify_evidence(theory, rdist, right_distributivity_formula(add_op, mul_op), "Semiring right distributivity")
    _verify_evidence(theory, lzero, left_zero_absorption_formula(mul_op, zero_sym), "Semiring left zero absorption")
    _verify_evidence(theory, rzero, right_zero_absorption_formula(mul_op, zero_sym), "Semiring right zero absorption")
    return Semiring(_AlgebraToken(), add_cmon, mul_mon, ldist, rdist, lzero, rzero)
end

function declare_semiring(theory::TheorySnapshot, add_cmon::CommutativeMonoid, mul_mon::Monoid,
        prefix::String, name::String)
    _verify_commutative_monoid_in_theory(theory, add_cmon, "declare_semiring additive")
    _verify_monoid_in_theory(theory, mul_mon, "declare_semiring multiplicative")
    algebra_carrier(add_cmon).decl == algebra_carrier(mul_mon).decl ||
        throw(ArgumentError("Semiring additive and multiplicative structures must share the same carrier"))
    add_op = operation(add_cmon); mul_op = operation(mul_mon)
    zero_sym = add_cmon.monoid.identity_sym
    t1, ldist = declare_axiom(theory, "$(prefix).left_dist", "$(name) left distributivity", left_distributivity_formula(add_op, mul_op))
    t2, rdist = declare_axiom(t1, "$(prefix).right_dist", "$(name) right distributivity", right_distributivity_formula(add_op, mul_op))
    t3, lzero = declare_axiom(t2, "$(prefix).left_zero", "$(name) left zero absorption", left_zero_absorption_formula(mul_op, zero_sym))
    t4, rzero = declare_axiom(t3, "$(prefix).right_zero", "$(name) right zero absorption", right_zero_absorption_formula(mul_op, zero_sym))
    return t4, semiring(t4, add_cmon, mul_mon, ldist, rdist, lzero, rzero)
end

struct CommutativeSemiring
    semiring::Semiring
    mul_commutativity::AlgebraicEvidence

    function CommutativeSemiring(::_AlgebraToken, semiring::Semiring, mul_commutativity::AlgebraicEvidence)
        return new(semiring, mul_commutativity)
    end
end

function commutative_semiring(theory::TheorySnapshot, sr::Semiring, mul_comm::AlgebraicEvidence)
    _verify_semiring_in_theory(theory, sr, "CommutativeSemiring")
    _verify_evidence(theory, mul_comm, commutativity_formula(operation(sr.multiplicative)), "CommutativeSemiring multiplicative commutativity")
    return CommutativeSemiring(_AlgebraToken(), sr, mul_comm)
end

function declare_commutative_semiring(theory::TheorySnapshot, sr::Semiring, prefix::String, name::String)
    _verify_semiring_in_theory(theory, sr, "declare_commutative_semiring")
    t1, mc = declare_axiom(theory, "$(prefix).mul_comm", "$(name) multiplicative commutativity", commutativity_formula(operation(sr.multiplicative)))
    return t1, commutative_semiring(t1, sr, mc)
end

# ---------------------------------------------------------------------------
# Stage P2A-R: Ring, UnitalRing, CommutativeRing
# ---------------------------------------------------------------------------

struct Ring
    additive::AbelianGroup
    multiplicative::Semigroup
    left_distributivity::AlgebraicEvidence
    right_distributivity::AlgebraicEvidence

    function Ring(::_AlgebraToken, additive::AbelianGroup, multiplicative::Semigroup,
            left_distributivity::AlgebraicEvidence, right_distributivity::AlgebraicEvidence)
        return new(additive, multiplicative, left_distributivity, right_distributivity)
    end
end

function ring(theory::TheorySnapshot, add_ag::AbelianGroup, mul_sg::Semigroup,
        ldist::AlgebraicEvidence, rdist::AlgebraicEvidence)
    _verify_abelian_group_in_theory(theory, add_ag, "Ring additive")
    _verify_semigroup_in_theory(theory, mul_sg, "Ring multiplicative")
    algebra_carrier(add_ag).decl == algebra_carrier(mul_sg).decl ||
        throw(ArgumentError("Ring additive and multiplicative structures must share the same carrier"))
    add_op = operation(add_ag); mul_op = operation(mul_sg)
    _verify_evidence(theory, ldist, left_distributivity_formula(add_op, mul_op), "Ring left distributivity")
    _verify_evidence(theory, rdist, right_distributivity_formula(add_op, mul_op), "Ring right distributivity")
    return Ring(_AlgebraToken(), add_ag, mul_sg, ldist, rdist)
end

function declare_ring(theory::TheorySnapshot, add_ag::AbelianGroup, mul_sg::Semigroup,
        prefix::String, name::String)
    _verify_abelian_group_in_theory(theory, add_ag, "declare_ring additive")
    _verify_semigroup_in_theory(theory, mul_sg, "declare_ring multiplicative")
    algebra_carrier(add_ag).decl == algebra_carrier(mul_sg).decl ||
        throw(ArgumentError("Ring additive and multiplicative structures must share the same carrier"))
    add_op = operation(add_ag); mul_op = operation(mul_sg)
    t1, ldist = declare_axiom(theory, "$(prefix).left_dist", "$(name) left distributivity", left_distributivity_formula(add_op, mul_op))
    t2, rdist = declare_axiom(t1, "$(prefix).right_dist", "$(name) right distributivity", right_distributivity_formula(add_op, mul_op))
    return t2, ring(t2, add_ag, mul_sg, ldist, rdist)
end

struct UnitalRing
    ring::Ring
    multiplicative_monoid::Monoid

    function UnitalRing(::_AlgebraToken, ring::Ring, multiplicative_monoid::Monoid)
        return new(ring, multiplicative_monoid)
    end
end

function unital_ring(theory::TheorySnapshot, r::Ring, mul_mon::Monoid)
    _verify_ring_in_theory(theory, r, "UnitalRing base ring")
    _verify_monoid_in_theory(theory, mul_mon, "UnitalRing multiplicative monoid")
    structure_identity(mul_mon.semigroup) == structure_identity(r.multiplicative) ||
        throw(ArgumentError("UnitalRing multiplicative Monoid semigroup does not match Ring multiplicative Semigroup"))
    return UnitalRing(_AlgebraToken(), r, mul_mon)
end

function declare_unital_ring(theory::TheorySnapshot, r::Ring, prefix::String, name::String)
    _verify_ring_in_theory(theory, r, "declare_unital_ring base ring")
    t1, mul_mon = declare_monoid(theory, r.multiplicative, "$(prefix).mul_mon", "$(name) multiplicative monoid";
        nonempty=r.additive.group.monoid.nonempty)
    return t1, unital_ring(t1, r, mul_mon)
end

struct CommutativeRing
    unital_ring::UnitalRing
    mul_commutativity::AlgebraicEvidence

    function CommutativeRing(::_AlgebraToken, unital_ring::UnitalRing, mul_commutativity::AlgebraicEvidence)
        return new(unital_ring, mul_commutativity)
    end
end

function commutative_ring(theory::TheorySnapshot, ur::UnitalRing, mul_comm::AlgebraicEvidence)
    _verify_unital_ring_in_theory(theory, ur, "CommutativeRing")
    _verify_evidence(theory, mul_comm, commutativity_formula(operation(ur.ring.multiplicative)), "CommutativeRing multiplicative commutativity")
    return CommutativeRing(_AlgebraToken(), ur, mul_comm)
end

function declare_commutative_ring(theory::TheorySnapshot, ur::UnitalRing, prefix::String, name::String)
    _verify_unital_ring_in_theory(theory, ur, "declare_commutative_ring")
    t1, mc = declare_axiom(theory, "$(prefix).mul_comm", "$(name) multiplicative commutativity", commutativity_formula(operation(ur.ring.multiplicative)))
    return t1, commutative_ring(t1, ur, mc)
end

# ---------------------------------------------------------------------------
# Validators, Accessors, Forgetful Projections & Structure Identity
# ---------------------------------------------------------------------------

function _verify_semiring_in_theory(theory::TheorySnapshot, sr::Semiring, label::String="Semiring")
    _verify_commutative_monoid_in_theory(theory, sr.additive, "$(label) additive")
    _verify_monoid_in_theory(theory, sr.multiplicative, "$(label) multiplicative")
    algebra_carrier(sr.additive).decl == algebra_carrier(sr.multiplicative).decl ||
        throw(ArgumentError("$(label) carrier mismatch"))
    add_op = operation(sr.additive); mul_op = operation(sr.multiplicative)
    zero_sym = sr.additive.monoid.identity_sym
    _verify_evidence(theory, sr.left_distributivity, left_distributivity_formula(add_op, mul_op), "$(label) left distributivity")
    _verify_evidence(theory, sr.right_distributivity, right_distributivity_formula(add_op, mul_op), "$(label) right distributivity")
    _verify_evidence(theory, sr.left_zero_absorption, left_zero_absorption_formula(mul_op, zero_sym), "$(label) left zero absorption")
    _verify_evidence(theory, sr.right_zero_absorption, right_zero_absorption_formula(mul_op, zero_sym), "$(label) right zero absorption")
    return sr
end

function _verify_ring_in_theory(theory::TheorySnapshot, r::Ring, label::String="Ring")
    _verify_abelian_group_in_theory(theory, r.additive, "$(label) additive")
    _verify_semigroup_in_theory(theory, r.multiplicative, "$(label) multiplicative")
    algebra_carrier(r.additive).decl == algebra_carrier(r.multiplicative).decl ||
        throw(ArgumentError("$(label) carrier mismatch"))
    add_op = operation(r.additive); mul_op = operation(r.multiplicative)
    _verify_evidence(theory, r.left_distributivity, left_distributivity_formula(add_op, mul_op), "$(label) left distributivity")
    _verify_evidence(theory, r.right_distributivity, right_distributivity_formula(add_op, mul_op), "$(label) right distributivity")
    return r
end

function _verify_unital_ring_in_theory(theory::TheorySnapshot, ur::UnitalRing, label::String="UnitalRing")
    _verify_ring_in_theory(theory, ur.ring, label)
    _verify_monoid_in_theory(theory, ur.multiplicative_monoid, "$(label) multiplicative monoid")
    structure_identity(ur.multiplicative_monoid.semigroup) == structure_identity(ur.ring.multiplicative) ||
        throw(ArgumentError("$(label) multiplicative semigroup mismatch"))
    return ur
end

function _verify_commutative_ring_in_theory(theory::TheorySnapshot, cr::CommutativeRing, label::String="CommutativeRing")
    _verify_unital_ring_in_theory(theory, cr.unital_ring, label)
    _verify_evidence(theory, cr.mul_commutativity, commutativity_formula(operation(cr.unital_ring.ring.multiplicative)), "$(label) multiplicative commutativity")
    return cr
end

const RingLikeStructure = Union{Semiring, CommutativeSemiring, Ring, UnitalRing, CommutativeRing}

algebra_carrier(sr::Semiring) = algebra_carrier(sr.additive)
algebra_carrier(csr::CommutativeSemiring) = algebra_carrier(csr.semiring)
algebra_carrier(r::Ring) = algebra_carrier(r.additive)
algebra_carrier(ur::UnitalRing) = algebra_carrier(ur.ring)
algebra_carrier(cr::CommutativeRing) = algebra_carrier(cr.unital_ring)

additive_operation(sr::Semiring) = operation(sr.additive)
additive_operation(csr::CommutativeSemiring) = operation(csr.semiring.additive)
additive_operation(r::Ring) = operation(r.additive)
additive_operation(ur::UnitalRing) = operation(ur.ring.additive)
additive_operation(cr::CommutativeRing) = operation(cr.unital_ring.ring.additive)

multiplicative_operation(sr::Semiring) = operation(sr.multiplicative)
multiplicative_operation(csr::CommutativeSemiring) = operation(csr.semiring.multiplicative)
multiplicative_operation(r::Ring) = operation(r.multiplicative)
multiplicative_operation(ur::UnitalRing) = operation(ur.ring.multiplicative)
multiplicative_operation(cr::CommutativeRing) = operation(cr.unital_ring.ring.multiplicative)

zero_sym(sr::Semiring) = sr.additive.monoid.identity_sym
zero_sym(csr::CommutativeSemiring) = zero_sym(csr.semiring)
zero_sym(r::Ring) = r.additive.group.monoid.identity_sym
zero_sym(ur::UnitalRing) = zero_sym(ur.ring)
zero_sym(cr::CommutativeRing) = zero_sym(cr.unital_ring)

one_sym(sr::Semiring) = sr.multiplicative.identity_sym
one_sym(csr::CommutativeSemiring) = one_sym(csr.semiring)
one_sym(ur::UnitalRing) = ur.multiplicative_monoid.identity_sym
one_sym(cr::CommutativeRing) = one_sym(cr.unital_ring)

neg_sym(r::Ring) = r.additive.group.inverse_sym
neg_sym(ur::UnitalRing) = neg_sym(ur.ring)
neg_sym(cr::CommutativeRing) = neg_sym(cr.unital_ring)

forget_to_semiring(sr::Semiring) = sr
forget_to_semiring(csr::CommutativeSemiring) = csr.semiring
function forget_to_semiring(theory::TheorySnapshot, ur::UnitalRing, lzero::AlgebraicEvidence, rzero::AlgebraicEvidence)
    return semiring(theory, forget_to_commutative_monoid(ur.ring.additive), ur.multiplicative_monoid,
        ur.ring.left_distributivity, ur.ring.right_distributivity, lzero, rzero)
end

forget_to_ring(r::Ring) = r
forget_to_ring(ur::UnitalRing) = ur.ring
forget_to_ring(cr::CommutativeRing) = cr.unital_ring.ring

forget_to_unital_ring(ur::UnitalRing) = ur
forget_to_unital_ring(cr::CommutativeRing) = cr.unital_ring

function structure_identity(sr::Semiring)
    return (kind = :Semiring,
            additive = structure_identity(sr.additive),
            multiplicative = structure_identity(sr.multiplicative),
            left_distributivity = declaration_ref(sr.left_distributivity),
            right_distributivity = declaration_ref(sr.right_distributivity),
            left_zero_absorption = declaration_ref(sr.left_zero_absorption),
            right_zero_absorption = declaration_ref(sr.right_zero_absorption))
end

function structure_identity(csr::CommutativeSemiring)
    return (kind = :CommutativeSemiring,
            semiring = structure_identity(csr.semiring),
            mul_commutativity = declaration_ref(csr.mul_commutativity))
end

function structure_identity(r::Ring)
    return (kind = :Ring,
            additive = structure_identity(r.additive),
            multiplicative = structure_identity(r.multiplicative),
            left_distributivity = declaration_ref(r.left_distributivity),
            right_distributivity = declaration_ref(r.right_distributivity))
end

function structure_identity(ur::UnitalRing)
    return (kind = :UnitalRing,
            ring = structure_identity(ur.ring),
            multiplicative_monoid = structure_identity(ur.multiplicative_monoid))
end

function structure_identity(cr::CommutativeRing)
    return (kind = :CommutativeRing,
            unital_ring = structure_identity(cr.unital_ring),
            mul_commutativity = declaration_ref(cr.mul_commutativity))
end
