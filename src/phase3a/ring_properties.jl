# Algebra Phase 3A — Ring-Theoretic Property Contracts, Constructive Logic Boundary & Evidence.
#
# Reuses Phase 2A (`Ring`, `UnitalRing`, `CommutativeRing`, `IntegralDomain`,
# `DivisionRing`, `Field`, `RingHomomorphism`, `UnitalRingHomomorphism`) and
# GEN4A (`EffectiveCarrier`, `EffectiveOperation`, `EffectiveRepresentation`,
# `decide_equality`) without creating duplicate structure types.

const VALID_RING_PROPERTY_STATUSES = (
    :VERIFIED,
    :REFUTED,
    :UNKNOWN,
    :INCONCLUSIVE,
    :UNSUPPORTED,
    :BUDGET_EXHAUSTED,
)

const VALID_RING_EVIDENCE_SOURCES = (
    :kernel_checked,
    :theory_axiom,
    :finite_model_verified,
    :finite_sample,
    :computational,
    :unknown,
)

"""
    RingPropertyEvidence

Structured evidence for a ring-theoretic property, explicitly recording:
- `property`: property name (e.g. `:commutative`, `:nontrivial`, `:field`, `:unit`)
- `status`: one of `VALID_RING_PROPERTY_STATUSES`
- `source`: one of `VALID_RING_EVIDENCE_SOURCES`
- `scope`: description of validity scope (e.g. `"complete finite model (n=5)"`, `"abstract universal theorem"`)
- `witness`: optional witness (counterexample, inverse, zero-divisor pair, `Theorem`, etc.)
- `explanation`: human-readable justification
- `ring_fingerprint`: identity hash binding this evidence to a specific ring & representation
"""
struct RingPropertyEvidence
    property::Symbol
    status::Symbol
    source::Symbol
    scope::String
    witness::Any
    explanation::String
    ring_fingerprint::UInt64

    function RingPropertyEvidence(
            property::Symbol,
            status::Symbol,
            source::Symbol,
            scope::String,
            witness::Any,
            explanation::String,
            ring_fingerprint::UInt64)
        status in VALID_RING_PROPERTY_STATUSES ||
            throw(ArgumentError("Invalid ring property status: $(status)"))
        source in VALID_RING_EVIDENCE_SOURCES ||
            throw(ArgumentError("Invalid ring evidence source: $(source)"))
        return new(property, status, source, scope, witness, explanation, ring_fingerprint)
    end
end

"""
    verify_evidence_binding(ev::RingPropertyEvidence, expected_fp::UInt64) -> Bool

Verify that `ev` belongs to the ring/representation identified by `expected_fp`.
Prevents reusing stale evidence from a different ring or operation realization.
"""
verify_evidence_binding(ev::RingPropertyEvidence, expected_fp::UInt64)::Bool =
    ev.ring_fingerprint == expected_fp

"""
    RingRoleBindings

Explicit binding of a ring's effective carrier and operations (`+`, `·`, `0`, `-`,
and optional `1`) for structure-name-agnostic computation and verification.
"""
struct RingRoleBindings
    carrier::EffectiveCarrier
    add_op::EffectiveOperation
    mul_op::EffectiveOperation
    zero_val::Any
    neg_op::Union{Nothing, EffectiveOperation}
    one_val::Any
    has_one::Bool
    ring_name::String
    fingerprint::UInt64
end

function _compute_ring_fingerprint(
        carrier::EffectiveCarrier,
        add_op::EffectiveOperation,
        mul_op::EffectiveOperation,
        zero_val,
        neg_op,
        one_val,
        has_one::Bool)::UInt64
    return hash((
        objectid(carrier.theory),
        carrier.carrier.decl.semantic_key,
        operation_key(add_op.op),
        operation_key(mul_op.op),
        objectid(add_op),
        objectid(mul_op),
        zero_val,
        neg_op === nothing ? UInt64(0) : objectid(neg_op),
        has_one,
        has_one ? one_val : nothing,
    ))
end

"""
    ring_role_bindings(carrier, add_op, mul_op, zero_val;
        neg_op=nothing, one_val=nothing, has_one=(one_val !== nothing),
        ring_name=carrier.carrier.decl.display_name) -> RingRoleBindings

Construct explicit role bindings for effective ring-theoretic analysis.
"""
function ring_role_bindings(
        carrier::EffectiveCarrier,
        add_op::EffectiveOperation,
        mul_op::EffectiveOperation,
        zero_val;
        neg_op::Union{Nothing, EffectiveOperation} = nothing,
        one_val = nothing,
        has_one::Bool = (one_val !== nothing),
        ring_name::String = carrier.carrier.decl.display_name)
    carrier.is_valid_element(zero_val) ||
        throw(ArgumentError("zero_val $(repr(zero_val)) is not a valid element of carrier $(carrier.carrier.decl.semantic_key)"))
    if has_one
        carrier.is_valid_element(one_val) ||
            throw(ArgumentError("one_val $(repr(one_val)) is not a valid element of carrier $(carrier.carrier.decl.semantic_key)"))
    end
    fp = _compute_ring_fingerprint(carrier, add_op, mul_op, zero_val, neg_op, one_val, has_one)
    return RingRoleBindings(carrier, add_op, mul_op, zero_val, neg_op, one_val, has_one, ring_name, fp)
end

# Convenience evaluators on RingRoleBindings
_r_add(b::RingRoleBindings, x, y) = apply_effective_op(b.add_op, x, y)
_r_mul(b::RingRoleBindings, x, y) = apply_effective_op(b.mul_op, x, y)
_r_eq(b::RingRoleBindings, x, y)::Symbol = decide_equality(b.carrier, x, y)

function _r_neg(b::RingRoleBindings, x)
    if b.neg_op !== nothing
        return apply_effective_op(b.neg_op, x)
    end
    # Fallback on complete finite carrier: find y such that x + y = 0
    if b.carrier.is_complete_enumeration && b.carrier.elements !== nothing
        for y in b.carrier.elements
            if _r_eq(b, _r_add(b, x, y), b.zero_val) == :EQUAL
                return y
            end
        end
    end
    throw(ArgumentError("No negation operation available and additive inverse could not be found for $(repr(x))"))
end

_r_sub(b::RingRoleBindings, x, y) = _r_add(b, x, _r_neg(b, y))

function _r_is_complete_decidable(b::RingRoleBindings)::Bool
    return b.carrier.is_complete_enumeration &&
           b.carrier.elements !== nothing &&
           b.carrier.eq_decider !== nothing
end

# ---------------------------------------------------------------------------
# Constructive Logic Boundary Table & Formal Ring-Theoretic Formulas
# ---------------------------------------------------------------------------

"""
    CONSTRUCTIVE_LOGIC_IMPLICATIONS

Explicit machine-readable record of constructive vs classical-only implications
between ring-theoretic conditions in intuitionistic first-order logic (SetSemantics).
"""
const CONSTRUCTIVE_LOGIC_IMPLICATIONS = (
    (from = :disjunctive_nzd, to = :negated_nzd,
     constructively_provable = true,
     extra_conditions = Symbol[],
     note = "ab = 0 ⇒ (a = 0 ∨ b = 0) constructively implies (a ≠ 0 ∧ b ≠ 0) ⇒ ab ≠ 0."),
    (from = :negated_nzd, to = :disjunctive_nzd,
     constructively_provable = false,
     extra_conditions = [:excluded_middle_or_decidable_zero],
     note = "Requires Excluded Middle or decidable equality with 0; NOT constructively provable in general."),
    (from = :disjunctive_nzd, to = :nonzero_left_cancellation,
     constructively_provable = true,
     extra_conditions = [:ring_axioms],
     note = "a·b = a·c ⇒ a·(b - c) = 0 ⇒ a = 0 ∨ b - c = 0; with a ≠ 0, yields b - c = 0 ⇒ b = c."),
    (from = :negated_nzd, to = :nonzero_left_cancellation,
     constructively_provable = false,
     extra_conditions = [:equality_stability],
     note = "Yields ¬¬(b = c); deriving b = c requires equality stability ¬¬(x = y) ⇒ x = y."),
    (from = :nonzero_inverses, to = :nonzero_left_cancellation,
     constructively_provable = true,
     extra_conditions = [:unital_ring_axioms],
     note = "Multiply a·b = a·c on the left by a⁻¹ (proved as KernelChecked theorem in Phase 2A)."),
    (from = :nonzero_inverses, to = :nonzero_right_cancellation,
     constructively_provable = true,
     extra_conditions = [:unital_ring_axioms],
     note = "Multiply b·a = c·a on the right by a⁻¹ (proved as KernelChecked theorem in Phase 3A)."),
    (from = :nonzero_inverses, to = :negated_nzd,
     constructively_provable = true,
     extra_conditions = [:nontrivial_unital_ring],
     note = "If a ≠ 0, b ≠ 0 and ab = 0, multiplying by b⁻¹ and a⁻¹ yields 1 = 0, contradicting nontriviality."),
    (from = :nonzero_inverses, to = :disjunctive_nzd,
     constructively_provable = false,
     extra_conditions = [:decidable_zero_or_apartness],
     note = "To conclude a = 0 ∨ b = 0 from ab = 0, one must decide whether a = 0 or a ≠ 0 (or use apartness)."),
    (from = :field_hom_nontrivial_codomain, to = :negated_injectivity,
     constructively_provable = true,
     extra_conditions = [:unital_ring_homomorphism, :codomain_nontrivial],
     note = "Constructively proves a ≠ b ⇒ f(a) ≠ f(b). Deriving f(a) = f(b) ⇒ a = b requires equality stability."),
)

"""
    nonzero_right_cancellation_formula(R::Ring)

Formula: `∀p,q∈P_·, (¬(m2(p) =_R 0(m2(p))) ∧ (m2(p) =_R m2(q) ∧ mul(p) =_R mul(q))) ⇒ m1(p) =_R m1(q)`.
"""
function nonzero_right_cancellation_formula(R::Ring)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    z = zero_sym(R)
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    not_formula(element_equality_formula(S, apply_term(m2, p), apply_term(z, apply_term(m2, p)))),
                    and_formula(
                        element_equality_formula(S, apply_term(m2, p), apply_term(m2, q)),
                        element_equality_formula(S, apply_term(mul, p), apply_term(mul, q))
                    )
                ),
                element_equality_formula(S, apply_term(m1, p), apply_term(m1, q))
            )
        )
    )
end

"""
    is_unit_formula(UR::UnitalRing, a::FormalTerm; context=nothing)

Predicate `Unit(a) := ∃b∈R, ∀p,q∈P_·, ((m1(p)=a ∧ m2(p)=b) ⇒ mul(p)=1(a)) ∧ ((m1(q)=b ∧ m2(q)=a) ⇒ mul(q)=1(a))`.
"""
function is_unit_formula(UR::UnitalRing, a::FormalTerm; context=nothing)
    mul_op = multiplicative_operation(UR)
    S = algebra_carrier(UR).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    o = one_sym(UR)
    ctx_kw = context === nothing ? (;) : (context = context,)
    return exists_in(S; ctx_kw...) do b, ctx_b
        forall_in(P; context=ctx_b) do p, ctx_p
            forall_in(P; context=ctx_p) do q, ctx_q
                and_formula(
                    implies_formula(
                        and_formula(
                            element_equality_formula(S, apply_term(m1, p; context=ctx_q), a; formation_context=ctx_q),
                            element_equality_formula(S, apply_term(m2, p; context=ctx_q), b; formation_context=ctx_q)
                        ),
                        element_equality_formula(S, apply_term(mul, p; context=ctx_q), apply_term(o, a; context=ctx_q); formation_context=ctx_q)
                    ),
                    implies_formula(
                        and_formula(
                            element_equality_formula(S, apply_term(m1, q; context=ctx_q), b; formation_context=ctx_q),
                            element_equality_formula(S, apply_term(m2, q; context=ctx_q), a; formation_context=ctx_q)
                        ),
                        element_equality_formula(S, apply_term(mul, q; context=ctx_q), apply_term(o, a; context=ctx_q); formation_context=ctx_q)
                    )
                )
            end
        end
    end
end

"""
    central_element_formula(R::Ring, a::FormalTerm; context=nothing)

Predicate `Central(a) := ∀p,q∈P_·, ((m1(p)=a ∧ m2(p)=m1(q)) ∧ m2(q)=a) ⇒ mul(p)=mul(q)`
(i.e., `∀r∈R, a·r =_R r·a`).
"""
function central_element_formula(R::Ring, a::FormalTerm; context=nothing)
    mul_op = multiplicative_operation(R)
    S = algebra_carrier(R).symbol
    P = mul_op.presentation.product_carrier.symbol
    m1 = mul_op.presentation.proj1_sym; m2 = mul_op.presentation.proj2_sym; mul = mul_op.op_sym
    ctx_kw = context === nothing ? (;) : (context = context,)
    return forall_in(P; ctx_kw...) do p, ctx_p
        forall_in(P; context=ctx_p) do q, ctx_q
            implies_formula(
                and_formula(
                    and_formula(
                        element_equality_formula(S, apply_term(m1, p; context=ctx_q), a; formation_context=ctx_q),
                        element_equality_formula(S, apply_term(m2, p; context=ctx_q), apply_term(m1, q; context=ctx_q); formation_context=ctx_q)
                    ),
                    element_equality_formula(S, apply_term(m2, q; context=ctx_q), a; formation_context=ctx_q)
                ),
                element_equality_formula(S, apply_term(mul, p; context=ctx_q), apply_term(mul, q; context=ctx_q); formation_context=ctx_q)
            )
        end
    end
end
