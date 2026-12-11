# Algebra Phase 3A — Generic Finite Ring Property Analysis, Finite Integral Domain
# to Field Construction (F8), and Quotient Ring Property Analysis.
#
# Never inspects type names (e.g., never `ring isa PrimeField`).
# Always verifies finite ring axioms on the actual effective carrier and operations
# before reporting any ring-theoretic classification.

# ---------------------------------------------------------------------------
# 1. Finite Ring Axiom Verification
# ---------------------------------------------------------------------------

"""
    verify_finite_ring_axioms(b::RingRoleBindings; budget=200_000) -> RingPropertyEvidence

Exhaustively verify all ring axioms on a complete finite carrier with decidable equality:
- additive closure, associativity, commutativity, identity `0`, additive inverses
- multiplicative closure, associativity
- left & right distributivity
- if `b.has_one`: left & right multiplicative identity `1`.

If any axiom fails, returns `:REFUTED` with a counterexample witness so downstream
ring-theoretic analyses refuse to report invalid classifications.
"""
function verify_finite_ring_axioms(b::RingRoleBindings; budget::Int = 200_000)::RingPropertyEvidence
    if !_r_is_complete_decidable(b)
        return RingPropertyEvidence(:ring_axioms, :UNKNOWN, :unknown,
            "incomplete or undecidable carrier $(b.ring_name)", nothing,
            "Cannot exhaustively verify ring axioms without complete finite enumeration and decidable equality.",
            b.fingerprint)
    end
    elems = b.carrier.elements
    n = length(elems)
    isempty(elems) && return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
        "empty carrier $(b.ring_name)", nothing, "Ring carrier must be nonempty.", b.fingerprint)

    steps = 0
    # Unary / single-element checks: 0-identity, additive inverse, 1-identity
    for x in elems
        steps += 1
        steps > budget && return RingPropertyEvidence(:ring_axioms, :BUDGET_EXHAUSTED, :finite_sample,
            "budget=$(budget)", nothing, "Budget exhausted during ring axiom check.", b.fingerprint)
        # x + 0 = x and 0 + x = x
        if _r_eq(b, _r_add(b, x, b.zero_val), x) != :EQUAL ||
           _r_eq(b, _r_add(b, b.zero_val, x), x) != :EQUAL
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :additive_identity, x = x),
                "Additive identity failed for $(repr(x)).", b.fingerprint)
        end
        # Additive inverse
        has_inv = false
        if b.neg_op !== nothing
            nx = apply_effective_op(b.neg_op, x)
            has_inv = (_r_eq(b, _r_add(b, x, nx), b.zero_val) == :EQUAL &&
                       _r_eq(b, _r_add(b, nx, x), b.zero_val) == :EQUAL)
        else
            has_inv = any(y -> _r_eq(b, _r_add(b, x, y), b.zero_val) == :EQUAL, elems)
        end
        if !has_inv
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :additive_inverse, x = x),
                "Additive inverse failed for $(repr(x)).", b.fingerprint)
        end
        # Multiplicative identity (if unital)
        if b.has_one
            if _r_eq(b, _r_mul(b, x, b.one_val), x) != :EQUAL ||
               _r_eq(b, _r_mul(b, b.one_val, x), x) != :EQUAL
                return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                    "complete finite carrier (n=$(n))", (axiom = :multiplicative_identity, x = x),
                    "Multiplicative identity failed for $(repr(x)).", b.fingerprint)
            end
        end
    end

    # Binary checks: additive commutativity
    for x in elems, y in elems
        steps += 1
        steps > budget && return RingPropertyEvidence(:ring_axioms, :BUDGET_EXHAUSTED, :finite_sample,
            "budget=$(budget)", nothing, "Budget exhausted during additive commutativity check.", b.fingerprint)
        if _r_eq(b, _r_add(b, x, y), _r_add(b, y, x)) != :EQUAL
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :additive_commutativity, x = x, y = y),
                "Additive commutativity failed on ($(repr(x)), $(repr(y))).", b.fingerprint)
        end
    end

    # Ternary checks: additive assoc, multiplicative assoc, left & right distributivity
    for x in elems, y in elems, z in elems
        steps += 1
        steps > budget && return RingPropertyEvidence(:ring_axioms, :BUDGET_EXHAUSTED, :finite_sample,
            "budget=$(budget)", nothing, "Budget exhausted during ternary ring axiom check.", b.fingerprint)
        if _r_eq(b, _r_add(b, _r_add(b, x, y), z), _r_add(b, x, _r_add(b, y, z))) != :EQUAL
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :additive_associativity, x = x, y = y, z = z),
                "Additive associativity failed.", b.fingerprint)
        end
        if _r_eq(b, _r_mul(b, _r_mul(b, x, y), z), _r_mul(b, x, _r_mul(b, y, z))) != :EQUAL
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :multiplicative_associativity, x = x, y = y, z = z),
                "Multiplicative associativity failed.", b.fingerprint)
        end
        if _r_eq(b, _r_mul(b, x, _r_add(b, y, z)), _r_add(b, _r_mul(b, x, y), _r_mul(b, x, z))) != :EQUAL
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :left_distributivity, x = x, y = y, z = z),
                "Left distributivity failed.", b.fingerprint)
        end
        if _r_eq(b, _r_mul(b, _r_add(b, x, y), z), _r_add(b, _r_mul(b, x, z), _r_mul(b, y, z))) != :EQUAL
            return RingPropertyEvidence(:ring_axioms, :REFUTED, :finite_model_verified,
                "complete finite carrier (n=$(n))", (axiom = :right_distributivity, x = x, y = y, z = z),
                "Right distributivity failed.", b.fingerprint)
        end
    end

    return RingPropertyEvidence(:ring_axioms, :VERIFIED, :finite_model_verified,
        "complete finite carrier (n=$(n)) of $(b.ring_name)",
        (order = n, unital = b.has_one),
        "Verified all $(b.has_one ? "unital " : "")ring axioms exhaustively on $(n) elements.", b.fingerprint)
end

# ---------------------------------------------------------------------------
# 2. Comprehensive Ring Property Inspection (`inspect_ring_properties`)
# ---------------------------------------------------------------------------

struct RingPropertyReport
    bindings::RingRoleBindings
    ring_axioms::RingPropertyEvidence
    is_unital::RingPropertyEvidence
    is_commutative::RingPropertyEvidence
    is_nontrivial::RingPropertyEvidence
    unit_group::Union{Nothing, EffectiveUnitGroup}
    left_zero_divisors::Union{Nothing, Vector{ZeroDivisorWitness}}
    right_zero_divisors::Union{Nothing, Vector{ZeroDivisorWitness}}
    idempotents::Union{Nothing, Vector{IdempotentResult}}
    nilpotents::Union{Nothing, Vector{NilpotentResult}}
    center::Union{Nothing, EffectiveRingCenter}
    is_integral_domain::RingPropertyEvidence
    is_division_ring::RingPropertyEvidence
    is_field::RingPropertyEvidence
    requested_properties::Set{Symbol}
end

"""
    inspect_ring_properties(b::RingRoleBindings; properties=:all, budget=200_000)
        -> RingPropertyReport

Analyze ring-theoretic properties of `b` purely from its effective carrier,
operations, and equality decider (never from type names).
`properties` may be `:all` or a collection of symbols from:
`(:commutative, :nontrivial, :units, :zero_divisors, :idempotents, :nilpotents, :center, :integral_domain, :division_ring, :field)`.
"""
function inspect_ring_properties(
        b::RingRoleBindings;
        properties = :all,
        budget::Int = 200_000)::RingPropertyReport
    all_props = Set([:commutative, :nontrivial, :units, :zero_divisors, :idempotents,
                     :nilpotents, :center, :integral_domain, :division_ring, :field])
    req = properties === :all ? all_props : Set{Symbol}(properties)

    unk(prop, msg) = RingPropertyEvidence(prop, :UNKNOWN, :unknown,
        "$(b.ring_name)", nothing, msg, b.fingerprint)

    # Step 1: Verify finite ring axioms first
    axioms_ev = verify_finite_ring_axioms(b; budget=budget)
    unital_ev = b.has_one ?
        RingPropertyEvidence(:unital, axioms_ev.status == :VERIFIED ? :VERIFIED : axioms_ev.status,
            axioms_ev.source, axioms_ev.scope, b.one_val,
            "Multiplicative identity 1 = $(repr(b.one_val)).", b.fingerprint) :
        RingPropertyEvidence(:unital, :REFUTED, :computational,
            "$(b.ring_name)", nothing, "No multiplicative identity declared.", b.fingerprint)

    if axioms_ev.status != :VERIFIED
        reason = "Ring axioms not verified (status=$(axioms_ev.status)); refusing to certify ring-theoretic properties."
        return RingPropertyReport(
            b, axioms_ev, unital_ev,
            unk(:commutative, reason), unk(:nontrivial, reason),
            nothing, nothing, nothing, nothing, nothing, nothing,
            unk(:integral_domain, reason), unk(:division_ring, reason), unk(:field, reason),
            req)
    end

    elems = b.carrier.elements
    n = length(elems)
    scope = "complete finite carrier (n=$(n)) of $(b.ring_name)"

    # Nontriviality: 0 ≠ 1 (for unital) or ∃x, x ≠ 0 (for non-unital)
    nontriv_ev = if b.has_one
        eq01 = _r_eq(b, b.zero_val, b.one_val)
        if eq01 == :NOT_EQUAL
            RingPropertyEvidence(:nontrivial, :VERIFIED, :finite_model_verified, scope,
                (zero = b.zero_val, one = b.one_val), "Verified 0 ≠ 1.", b.fingerprint)
        elseif eq01 == :EQUAL
            RingPropertyEvidence(:nontrivial, :REFUTED, :finite_model_verified, scope,
                (zero = b.zero_val, one = b.one_val), "Zero ring: 0 = 1.", b.fingerprint)
        else
            unk(:nontrivial, "Cannot decide whether 0 = 1.")
        end
    else
        nz = findfirst(x -> _r_eq(b, x, b.zero_val) == :NOT_EQUAL, elems)
        nz !== nothing ?
            RingPropertyEvidence(:nontrivial, :VERIFIED, :finite_model_verified, scope, elems[nz],
                "Found nonzero element $(repr(elems[nz])).", b.fingerprint) :
            RingPropertyEvidence(:nontrivial, :REFUTED, :finite_model_verified, scope, nothing,
                "All elements equal 0 (zero ring).", b.fingerprint)
    end

    # Commutativity
    need_comm = (:commutative in req) || (:integral_domain in req) || (:field in req)
    comm_ev = if need_comm
        witness = nothing
        for x in elems, y in elems
            if _r_eq(b, _r_mul(b, x, y), _r_mul(b, y, x)) != :EQUAL
                witness = (x = x, y = y, xy = _r_mul(b, x, y), yx = _r_mul(b, y, x))
                break
            end
        end
        witness === nothing ?
            RingPropertyEvidence(:commutative, :VERIFIED, :finite_model_verified, scope, nothing,
                "Verified a·b = b·a for all $(n)×$(n) pairs.", b.fingerprint) :
            RingPropertyEvidence(:commutative, :REFUTED, :finite_model_verified, scope, witness,
                "Noncommutative witness: $(repr(witness.x))·$(repr(witness.y)) ≠ $(repr(witness.y))·$(repr(witness.x)).",
                b.fingerprint)
    else
        unk(:commutative, "Not requested.")
    end

    # Units / Unit Group
    need_units = (:units in req) || (:division_ring in req) || (:field in req)
    ug = need_units ? construct_unit_group(b; budget=budget) : nothing

    # Zero Divisors
    need_zd = (:zero_divisors in req) || (:integral_domain in req)
    zd_res = need_zd ? find_zero_divisors(b; budget=budget) : nothing
    l_zds = zd_res === nothing ? nothing : zd_res.left
    r_zds = zd_res === nothing ? nothing : zd_res.right

    # Idempotents, Nilpotents, Center
    idems = (:idempotents in req) ? find_idempotents(b).elements : nothing
    nils  = (:nilpotents in req)  ? find_nilpotents(b).elements : nothing
    cent  = (:center in req)      ? compute_ring_center(b; budget=budget) : nothing

    # Integral Domain: unital ∧ commutative ∧ nontrivial ∧ no zero divisors
    id_ev = if (:integral_domain in req)
        if !b.has_one
            RingPropertyEvidence(:integral_domain, :REFUTED, :finite_model_verified, scope, nothing,
                "Not an integral domain: ring is not unital.", b.fingerprint)
        elseif nontriv_ev.status != :VERIFIED
            RingPropertyEvidence(:integral_domain, :REFUTED, :finite_model_verified, scope, nontriv_ev.witness,
                "Not an integral domain: ring is trivial (0 = 1).", b.fingerprint)
        elseif comm_ev.status != :VERIFIED
            RingPropertyEvidence(:integral_domain, :REFUTED, :finite_model_verified, scope, comm_ev.witness,
                "Not an integral domain: multiplication is not commutative.", b.fingerprint)
        elseif zd_res !== nothing && zd_res.status == :VERIFIED && isempty(zd_res.left) && isempty(zd_res.right)
            RingPropertyEvidence(:integral_domain, :VERIFIED, :finite_model_verified, scope, nothing,
                "Verified nontrivial commutative unital ring with no nonzero zero divisors.", b.fingerprint)
        else
            w = (zd_res !== nothing && !isempty(zd_res.left)) ? zd_res.left[1] : nothing
            RingPropertyEvidence(:integral_domain, :REFUTED, :finite_model_verified, scope, w,
                "Not an integral domain: ring has nonzero zero divisors.", b.fingerprint)
        end
    else
        unk(:integral_domain, "Not requested.")
    end

    # Division Ring: unital ∧ nontrivial ∧ every nonzero element is a two-sided unit
    nonzero_count = count(x -> _r_eq(b, x, b.zero_val) == :NOT_EQUAL, elems)
    dr_ev = if (:division_ring in req) || (:field in req)
        if !b.has_one
            RingPropertyEvidence(:division_ring, :REFUTED, :finite_model_verified, scope, nothing,
                "Not a division ring: ring is not unital.", b.fingerprint)
        elseif nontriv_ev.status != :VERIFIED
            RingPropertyEvidence(:division_ring, :REFUTED, :finite_model_verified, scope, nontriv_ev.witness,
                "Not a division ring: zero ring (0 = 1).", b.fingerprint)
        elseif ug !== nothing && ug.status == :VERIFIED && ug.order == nonzero_count
            RingPropertyEvidence(:division_ring, :VERIFIED, :finite_model_verified, scope,
                (unit_count = ug.order, nonzero_count = nonzero_count),
                "Verified nontrivial unital ring where all $(nonzero_count) nonzero elements are two-sided units.",
                b.fingerprint)
        else
            nonunit = findfirst(x -> _r_eq(b, x, b.zero_val) == :NOT_EQUAL &&
                !any(u -> _r_eq(b, u, x) == :EQUAL, ug === nothing ? Any[] : ug.elements), elems)
            w = nonunit === nothing ? nothing : elems[nonunit]
            RingPropertyEvidence(:division_ring, :REFUTED, :finite_model_verified, scope, w,
                "Not a division ring: nonzero element $(repr(w)) is not a two-sided unit.", b.fingerprint)
        end
    else
        unk(:division_ring, "Not requested.")
    end

    # Field: division ring ∧ commutative
    field_ev = if (:field in req)
        if dr_ev.status == :VERIFIED && comm_ev.status == :VERIFIED
            RingPropertyEvidence(:field, :VERIFIED, :finite_model_verified, scope,
                (order = n, unit_count = ug.order),
                "Verified finite field of order $(n): nontrivial commutative division ring.", b.fingerprint)
        elseif dr_ev.status == :REFUTED
            RingPropertyEvidence(:field, :REFUTED, :finite_model_verified, scope, dr_ev.witness,
                "Not a field: $(dr_ev.explanation)", b.fingerprint)
        else
            RingPropertyEvidence(:field, :REFUTED, :finite_model_verified, scope, comm_ev.witness,
                "Not a field: $(comm_ev.explanation)", b.fingerprint)
        end
    else
        unk(:field, "Not requested.")
    end

    return RingPropertyReport(
        b, axioms_ev, unital_ev, comm_ev, nontriv_ev,
        ug, l_zds, r_zds, idems, nils, cent,
        id_ev, dr_ev, field_ev, req)
end

# ---------------------------------------------------------------------------
# 3. Finite Integral Domain ⇒ Field Effective Construction (F8)
# ---------------------------------------------------------------------------

"""
    finite_integral_domain_to_field(b::RingRoleBindings; budget=200_000)

F8 (effective finite construction): Given a complete finite commutative nontrivial
ring with no zero divisors, constructs the explicit multiplicative inverse map
for every nonzero element by finite injectivity ⇒ surjectivity of `x ↦ a·x`,
and returns a verified `RingPropertyReport` with `is_field.status == :VERIFIED`.
"""
function finite_integral_domain_to_field(b::RingRoleBindings; budget::Int = 200_000)
    rep = inspect_ring_properties(b; properties=[:commutative, :nontrivial, :zero_divisors, :integral_domain], budget=budget)
    if rep.is_integral_domain.status != :VERIFIED
        return (status = :REFUTED, inverses = Dict{Any, Any}(), report = rep,
                explanation = "Input is not a verified finite integral domain: $(rep.is_integral_domain.explanation)")
    end
    # By finite pigeonhole: for each a ≠ 0, x ↦ a·x is injective on the finite carrier
    # (since a·x = a·y ⇒ a·(x-y) = 0 ⇒ x = y), hence surjective onto R, so ∃!u with a·u = 1.
    inv_map = Dict{Any, Any}()
    for a in b.carrier.elements
        _r_eq(b, a, b.zero_val) == :EQUAL && continue
        found = nothing
        for u in b.carrier.elements
            if _r_eq(b, _r_mul(b, a, u), b.one_val) == :EQUAL &&
               _r_eq(b, _r_mul(b, u, a), b.one_val) == :EQUAL
                found = u
                break
            end
        end
        found === nothing && error("Internal error: finite integral domain element $(repr(a)) had no inverse")
        inv_map[a] = found
    end
    full_rep = inspect_ring_properties(b; properties=[:commutative, :nontrivial, :units, :division_ring, :field], budget=budget)
    return (status = :VERIFIED, inverses = inv_map, report = full_rep,
            explanation = "Constructed inverses for all $(length(inv_map)) nonzero elements via finite injectivity ⇒ surjectivity.")
end

# ---------------------------------------------------------------------------
# 4. Quotient Ring Property Analysis (Reusing Phase 2C Ideal & Congruence)
# ---------------------------------------------------------------------------

"""
    analyze_quotient_ring(spec::GenerativeTheorySpec, rep::EffectiveRepresentation,
        b::RingRoleBindings, generators::AbstractVector;
        zero_op::NullaryOperation, add_op::BinaryOperation, mul_op::BinaryOperation,
        neg_op::Union{Nothing, UnaryOperation}=nothing,
        one_op::Union{Nothing, NullaryOperation}=nothing,
        budget::Int=200_000)

End-to-end Phase 2C → Phase 3A pipeline:
1. Generate the two-sided ideal `I = (generators)` via Phase 2C `generate_ideal`.
2. Build the ring congruence `Cg(I)` via `ideal_to_ring_congruence`.
3. Realize the effective quotient ring `R/I` via `realize_generated_quotient`.
4. Bind `RingRoleBindings` on `R/I` and run `inspect_ring_properties`.
"""
function analyze_quotient_ring(
        spec::GenerativeTheorySpec,
        rep::EffectiveRepresentation,
        b::RingRoleBindings,
        generators::AbstractVector;
        add_op::BinaryOperation,
        mul_op::BinaryOperation,
        zero_op::NullaryOperation,
        neg_op::Union{Nothing, UnaryOperation} = nothing,
        one_op::Union{Nothing, NullaryOperation} = nothing,
        budget::Int = 200_000)
    carrier = b.carrier.carrier
    ideal = generate_ideal(spec, rep, carrier, generators;
        add_op=add_op, mul_op=mul_op, zero_op=zero_op, neg_op=neg_op, budget=budget)
    ideal.status == :SUCCESS || throw(ArgumentError("Ideal generation did not succeed: $(ideal.status)"))

    cong = ideal_to_ring_congruence(spec, rep, carrier, ideal; zero_op=zero_op)
    cong.status == :SUCCESS || throw(ArgumentError("Ideal-to-congruence did not succeed: $(cong.status)"))

    q_res = realize_generated_quotient(cong; budget=budget)
    q_res.status == :SUCCESS || throw(ArgumentError("Quotient realization failed: $(q_res.status)"))
    q_alg = q_res.value
    ck = carrier.decl.semantic_key
    q_classes = q_alg.quotient_carriers[ck]
    proj = q_alg.projections[ck]
    add_tbl = q_alg.quotient_operations[operation_key(add_op)]
    mul_tbl = q_alg.quotient_operations[operation_key(mul_op)]

    q_ec = finite_carrier_representation(spec.theory, carrier, q_classes;
        eq_decider=(c1, c2) -> c1.class_index == c2.class_index ? :EQUAL : :NOT_EQUAL)
    q_add = freeze_operation_callback(spec.theory, add_op, [q_ec, q_ec], q_ec, (c1, c2) -> add_tbl[(c1, c2)])
    q_mul = freeze_operation_callback(spec.theory, mul_op, [q_ec, q_ec], q_ec, (c1, c2) -> mul_tbl[(c1, c2)])
    q_neg = if neg_op === nothing
        nothing
    else
        neg_tbl = q_alg.quotient_operations[operation_key(neg_op)]
        freeze_operation_callback(spec.theory, neg_op, [q_ec], q_ec, c1 -> neg_tbl[(c1,)])
    end
    q_zero = proj(b.zero_val)
    q_one = b.has_one ? proj(b.one_val) : nothing

    q_bindings = ring_role_bindings(q_ec, q_add, q_mul, q_zero;
        neg_op=q_neg, one_val=q_one, has_one=b.has_one,
        ring_name="$(b.ring_name)/I")
    q_report = inspect_ring_properties(q_bindings; budget=budget)

    return (ideal = ideal, congruence = cong, quotient_algebra = q_alg,
            quotient_bindings = q_bindings, report = q_report)
end
