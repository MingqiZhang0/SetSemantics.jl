# Algebra Phase 3B — Quotient Rings from EffectiveIdeals, Residue Fields κ(M) = R/M,
# Bridge from Localized / Residue Fields to GEN4C Exact Linear Solving,
# and Ideal Extension / Contraction / Prime Correspondence.

"""
    EffectiveQuotientRingResult

A genuine finite quotient ring `R/I` constructed from `b::RingRoleBindings` and a
verified `EffectiveIdeal` `I`, together with its full Phase 3A `RingPropertyReport`.
"""
struct EffectiveQuotientRingResult
    base_bindings::RingRoleBindings
    ideal::EffectiveIdeal
    quotient_bindings::RingRoleBindings
    equivalence_classes::Vector{EquivalenceClass}
    canonical_projection::Function      # a ∈ R -> class_index ∈ R/I
    report::RingPropertyReport
end

"""
    construct_quotient_ring_bindings(b::RingRoleBindings, I::EffectiveIdeal;
        name=nothing, budget=200_000) -> EffectiveQuotientRingResult

Construct the genuine finite quotient ring `R/I` using the ideal congruence
`a ~ b ⟺ a - b ∈ I`, verify representative independence of `+`, `*`, `-` across all
coset members, and analyze `R/I` with Phase 3A `inspect_ring_properties`.
"""
function construct_quotient_ring_bindings(
        b::RingRoleBindings,
        I::EffectiveIdeal;
        name::Union{Nothing, String} = nothing,
        budget::Int = 200_000)::EffectiveQuotientRingResult
    I.bindings.fingerprint == b.fingerprint ||
        throw(ArgumentError("Ideal '$(I.name)' is not bound to ring '$(b.ring_name)'"))
    iev = verify_effective_ideal(b, I.elements; name=I.name, budget=budget)
    iev.status == :VERIFIED ||
        throw(ArgumentError("Cannot form quotient ring: '$(I.name)' is not a valid ideal: $(iev.explanation)"))

    elems = b.carrier.elements
    n = length(elems)
    qname = name === nothing ? "$(b.ring_name)/$(I.name)" : name

    # Partition R into cosets a + I (a ~ b iff a - b ∈ I)
    classes = EquivalenceClass[]
    assigned = falses(n)
    for i in 1:n
        assigned[i] && continue
        cidx = length(classes) + 1
        members = Any[elems[i]]
        assigned[i] = true
        for j in (i+1):n
            if !assigned[j] && _r_in_list(b, _r_sub(b, elems[i], elems[j]), I.elements) == :MEMBER
                push!(members, elems[j])
                assigned[j] = true
            end
        end
        push!(classes, EquivalenceClass(elems[i], members, cidx))
    end

    n_cls = length(classes)
    function _coset_of(a)::Int
        for c in classes
            if _r_in_list(b, _r_sub(b, a, c.representative), I.elements) == :MEMBER
                return c.class_index
            end
        end
        throw(ErrorException("Element $(repr(a)) did not match any coset of $(qname)"))
    end

    add_tbl = Matrix{Int}(undef, n_cls, n_cls)
    mul_tbl = Matrix{Int}(undef, n_cls, n_cls)
    neg_tbl = Vector{Int}(undef, n_cls)
    for ci in 1:n_cls
        r1 = classes[ci].representative
        neg_val = _coset_of(_r_neg(b, r1))
        neg_tbl[ci] = neg_val
        for m1 in classes[ci].members
            _coset_of(_r_neg(b, m1)) == neg_val || throw(ErrorException("Negation not well-defined on $(qname)"))
        end
        for cj in 1:n_cls
            r2 = classes[cj].representative
            av = _coset_of(_r_add(b, r1, r2))
            mv = _coset_of(_r_mul(b, r1, r2))
            add_tbl[ci, cj] = av
            mul_tbl[ci, cj] = mv
            for m1 in classes[ci].members, m2 in classes[cj].members
                (_coset_of(_r_add(b, m1, m2)) == av && _coset_of(_r_mul(b, m1, m2)) == mv) ||
                    throw(ErrorException("Ring operations not well-defined on $(qname)"))
            end
        end
    end

    zero_cls = _coset_of(b.zero_val)
    one_cls  = b.has_one ? _coset_of(b.one_val) : nothing
    qfp = hash((:QuotientRing, b.fingerprint, I.fingerprint, qname))
    t_q = TheorySnapshot(SemanticSetCore())
    t_q, Q_car = algebraic_carrier(t_q, "qring.$(qfp).S", qname)
    t_q, Q_add = binary_operation(t_q, Q_car, "qring.$(qfp).add", "+")
    t_q, Q_mul = binary_operation(t_q, Q_car, "qring.$(qfp).mul", "*")
    t_q, Q_neg = unary_operation(t_q, Q_car, Q_car, "qring.$(qfp).neg", "-")

    ec_q = finite_carrier_representation(t_q, Q_car, collect(1:n_cls);
        eq_decider=(x, y) -> x == y ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t_q, Q_add, [ec_q, ec_q], ec_q, (x, y) -> add_tbl[x, y])
    eff_mul = freeze_operation_callback(t_q, Q_mul, [ec_q, ec_q], ec_q, (x, y) -> mul_tbl[x, y])
    eff_neg = freeze_operation_callback(t_q, Q_neg, [ec_q], ec_q, x -> neg_tbl[x])
    qb = ring_role_bindings(ec_q, eff_add, eff_mul, zero_cls;
        neg_op=eff_neg, one_val=one_cls, has_one=b.has_one, ring_name=qname)
    rep = inspect_ring_properties(qb; budget=budget)
    return EffectiveQuotientRingResult(b, I, qb, classes, _coset_of, rep)
end

"""
    EffectiveResidueField

The residue field `κ(M) = R/M` constructed genuinely as a quotient ring of `R` by a
verified maximal ideal `M`, certified as a field via `inspect_ring_properties`, and
bridged to `VerifiedFiniteFieldDomain` for GEN4C exact linear solving.
"""
struct EffectiveResidueField
    base_bindings::RingRoleBindings
    maximal_ideal::EffectiveIdeal
    maximal_evidence::MaximalIdealEvidence
    quotient::EffectiveQuotientRingResult
    coefficient_domain::VerifiedFiniteFieldDomain
    name::String
end

"""
    construct_residue_field(b::RingRoleBindings, M::EffectiveIdeal;
        name=nothing, budget=200_000) -> EffectiveResidueField

Construct `κ(M) = R/M`:
1. Verifies `M` is a maximal ideal (with constructive inverse witnesses).
2. Builds the genuine quotient ring `R/M` and inspects its ring-theoretic properties.
3. Verifies `R/M` is a field (`is_field.status == :VERIFIED`).
4. Bridges `R/M` to `VerifiedFiniteFieldDomain` (reusing Phase 3A).
"""
function construct_residue_field(
        b::RingRoleBindings,
        M::EffectiveIdeal;
        name::Union{Nothing, String} = nothing,
        budget::Int = 200_000)::EffectiveResidueField
    mev = check_maximal_ideal(b, M; budget=budget)
    mev.status == :VERIFIED ||
        throw(ArgumentError("Cannot construct residue field κ($(M.name)): $(mev.explanation)"))
    qres = construct_quotient_ring_bindings(b, M; name=name, budget=budget)
    qres.report.is_field.status == :VERIFIED ||
        throw(ErrorException("Quotient ring $(qres.quotient_bindings.ring_name) failed field verification: $(qres.report.is_field.explanation)"))
    dom = effective_coefficient_domain(qres.report)
    kname = name === nothing ? "κ($(M.name))=$(qres.quotient_bindings.ring_name)" : name
    return EffectiveResidueField(b, M, mev, qres, dom, kname)
end

# ---------------------------------------------------------------------------
# Bridge from LocalizedRing & EffectiveResidueField to Phase 3A / GEN4C Solver
# ---------------------------------------------------------------------------

"""
    inspect_localization_properties(L::LocalizedRing; budget=200_000) -> RingPropertyReport

Run Phase 3A `inspect_ring_properties` on the quotient `RingRoleBindings` of a finite `LocalizedRing`.
"""
function inspect_localization_properties(L::LocalizedRing; budget::Int = 200_000)::RingPropertyReport
    L.is_finite_quotient && L.quotient_bindings !== nothing ||
        throw(ArgumentError("inspect_localization_properties requires a finite quotient localization; '$(L.name)' is not finite"))
    return inspect_ring_properties(L.quotient_bindings; budget=budget)
end

function effective_coefficient_domain(L::LocalizedRing; budget::Int = 200_000)::VerifiedFiniteFieldDomain
    rep = inspect_localization_properties(L; budget=budget)
    return effective_coefficient_domain(rep)
end

effective_coefficient_domain(K::EffectiveResidueField)::VerifiedFiniteFieldDomain = K.coefficient_domain

"""
    solve_linear_system_over_ring(L::LocalizedRing, A::AbstractMatrix, b_vec::AbstractVector;
        unknowns=nothing, max_steps=200_000)

Solve `A * x = b_vec` over a localized ring `L = S⁻¹R` by inspecting `L` for genuine
field status and reusing Phase 3A `VerifiedFiniteFieldDomain` + GEN4C `solve_exact_linear_system`.
- Entries of `A` and `b_vec` may be `LocalizedElement`s of `L`, raw class indices, or integers.
- If `L` is NOT a verified field (e.g., unit-group localization of ℤ/12ℤ, zero ring, or
  non-finite localization), returns `status = :UNSUPPORTED` without running Gauss-Jordan!
"""
function solve_linear_system_over_ring(
        L::LocalizedRing,
        A::AbstractMatrix,
        b_vec::AbstractVector;
        unknowns::Union{Nothing, Vector{ScalarUnknown}} = nothing,
        max_steps::Int = 200_000)
    if !L.is_finite_quotient || L.quotient_bindings === nothing
        return (status = :UNSUPPORTED, domain = nothing, solve_result = nothing,
                reason = "Localization '$(L.name)' is not a finite quotient field; field Gauss-Jordan does not apply.")
    end
    rep = inspect_ring_properties(L.quotient_bindings; budget=max_steps)
    if rep.is_field.status != :VERIFIED
        return (status = :UNSUPPORTED, domain = nothing, solve_result = nothing,
                reason = "Localization '$(L.name)' is NOT a field (is_field=$(rep.is_field.status): $(rep.is_field.explanation)); refusing field Gauss-Jordan.")
    end
    m, n = size(A)
    A_cls = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        v = A[i, j]
        if v isa LocalizedElement
            v.loc.fingerprint == L.fingerprint || throw(ArgumentError("Matrix entry belongs to wrong localization"))
            A_cls[i, j] = v.class_index
        else
            A_cls[i, j] = v
        end
    end
    b_cls = Vector{Any}(undef, length(b_vec))
    for i in eachindex(b_vec)
        v = b_vec[i]
        if v isa LocalizedElement
            v.loc.fingerprint == L.fingerprint || throw(ArgumentError("RHS entry belongs to wrong localization"))
            b_cls[i] = v.class_index
        else
            b_cls[i] = v
        end
    end
    return solve_linear_system_over_ring(rep, A_cls, b_cls; unknowns=unknowns, max_steps=max_steps)
end

"""
    solve_linear_system_over_ring(K::EffectiveResidueField, A::AbstractMatrix, b_vec::AbstractVector;
        unknowns=nothing, max_steps=200_000)

Solve `A * x = b_vec` over a residue field `κ(M) = R/M` using Phase 3A + GEN4C.
"""
function solve_linear_system_over_ring(
        K::EffectiveResidueField,
        A::AbstractMatrix,
        b_vec::AbstractVector;
        unknowns::Union{Nothing, Vector{ScalarUnknown}} = nothing,
        max_steps::Int = 200_000)
    return solve_linear_system_over_ring(K.quotient.report, A, b_vec; unknowns=unknowns, max_steps=max_steps)
end

"""
    solve_linear_system_over_ring(L::ZLocalizedAtElement, A::AbstractMatrix, b_vec::AbstractVector; kwargs...)

`ℤ[1/p]` is NOT a field (e.g., primes `q ∤ p` are non-invertible); returns `:UNSUPPORTED`.
"""
function solve_linear_system_over_ring(
        L::ZLocalizedAtElement,
        A::AbstractMatrix,
        b_vec::AbstractVector;
        kwargs...)
    return (status = :UNSUPPORTED, domain = nothing, solve_result = nothing,
            reason = "$(L.name) is not a field (primes coprime to $(L.generator) are not invertible); field Gauss-Jordan does not apply.")
end

# ---------------------------------------------------------------------------
# Ideal Extension S⁻¹I, Ideal Contraction ι⁻¹(J), & Finite Prime Correspondence
# ---------------------------------------------------------------------------

"""
    extend_ideal(L::LocalizedRing, I::EffectiveIdeal; budget=200_000) -> EffectiveIdeal

Compute the extended ideal `S⁻¹I = ⟨ι(I)⟩` in a finite localization `L = S⁻¹R`,
explicitly generating the ideal in `L.quotient_bindings` from `{ι(a) : a ∈ I}`
(never confusing the raw image `ι(I)` with the generated ideal `S⁻¹I`!).
"""
function extend_ideal(L::LocalizedRing, I::EffectiveIdeal; budget::Int = 200_000)::EffectiveIdeal
    L.is_finite_quotient && L.quotient_bindings !== nothing ||
        throw(ArgumentError("extend_ideal requires a finite quotient localization"))
    I.bindings.fingerprint == L.base_bindings.fingerprint ||
        throw(ArgumentError("Ideal '$(I.name)' is not bound to base ring of '$(L.name)'"))
    img_gens = Any[canonical_map(L, a).class_index for a in I.elements]
    return construct_effective_ideal(L.quotient_bindings, img_gens;
        name="S⁻¹$(I.name)", budget=budget)
end

"""
    contract_ideal(L::LocalizedRing, J::EffectiveIdeal; budget=200_000) -> EffectiveIdeal

Compute the contracted ideal `ι⁻¹(J) = {a ∈ R : ι(a) ∈ J}` in `R = L.base_bindings`
and verify that it is an ideal of `R`.
"""
function contract_ideal(L::LocalizedRing, J::EffectiveIdeal; budget::Int = 200_000)::EffectiveIdeal
    L.is_finite_quotient && L.quotient_bindings !== nothing ||
        throw(ArgumentError("contract_ideal requires a finite quotient localization"))
    J.bindings.fingerprint == L.quotient_bindings.fingerprint ||
        throw(ArgumentError("Ideal '$(J.name)' is not bound to localization '$(L.name)'"))
    R = L.base_bindings
    pre = Any[a for a in R.carrier.elements if is_in_ideal(J, canonical_map(L, a).class_index) == :MEMBER]
    ev = verify_effective_ideal(R, pre; name="ι⁻¹($(J.name))", budget=budget)
    ev.status == :VERIFIED ||
        throw(ErrorException("Contracted preimage failed ideal verification: $(ev.explanation)"))
    is_prop = (_r_in_list(R, R.one_val, pre) == :NOT_MEMBER)
    fp = hash((:EffectiveIdeal, R.fingerprint, length(pre), "ι⁻¹($(J.name))"))
    return EffectiveIdeal(R, pre, copy(pre), true, is_prop, "ι⁻¹($(J.name))", fp)
end

"""
    verify_prime_ideal_correspondence(L::LocalizedRing; budget=200_000)

Finite computation experiment verifying the bijection between:
- prime ideals `P` of `R` disjoint from `S` (`P ∩ S = ∅`)
- prime ideals `Q` of `S⁻¹R`
via `P ↦ S⁻¹P` and `Q ↦ ι⁻¹(Q)`, checking that `ι⁻¹(S⁻¹P) = P` and `S⁻¹(ι⁻¹(Q)) = Q`.
"""
function verify_prime_ideal_correspondence(L::LocalizedRing; budget::Int = 200_000)
    L.is_finite_quotient && L.quotient_bindings !== nothing ||
        throw(ArgumentError("verify_prime_ideal_correspondence requires a finite quotient localization"))
    R = L.base_bindings
    S = L.mset
    ideals_R = enumerate_finite_ideals(R; budget=budget)
    ideals_L = enumerate_finite_ideals(L.quotient_bindings; budget=budget)

    disjoint_primes_R = [P for P in ideals_R if
        check_prime_ideal(R, P; budget=budget).status == :VERIFIED &&
        all(s -> is_in_ideal(P, s) == :NOT_MEMBER, S.elements)]
    primes_L = [Q for Q in ideals_L if
        check_prime_ideal(L.quotient_bindings, Q; budget=budget).status == :VERIFIED]

    same_set(b, xs, ys) = length(xs) == length(ys) && all(x -> _r_in_list(b, x, ys) == :MEMBER, xs)

    fwd_ok = true
    for P in disjoint_primes_R
        extP = extend_ideal(L, P; budget=budget)
        if check_prime_ideal(L.quotient_bindings, extP; budget=budget).status != :VERIFIED
            fwd_ok = false; break
        end
        backP = contract_ideal(L, extP; budget=budget)
        if !same_set(R, P.elements, backP.elements)
            fwd_ok = false; break
        end
    end

    bwd_ok = true
    for Q in primes_L
        conQ = contract_ideal(L, Q; budget=budget)
        if check_prime_ideal(R, conQ; budget=budget).status != :VERIFIED ||
           any(s -> is_in_ideal(conQ, s) == :MEMBER, S.elements)
            bwd_ok = false; break
        end
        backQ = extend_ideal(L, conQ; budget=budget)
        if !same_set(L.quotient_bindings, Q.elements, backQ.elements)
            bwd_ok = false; break
        end
    end

    bijection_ok = fwd_ok && bwd_ok && (length(disjoint_primes_R) == length(primes_L))
    return (
        status = bijection_ok ? :VERIFIED : :REFUTED,
        disjoint_primes_in_R = disjoint_primes_R,
        primes_in_localization = primes_L,
        forward_roundtrip_verified = fwd_ok,
        backward_roundtrip_verified = bwd_ok,
    )
end
