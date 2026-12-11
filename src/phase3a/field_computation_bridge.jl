# Algebra Phase 3A — Bridge from Verified Finite Fields to GEN4B CoefficientDomain
# & GEN4C Exact Linear Solving (`solve_exact_linear_system`).
#
# Mathematical boundary:
# - `VerifiedFiniteFieldDomain` can ONLY be constructed from a `RingPropertyReport`
#   whose `is_field.status == :VERIFIED`.
# - Non-fields (such as ℤ/4ℤ, ℤ/6ℤ, M₂(𝔽₂), 𝔽₂×𝔽₂) are strictly rejected and
#   never passed to Gauss-Jordan elimination.

"""
    VerifiedFiniteFieldDomain <: CoefficientDomain

A `CoefficientDomain` backed by an arbitrary verified finite field `RingPropertyReport`
(with `report.is_field.status == :VERIFIED`), enabling GEN4C exact linear solving
over any user-defined or quotient-constructed finite field.
"""
struct VerifiedFiniteFieldDomain <: CoefficientDomain
    report::RingPropertyReport
    bindings::RingRoleBindings
    inv_table::Vector{Tuple{Any, Any}}   # (elem, inv_elem) pairs
    characteristic::BigInt
    name::String

    function VerifiedFiniteFieldDomain(report::RingPropertyReport; name::Union{Nothing, String}=nothing)
        report.is_field.status == :VERIFIED ||
            throw(ArgumentError("Cannot construct VerifiedFiniteFieldDomain: ring '$(report.bindings.ring_name)' is not a verified field (status=$(report.is_field.status): $(report.is_field.explanation))"))
        b = report.bindings
        ug = report.unit_group
        ug !== nothing && ug.status == :VERIFIED ||
            throw(ArgumentError("VerifiedFiniteFieldDomain requires a verified unit group"))
        inv_tbl = Tuple{Any, Any}[(ug.elements[i], ug.inverses[i]) for i in eachindex(ug.elements)]
        # Compute characteristic: smallest positive k with k·1 = 0
        acc = b.one_val
        ch = BigInt(1)
        max_ch = length(b.carrier.elements) + 1
        while _r_eq(b, acc, b.zero_val) != :EQUAL && ch <= max_ch
            acc = _r_add(b, acc, b.one_val)
            ch += 1
        end
        dname = name === nothing ? "VerifiedField($(b.ring_name))" : name
        return new(report, b, inv_tbl, ch, dname)
    end
end

Base.:(==)(a::VerifiedFiniteFieldDomain, b::VerifiedFiniteFieldDomain) =
    a.bindings.fingerprint == b.bindings.fingerprint
Base.hash(a::VerifiedFiniteFieldDomain, h::UInt) =
    hash((:VerifiedFiniteFieldDomain, a.bindings.fingerprint), h)

coeff_type(::VerifiedFiniteFieldDomain) = Any
coeff_characteristic(d::VerifiedFiniteFieldDomain) = d.characteristic
coeff_is_field(::VerifiedFiniteFieldDomain) = true
coeff_domain_name(d::VerifiedFiniteFieldDomain) = d.name

coeff_zero(d::VerifiedFiniteFieldDomain) = d.bindings.zero_val
coeff_one(d::VerifiedFiniteFieldDomain) = d.bindings.one_val

function coeff_from_int(d::VerifiedFiniteFieldDomain, n::Integer)
    b = d.bindings
    k = mod(BigInt(n), d.characteristic)
    acc = b.zero_val
    for _ in 1:Int(k)
        acc = _r_add(b, acc, b.one_val)
    end
    return acc
end

function coeff_coerce(d::VerifiedFiniteFieldDomain, c)
    if d.bindings.carrier.is_valid_element(c)
        return c
    elseif c isa Integer
        return coeff_from_int(d, c)
    else
        throw(ArgumentError("Cannot coerce $(repr(c)) into $(d.name)"))
    end
end

coeff_add(d::VerifiedFiniteFieldDomain, a, b) = _r_add(d.bindings, a, b)
coeff_sub(d::VerifiedFiniteFieldDomain, a, b) = _r_sub(d.bindings, a, b)
coeff_neg(d::VerifiedFiniteFieldDomain, a) = _r_neg(d.bindings, a)
coeff_mul(d::VerifiedFiniteFieldDomain, a, b) = _r_mul(d.bindings, a, b)
coeff_iszero(d::VerifiedFiniteFieldDomain, a)::Bool = (_r_eq(d.bindings, a, d.bindings.zero_val) == :EQUAL)
coeff_isunit(d::VerifiedFiniteFieldDomain, a)::Bool = !coeff_iszero(d, a)

function coeff_inv(d::VerifiedFiniteFieldDomain, a)
    coeff_iszero(d, a) && throw(DomainError(a, "Zero is not invertible in $(d.name)"))
    for (u, uinv) in d.inv_table
        if _r_eq(d.bindings, u, a) == :EQUAL
            return uinv
        end
    end
    throw(DomainError(a, "Element $(repr(a)) has no recorded inverse in $(d.name)"))
end

coeff_format(::VerifiedFiniteFieldDomain, a) = string(a)

"""
    effective_coefficient_domain(report::RingPropertyReport; name=nothing) -> VerifiedFiniteFieldDomain

Bridge a verified finite field `RingPropertyReport` to a GEN4B `CoefficientDomain`.
Throws `ArgumentError` if `report.is_field.status != :VERIFIED`.
"""
effective_coefficient_domain(report::RingPropertyReport; name::Union{Nothing, String}=nothing) =
    VerifiedFiniteFieldDomain(report; name=name)

"""
    solve_linear_system_over_ring(report::RingPropertyReport, A::AbstractMatrix, b_vec::AbstractVector;
        unknowns=nothing, max_steps=200_000)

Solve `A * x = b_vec` over the ring in `report` using GEN4C `solve_exact_linear_system`:
- If `report.is_field.status == :VERIFIED`: constructs `VerifiedFiniteFieldDomain` and
  runs exact Gauss-Jordan elimination with checkable `EliminationTrace`.
- If `report.is_field.status != :VERIFIED`: refuses Gauss-Jordan elimination and returns
  `status = :UNSUPPORTED` with an explicit explanation (never silently divides in a non-field!).
"""
function solve_linear_system_over_ring(
        report::RingPropertyReport,
        A::AbstractMatrix,
        b_vec::AbstractVector;
        unknowns::Union{Nothing, Vector{ScalarUnknown}} = nothing,
        max_steps::Int = 200_000)
    if report.is_field.status != :VERIFIED
        return (status = :UNSUPPORTED,
                domain = nothing,
                solve_result = nothing,
                reason = "Gauss-Jordan elimination requires a verified field; '$(report.bindings.ring_name)' has is_field=$(report.is_field.status) ($(report.is_field.explanation)).")
    end
    dom = effective_coefficient_domain(report)
    m, n = size(A)
    unks = unknowns === nothing ? [scalar_unknown("x$(j)", dom) for j in 1:n] : unknowns
    A_mat = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        A_mat[i, j] = coeff_coerce(dom, A[i, j])
    end
    b_v = Any[coeff_coerce(dom, b_vec[i]) for i in 1:m]
    sys = ExactLinearSystem{VerifiedFiniteFieldDomain, Any}(dom, A_mat, b_v, unks, ScalarConstraint[], Dict{Symbol, Any}(:source => "phase3a_verified_field_bridge"))
    res = solve_exact_linear_system(sys; max_steps=max_steps, completeness_scope="exact finite field $(dom.name)")
    return (status = res.status, domain = dom, solve_result = res, reason = res.reason)
end
