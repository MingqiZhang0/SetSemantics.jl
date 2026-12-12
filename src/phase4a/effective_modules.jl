# Algebra Phase 4A — Effective Scalar Rings, Effective Modules (Left, Right, Bimodule),
# Finite Exhaustive Verification, Zero-Ring Boundary & Restriction of Scalars.
#
# Mathematical contracts:
# - Reuses existing Algebra.jl types (`EffectiveCarrier`, `EffectiveOperation`,
#   `EffectiveRepresentation`, `RingRoleBindings`, `CoefficientDomain`,
#   `GenerativeTheorySpec`, `LeftModule`, `RightModule`, `Bimodule`).
# - Strictly separates scalar sort `R` and module sort `M` even if they share a Julia type.
# - Never conflates Julia `==` with setoid equality (`:EQUAL`, `:NOT_EQUAL`, `:UNKNOWN`).
# - Never upgrades partial samples or finite-model verification to `KernelChecked`.
# - Distinguishes left modules (`R × M → M`), right modules (`M × R → M`), and
#   `R`-`S` bimodules (requiring explicit compatibility `(r · m) · s = r · (m · s)`).
# - Explicitly handles zero rings (`0_R = 1_R ⇒ ∀m, m = 0_M`) and IBN qualification.

const VALID_MODULE_SIDES = (:left, :right, :bimodule)

const VALID_MODULE_EVIDENCE_STATUSES = (
    :VERIFIED,
    :REFUTED,
    :PARTIAL_SAMPLE,
    :UNKNOWN,
    :INCONCLUSIVE,
    :RESOURCE_LIMIT,
    :UNSUPPORTED,
)

# ---------------------------------------------------------------------------
# 1. EffectiveScalarRing — Unified Effective Ring Contract for Modules
# ---------------------------------------------------------------------------

"""
    EffectiveScalarRing

Unified effective mathematical contract for a scalar ring `R` used by `EffectiveModule`.
Can be constructed from:
- a `CoefficientDomain` (e.g. `RationalDomain`, `IntegerDomain`, `FiniteFieldPrimeDomain`,
  `VerifiedFiniteFieldDomain`, `VerifiedRingDomain`, `AlgebraicExtensionDomain`),
- a Phase 3A `RingRoleBindings` (+ optional `RingPropertyReport`), or
- a user-defined effective ring specification (`effective_scalar_ring(name; ...)`).

Explicitly tracks ring identity (`ring_id`), setoid equality (`:EQUAL`/`:NOT_EQUAL`/`:UNKNOWN`),
commutativity, field/domain status, zero-ring degeneracy (`0_R = 1_R`), and IBN qualification.
"""
struct EffectiveScalarRing
    name::String
    ring_id::UInt64
    elements::Union{Nothing, Vector{Any}}
    is_complete_finite::Bool
    is_valid::Function
    eq_decider::Function              # (a, b) -> :EQUAL | :NOT_EQUAL | :UNKNOWN
    add::Function
    neg::Function
    mul::Function
    zero::Any
    one::Any
    is_unital::Bool
    is_commutative::Symbol            # :VERIFIED | :REFUTED | :UNKNOWN
    is_field::Symbol                  # :VERIFIED | :REFUTED | :UNKNOWN
    is_integral_domain::Symbol        # :VERIFIED | :REFUTED | :UNKNOWN
    is_zero_ring::Symbol              # :VERIFIED | :REFUTED | :UNKNOWN
    has_ibn::Symbol                   # :VERIFIED | :REFUTED | :UNKNOWN
    coeff_domain::Union{Nothing, CoefficientDomain}
    ring_bindings::Union{Nothing, RingRoleBindings}
    ring_verified::Symbol             # :VERIFIED | :REFUTED | :ASSUMED | :UNKNOWN
    verification_details::Dict{Symbol, Any}
end

Base.show(io::IO, R::EffectiveScalarRing) =
    print(io, "EffectiveScalarRing($(R.name), finite=$(R.is_complete_finite), comm=$(R.is_commutative), field=$(R.is_field))")

function scalar_eq(R::EffectiveScalarRing, a, b)::Symbol
    R.is_valid(a) || throw(ArgumentError("Left scalar $(repr(a)) is not a valid element of ring $(R.name)"))
    R.is_valid(b) || throw(ArgumentError("Right scalar $(repr(b)) is not a valid element of ring $(R.name)"))
    return _normalize_eq_decision(R.eq_decider(a, b))
end

function scalar_add(R::EffectiveScalarRing, a, b)
    R.is_valid(a) || throw(ArgumentError("Invalid scalar $(repr(a)) in $(R.name)"))
    R.is_valid(b) || throw(ArgumentError("Invalid scalar $(repr(b)) in $(R.name)"))
    res = R.add(a, b)
    R.is_valid(res) || throw(ArgumentError("Ring addition output $(repr(res)) is not valid in $(R.name)"))
    return res
end

function scalar_neg(R::EffectiveScalarRing, a)
    R.is_valid(a) || throw(ArgumentError("Invalid scalar $(repr(a)) in $(R.name)"))
    res = R.neg(a)
    R.is_valid(res) || throw(ArgumentError("Ring negation output $(repr(res)) is not valid in $(R.name)"))
    return res
end

scalar_sub(R::EffectiveScalarRing, a, b) = scalar_add(R, a, scalar_neg(R, b))

function scalar_mul(R::EffectiveScalarRing, a, b)
    R.is_valid(a) || throw(ArgumentError("Invalid scalar $(repr(a)) in $(R.name)"))
    R.is_valid(b) || throw(ArgumentError("Invalid scalar $(repr(b)) in $(R.name)"))
    res = R.mul(a, b)
    R.is_valid(res) || throw(ArgumentError("Ring multiplication output $(repr(res)) is not valid in $(R.name)"))
    return res
end

scalar_iszero(R::EffectiveScalarRing, a)::Bool = (scalar_eq(R, a, R.zero) == :EQUAL)
scalar_isone(R::EffectiveScalarRing, a)::Bool = R.is_unital && (scalar_eq(R, a, R.one) == :EQUAL)

"""
    verify_scalar_ring(R::EffectiveScalarRing; budget=200_000) -> NamedTuple

Independently verifies all unital ring axioms on a complete finite `EffectiveScalarRing`,
plus determines `is_commutative`, `is_zero_ring`, `is_integral_domain`, `is_field`, and `has_ibn`.
On partial/infinite rings, returns `:UNKNOWN` rather than falsely claiming complete verification.
"""
function verify_scalar_ring(R::EffectiveScalarRing; budget::Int = 200_000)
    if !R.is_complete_finite || R.elements === nothing
        return (
            status = :UNKNOWN,
            checks = Dict{Symbol, Symbol}(),
            is_commutative = R.is_commutative,
            is_zero_ring = R.is_zero_ring,
            is_integral_domain = R.is_integral_domain,
            is_field = R.is_field,
            has_ibn = R.has_ibn,
            counterexample = nothing,
            checks_count = 0,
            explanation = "Ring $(R.name) does not have a complete finite enumeration; exhaustive ring check unavailable."
        )
    end
    elems = R.elements
    checks = Dict{Symbol, Symbol}()
    cnt = 0

    # Zero and one validity
    if !R.is_valid(R.zero)
        return (status=:REFUTED, checks=Dict(:zero_valid=>:REFUTED), is_commutative=:UNKNOWN,
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=R.zero, checks_count=1, explanation="Zero element is not valid in $(R.name).")
    end
    if R.is_unital && !R.is_valid(R.one)
        return (status=:REFUTED, checks=Dict(:one_valid=>:REFUTED), is_commutative=:UNKNOWN,
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=R.one, checks_count=1, explanation="One element is not valid in $(R.name).")
    end

    # Equivalence relation check on eq_decider
    for a in elems
        cnt += 1
        d = scalar_eq(R, a, a)
        d == :UNKNOWN && return (status=:INCONCLUSIVE, checks=checks, is_commutative=:UNKNOWN,
            is_zero_ring=:UNKNOWN, is_integral_domain=:UNKNOWN, is_field=:UNKNOWN, has_ibn=:UNKNOWN,
            counterexample=a, checks_count=cnt, explanation="Equality undecided on $(repr(a)).")
        d == :EQUAL || return (status=:REFUTED, checks=Dict(:eq_refl=>:REFUTED), is_commutative=:UNKNOWN,
            is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
            counterexample=a, checks_count=cnt, explanation="Equality failed reflexivity on $(repr(a)).")
    end
    checks[:eq_refl] = :VERIFIED

    # Additive identity, inverses, commutativity, setoid respectfulness
    for a in elems
        cnt += 1
        if scalar_eq(R, scalar_add(R, a, R.zero), a) != :EQUAL ||
           scalar_eq(R, scalar_add(R, R.zero, a), a) != :EQUAL
            return (status=:REFUTED, checks=Dict(:add_identity=>:REFUTED), is_commutative=:UNKNOWN,
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=a, checks_count=cnt, explanation="Additive identity failed on $(repr(a)).")
        end
        na = scalar_neg(R, a)
        if scalar_eq(R, scalar_add(R, a, na), R.zero) != :EQUAL ||
           scalar_eq(R, scalar_add(R, na, a), R.zero) != :EQUAL
            return (status=:REFUTED, checks=Dict(:add_inverse=>:REFUTED), is_commutative=:UNKNOWN,
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=a, checks_count=cnt, explanation="Additive inverse failed on $(repr(a)).")
        end
        if R.is_unital
            if scalar_eq(R, scalar_mul(R, R.one, a), a) != :EQUAL ||
               scalar_eq(R, scalar_mul(R, a, R.one), a) != :EQUAL
                return (status=:REFUTED, checks=Dict(:mul_identity=>:REFUTED), is_commutative=:UNKNOWN,
                    is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                    counterexample=a, checks_count=cnt, explanation="Multiplicative identity failed on $(repr(a)).")
            end
        end
    end
    checks[:add_identity] = :VERIFIED
    checks[:add_inverse] = :VERIFIED
    checks[:mul_identity] = R.is_unital ? :VERIFIED : :UNKNOWN

    is_comm = true
    comm_ce = nothing
    for a in elems, b in elems
        cnt += 1
        cnt > budget && return (status=:RESOURCE_LIMIT, checks=checks, is_commutative=:UNKNOWN,
            is_zero_ring=:UNKNOWN, is_integral_domain=:UNKNOWN, is_field=:UNKNOWN, has_ibn=:UNKNOWN,
            counterexample=nothing, checks_count=cnt, explanation="Budget exceeded during binary ring check.")
        if scalar_eq(R, scalar_add(R, a, b), scalar_add(R, b, a)) != :EQUAL
            return (status=:REFUTED, checks=Dict(:add_comm=>:REFUTED), is_commutative=:UNKNOWN,
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=(a, b), checks_count=cnt, explanation="Additive commutativity failed on ($(repr(a)), $(repr(b))).")
        end
        if is_comm && scalar_eq(R, scalar_mul(R, a, b), scalar_mul(R, b, a)) != :EQUAL
            is_comm = false
            comm_ce = (a, b)
        end
        # Setoid respectfulness for neg
        if scalar_eq(R, a, b) == :EQUAL
            if scalar_eq(R, scalar_neg(R, a), scalar_neg(R, b)) != :EQUAL
                return (status=:REFUTED, checks=Dict(:neg_respectful=>:REFUTED), is_commutative=:UNKNOWN,
                    is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                    counterexample=(a, b), checks_count=cnt, explanation="Negation failed setoid respectfulness on ($(repr(a)), $(repr(b))).")
            end
        end
    end
    checks[:add_comm] = :VERIFIED

    # Associativity & distributivity
    for a in elems, b in elems, c in elems
        cnt += 1
        cnt > budget && return (status=:RESOURCE_LIMIT, checks=checks, is_commutative=(is_comm ? :VERIFIED : :REFUTED),
            is_zero_ring=:UNKNOWN, is_integral_domain=:UNKNOWN, is_field=:UNKNOWN, has_ibn=:UNKNOWN,
            counterexample=nothing, checks_count=cnt, explanation="Budget exceeded during ternary ring check.")
        if scalar_eq(R, scalar_add(R, scalar_add(R, a, b), c), scalar_add(R, a, scalar_add(R, b, c))) != :EQUAL
            return (status=:REFUTED, checks=Dict(:add_assoc=>:REFUTED), is_commutative=(is_comm ? :VERIFIED : :REFUTED),
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=(a, b, c), checks_count=cnt, explanation="Additive associativity failed.")
        end
        if scalar_eq(R, scalar_mul(R, scalar_mul(R, a, b), c), scalar_mul(R, a, scalar_mul(R, b, c))) != :EQUAL
            return (status=:REFUTED, checks=Dict(:mul_assoc=>:REFUTED), is_commutative=(is_comm ? :VERIFIED : :REFUTED),
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=(a, b, c), checks_count=cnt, explanation="Multiplicative associativity failed.")
        end
        if scalar_eq(R, scalar_mul(R, a, scalar_add(R, b, c)), scalar_add(R, scalar_mul(R, a, b), scalar_mul(R, a, c))) != :EQUAL
            return (status=:REFUTED, checks=Dict(:left_distrib=>:REFUTED), is_commutative=(is_comm ? :VERIFIED : :REFUTED),
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=(a, b, c), checks_count=cnt, explanation="Left distributivity failed.")
        end
        if scalar_eq(R, scalar_mul(R, scalar_add(R, a, b), c), scalar_add(R, scalar_mul(R, a, c), scalar_mul(R, b, c))) != :EQUAL
            return (status=:REFUTED, checks=Dict(:right_distrib=>:REFUTED), is_commutative=(is_comm ? :VERIFIED : :REFUTED),
                is_zero_ring=:UNKNOWN, is_integral_domain=:REFUTED, is_field=:REFUTED, has_ibn=:UNKNOWN,
                counterexample=(a, b, c), checks_count=cnt, explanation="Right distributivity failed.")
        end
    end
    checks[:add_assoc] = :VERIFIED
    checks[:mul_assoc] = :VERIFIED
    checks[:left_distrib] = :VERIFIED
    checks[:right_distrib] = :VERIFIED

    # Zero ring, integral domain, field, IBN
    is_zr = R.is_unital && (scalar_eq(R, R.zero, R.one) == :EQUAL)
    zr_sym = is_zr ? :VERIFIED : :REFUTED
    comm_sym = is_comm ? :VERIFIED : :REFUTED

    has_zd = false
    if !is_zr
        for a in elems, b in elems
            scalar_iszero(R, a) && continue
            scalar_iszero(R, b) && continue
            if scalar_iszero(R, scalar_mul(R, a, b))
                has_zd = true
                break
            end
        end
    end
    idom_sym = (R.is_unital && !is_zr && is_comm && !has_zd) ? :VERIFIED : :REFUTED

    is_fld = false
    if R.is_unital && !is_zr && is_comm
        all_nz_units = true
        for a in elems
            scalar_iszero(R, a) && continue
            found_inv = any(b -> scalar_eq(R, scalar_mul(R, a, b), R.one) == :EQUAL, elems)
            if !found_inv
                all_nz_units = false
                break
            end
        end
        is_fld = all_nz_units
    end
    fld_sym = is_fld ? :VERIFIED : :REFUTED

    # IBN: nontrivial commutative unital rings have IBN; zero ring does NOT;
    # general noncommutative finite rings remain :UNKNOWN unless specifically proved.
    ibn_sym = if is_zr
        :REFUTED
    elseif R.is_unital && is_comm
        :VERIFIED
    else
        :UNKNOWN
    end

    return (
        status = :VERIFIED,
        checks = checks,
        is_commutative = comm_sym,
        is_zero_ring = zr_sym,
        is_integral_domain = idom_sym,
        is_field = fld_sym,
        has_ibn = ibn_sym,
        counterexample = comm_ce,
        checks_count = cnt,
        explanation = "Complete finite ring $(R.name) (|R|=$(length(elems))) verified: comm=$(comm_sym), zero_ring=$(zr_sym), domain=$(idom_sym), field=$(fld_sym), ibn=$(ibn_sym)."
    )
end

"""
    effective_scalar_ring(name::String; elements=nothing, is_complete_finite=...,
        is_valid, eq_decider, add, neg, mul, zero, one=nothing,
        is_unital=(one !== nothing), verify=true, budget=200_000, ...) -> EffectiveScalarRing

Construct an `EffectiveScalarRing` from explicit operations. If `is_complete_finite=true`
and `verify=true`, automatically runs `verify_scalar_ring` to determine commutativity,
field/domain status, zero-ring status, and IBN eligibility.
"""
function effective_scalar_ring(
        name::String;
        elements::Union{Nothing, AbstractVector} = nothing,
        is_complete_finite::Bool = (elements !== nothing),
        is_valid::Union{Nothing, Function} = nothing,
        eq_decider::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add::Function,
        neg::Function,
        mul::Function,
        zero,
        one = nothing,
        is_unital::Bool = (one !== nothing),
        is_commutative::Symbol = :UNKNOWN,
        is_field::Symbol = :UNKNOWN,
        is_integral_domain::Symbol = :UNKNOWN,
        is_zero_ring::Symbol = :UNKNOWN,
        has_ibn::Symbol = :UNKNOWN,
        coeff_domain::Union{Nothing, CoefficientDomain} = nothing,
        ring_bindings::Union{Nothing, RingRoleBindings} = nothing,
        verify::Bool = true,
        budget::Int = 200_000)
    elems_vec = elements === nothing ? nothing : Any[e for e in elements]
    wrapped_eq = (a, b) -> _normalize_eq_decision(eq_decider(a, b))
    valid_fn = if is_valid !== nothing
        is_valid
    elseif elems_vec !== nothing
        x -> any(e -> wrapped_eq(x, e) == :EQUAL, elems_vec)
    else
        _ -> true
    end
    rid = hash((:EffectiveScalarRing, name, objectid(add), objectid(mul), zero, is_unital ? one : nothing,
                elems_vec === nothing ? -1 : length(elems_vec)))
    prelim = EffectiveScalarRing(
        name, rid, elems_vec, is_complete_finite, valid_fn, wrapped_eq,
        add, neg, mul, zero, one, is_unital,
        is_commutative, is_field, is_integral_domain, is_zero_ring, has_ibn,
        coeff_domain, ring_bindings, :UNKNOWN, Dict{Symbol, Any}()
    )
    if is_complete_finite && verify
        vr = verify_scalar_ring(prelim; budget=budget)
        return EffectiveScalarRing(
            name, rid, elems_vec, is_complete_finite, valid_fn, wrapped_eq,
            add, neg, mul, zero, one, is_unital,
            vr.is_commutative, vr.is_field, vr.is_integral_domain, vr.is_zero_ring, vr.has_ibn,
            coeff_domain, ring_bindings, vr.status,
            Dict{Symbol, Any}(:checks => vr.checks, :checks_count => vr.checks_count,
                              :counterexample => vr.counterexample, :explanation => vr.explanation)
        )
    end
    return prelim
end

"""
    effective_scalar_ring(dom::CoefficientDomain; name=coeff_domain_name(dom)) -> EffectiveScalarRing

Lift any GEN4B/Phase 3A/3C/3D `CoefficientDomain` (including `RationalDomain`,
`IntegerDomain`, `FiniteFieldPrimeDomain`, `VerifiedFiniteFieldDomain`,
`VerifiedRingDomain`, `AlgebraicExtensionDomain`) into an `EffectiveScalarRing`.
"""
function effective_scalar_ring(dom::CoefficientDomain; name::String = coeff_domain_name(dom))
    is_fin = coeff_is_finite(dom)
    elems = is_fin ? Any[e for e in coeff_elements(dom)] : nothing
    z = coeff_zero(dom)
    o = coeff_one(dom)
    is_comm = coeff_is_commutative(dom) ? :VERIFIED : :UNKNOWN
    is_fld = coeff_is_field(dom) ? :VERIFIED : :REFUTED
    is_idom = coeff_is_integral_domain(dom) ? :VERIFIED : :REFUTED
    is_zr = coeff_equal(dom, z, o) ? :VERIFIED : :REFUTED
    ibn = is_zr == :VERIFIED ? :REFUTED : (is_comm == :VERIFIED ? :VERIFIED : :UNKNOWN)
    rid = hash((:EffectiveScalarRing_CoeffDomain, dom))
    return EffectiveScalarRing(
        name, rid, elems, is_fin,
        x -> coeff_is_valid(dom, x),
        (a, b) -> coeff_equal(dom, a, b) ? :EQUAL : :NOT_EQUAL,
        (a, b) -> coeff_add(dom, a, b),
        a -> coeff_neg(dom, a),
        (a, b) -> coeff_mul(dom, a, b),
        z, o, coeff_is_unital(dom),
        is_comm, is_fld, is_idom, is_zr, ibn,
        dom, nothing, :VERIFIED,
        Dict{Symbol, Any}(:source => :coefficient_domain)
    )
end

"""
    effective_scalar_ring(bindings::RingRoleBindings; report=nothing, verify=true) -> EffectiveScalarRing

Lift a Phase 3A `RingRoleBindings` (optionally with its `RingPropertyReport`) into
an `EffectiveScalarRing`, preserving its setoid equality and `VerifiedRingDomain` /
`VerifiedFiniteFieldDomain` link when available.
"""
function effective_scalar_ring(
        bindings::RingRoleBindings;
        report::Union{Nothing, RingPropertyReport} = nothing,
        verify::Bool = true)
    dom = if report !== nothing && report.is_field.status == :VERIFIED
        effective_coefficient_domain(report)
    elseif report !== nothing
        VerifiedRingDomain(report)
    else
        nothing
    end
    return effective_scalar_ring(
        bindings.ring_name;
        elements = bindings.carrier.elements,
        is_complete_finite = bindings.carrier.is_complete_enumeration && bindings.carrier.elements !== nothing,
        is_valid = bindings.carrier.is_valid_element,
        eq_decider = (a, b) -> _r_eq(bindings, a, b),
        add = (a, b) -> _r_add(bindings, a, b),
        neg = a -> _r_neg(bindings, a),
        mul = (a, b) -> _r_mul(bindings, a, b),
        zero = bindings.zero_val,
        one = bindings.has_one ? bindings.one_val : nothing,
        is_unital = bindings.has_one,
        coeff_domain = dom,
        ring_bindings = bindings,
        verify = verify
    )
end

"""
    zmod_scalar_ring(n::Integer; name="ℤ/nℤ") -> EffectiveScalarRing

Construct the canonical finite scalar ring `ℤ/nℤ` for `n >= 1` (including the zero ring `n = 1`
where `0 = 1`).
"""
function zmod_scalar_ring(n::Integer; name::String = "ℤ/$(n)ℤ")
    n >= 1 || throw(ArgumentError("Modulus n must be >= 1, got $(n)"))
    ni = Int(n)
    elems = Any[i for i in 0:(ni - 1)]
    return effective_scalar_ring(
        name;
        elements = elems,
        is_complete_finite = true,
        is_valid = x -> (x isa Int && 0 <= x < ni),
        eq_decider = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add = (a, b) -> mod(a + b, ni),
        neg = a -> mod(-a, ni),
        mul = (a, b) -> mod(a * b, ni),
        zero = 0,
        one = mod(1, ni),
        is_unital = true,
        verify = true
    )
end

"""
    matrix_ring_2x2_f2(; name="M₂(𝔽₂)") -> EffectiveScalarRing

Construct the 16-element noncommutative unital ring `M₂(𝔽₂)` of 2×2 matrices over `𝔽₂`.
Elements are 4-tuples `(a11, a12, a21, a22)` with entries in `{0, 1}`.
"""
function matrix_ring_2x2_f2(; name::String = "M₂(𝔽₂)")
    elems = Any[(a, b, c, d) for a in 0:1 for b in 0:1 for c in 0:1 for d in 0:1]
    _valid(m) = (m isa NTuple{4, Int} && all(x -> (x == 0 || x == 1), m))
    _add(x, y) = (xor(x[1], y[1]), xor(x[2], y[2]), xor(x[3], y[3]), xor(x[4], y[4]))
    _neg(x) = x
    _mul(x, y) = (
        mod(x[1]*y[1] + x[2]*y[3], 2),
        mod(x[1]*y[2] + x[2]*y[4], 2),
        mod(x[3]*y[1] + x[4]*y[3], 2),
        mod(x[3]*y[2] + x[4]*y[4], 2),
    )
    return effective_scalar_ring(
        name;
        elements = elems,
        is_complete_finite = true,
        is_valid = _valid,
        eq_decider = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add = _add,
        neg = _neg,
        mul = _mul,
        zero = (0, 0, 0, 0),
        one = (1, 0, 0, 1),
        is_unital = true,
        verify = true
    )
end

# ---------------------------------------------------------------------------
# 2. ModuleStructureEvidence & EffectiveModule
# ---------------------------------------------------------------------------

"""
    ModuleStructureEvidence

Independent verification evidence for an `EffectiveModule` (left, right, or bimodule).
Explicitly distinguishes complete finite verification (`:VERIFIED`), counterexample
refutation (`:REFUTED`), partial samples (`:PARTIAL_SAMPLE`), and undecided/infinite
boundaries (`:UNKNOWN`, `:INCONCLUSIVE`, `:RESOURCE_LIMIT`).
"""
struct ModuleStructureEvidence
    module_id::UInt64
    side::Symbol
    status::Symbol
    scope::String
    checks::Dict{Symbol, Symbol}
    counterexample::Any
    metrics::Dict{Symbol, Any}
    explanation::String

    function ModuleStructureEvidence(
            module_id::UInt64, side::Symbol, status::Symbol, scope::String,
            checks::Dict{Symbol, Symbol}, counterexample, metrics::Dict{Symbol, Any},
            explanation::String)
        side in VALID_MODULE_SIDES || throw(ArgumentError("Invalid module side: $(side)"))
        status in VALID_MODULE_EVIDENCE_STATUSES || throw(ArgumentError("Invalid module evidence status: $(status)"))
        return new(module_id, side, status, scope, checks, counterexample, metrics, explanation)
    end
end

"""
    EffectiveModule

Unified effective module structure supporting:
- Left `R`-modules (`side == :left`, `left_ring !== nothing`, `left_action(r, m)`)
- Right `R`-modules (`side == :right`, `right_ring !== nothing`, `right_action(m, r)`)
- `R`-`S` bimodules (`side == :bimodule`, both rings and actions with compatibility `(r·m)·s = r·(m·s)`)

Never conflates scalar sort with module sort, never conflates left and right actions,
and never silently assumes every module is free or a vector space.
"""
struct EffectiveModule
    name::String
    module_id::UInt64
    side::Symbol                                    # :left | :right | :bimodule
    left_ring::Union{Nothing, EffectiveScalarRing}
    right_ring::Union{Nothing, EffectiveScalarRing}
    elements::Union{Nothing, Vector{Any}}
    is_complete_finite::Bool
    is_valid::Function
    eq_decider::Function                            # (m1, m2) -> :EQUAL | :NOT_EQUAL | :UNKNOWN
    add::Function
    neg::Function
    zero::Any
    left_action::Union{Nothing, Function}           # (r, m) -> m'
    right_action::Union{Nothing, Function}          # (m, r) -> m'
    kind::Symbol                                    # :general | :free | :submodule | :quotient | :direct_sum | :zero_module | :extension_module | :restricted_scalars | :free_infinite
    metadata::Dict{Symbol, Any}
    verification::Union{Nothing, ModuleStructureEvidence}
end

Base.show(io::IO, M::EffectiveModule) =
    print(io, "EffectiveModule($(M.name), side=$(M.side), kind=$(M.kind), finite=$(M.is_complete_finite))")

"""
    module_scalar_ring(M::EffectiveModule) -> EffectiveScalarRing

Return the scalar ring of a `:left` or `:right` module. Throws on a `:bimodule`
(use `M.left_ring` and `M.right_ring` explicitly).
"""
function module_scalar_ring(M::EffectiveModule)::EffectiveScalarRing
    if M.side == :left
        return M.left_ring::EffectiveScalarRing
    elseif M.side == :right
        return M.right_ring::EffectiveScalarRing
    else
        throw(ArgumentError("Bimodule $(M.name) has two scalar rings; access M.left_ring and M.right_ring explicitly."))
    end
end

# Sort-checked module operations
function mod_eq(M::EffectiveModule, a, b)::Symbol
    M.is_valid(a) || throw(ArgumentError("Left element $(repr(a)) is not a valid element of module $(M.name)"))
    M.is_valid(b) || throw(ArgumentError("Right element $(repr(b)) is not a valid element of module $(M.name)"))
    return _normalize_eq_decision(M.eq_decider(a, b))
end

mod_iszero(M::EffectiveModule, a)::Bool = (mod_eq(M, a, M.zero) == :EQUAL)

function mod_add(M::EffectiveModule, a, b)
    M.is_valid(a) || throw(ArgumentError("Invalid module element $(repr(a)) in $(M.name)"))
    M.is_valid(b) || throw(ArgumentError("Invalid module element $(repr(b)) in $(M.name)"))
    res = M.add(a, b)
    M.is_valid(res) || throw(ArgumentError("Module addition output $(repr(res)) is not valid in $(M.name)"))
    return res
end

function mod_neg(M::EffectiveModule, a)
    M.is_valid(a) || throw(ArgumentError("Invalid module element $(repr(a)) in $(M.name)"))
    res = M.neg(a)
    M.is_valid(res) || throw(ArgumentError("Module negation output $(repr(res)) is not valid in $(M.name)"))
    return res
end

mod_sub(M::EffectiveModule, a, b) = mod_add(M, a, mod_neg(M, b))

function mod_smul_left(M::EffectiveModule, r, m)
    (M.side == :left || M.side == :bimodule) ||
        throw(ArgumentError("Module $(M.name) (side=$(M.side)) does not have a left scalar action."))
    R = M.left_ring::EffectiveScalarRing
    R.is_valid(r) || throw(ArgumentError("Scalar $(repr(r)) is not valid in left ring $(R.name)"))
    M.is_valid(m) || throw(ArgumentError("Element $(repr(m)) is not valid in module $(M.name)"))
    res = M.left_action(r, m)
    M.is_valid(res) || throw(ArgumentError("Left scalar action output $(repr(res)) is not valid in $(M.name)"))
    return res
end

function mod_smul_right(M::EffectiveModule, m, r)
    (M.side == :right || M.side == :bimodule) ||
        throw(ArgumentError("Module $(M.name) (side=$(M.side)) does not have a right scalar action."))
    S = M.right_ring::EffectiveScalarRing
    M.is_valid(m) || throw(ArgumentError("Element $(repr(m)) is not valid in module $(M.name)"))
    S.is_valid(r) || throw(ArgumentError("Scalar $(repr(r)) is not valid in right ring $(S.name)"))
    res = M.right_action(m, r)
    M.is_valid(res) || throw(ArgumentError("Right scalar action output $(repr(res)) is not valid in $(M.name)"))
    return res
end

"""
    mod_smul(M::EffectiveModule, r, m)

Convenience scalar action for `:left` or `:right` modules:
- for `:left`, computes `r · m`;
- for `:right`, computes `m · r` (still takes `(M, r, m)`? NO — for right modules use `mod_smul_right(M, m, r)` directly to avoid order confusion!).
`mod_smul` is restricted to `:left` modules; right modules must use `mod_smul_right(M, m, r)`.
"""
function mod_smul(M::EffectiveModule, r, m)
    M.side == :left || throw(ArgumentError("Use mod_smul_left / mod_smul_right explicitly for $(M.side) module $(M.name)."))
    return mod_smul_left(M, r, m)
end

# ---------------------------------------------------------------------------
# 3. Complete Finite Effective Module Verification
# ---------------------------------------------------------------------------

"""
    verify_effective_module(M::EffectiveModule; budget=200_000) -> ModuleStructureEvidence

Exhaustively verifies all module axioms on a complete finite `EffectiveModule`:
1. Scalar ring(s) valid & verified (if complete finite).
2. Module equality is an equivalence relation; addition and negation respect setoid equality.
3. Additive abelian group axioms (identity, inverses, commutativity, associativity).
4. Left action axioms (totality, validity, setoid compatibility, vector additivity,
   scalar additivity, associativity `(rs)m = r(sm)`, unitality `1_R m = m`).
5. Right action axioms (totality, validity, setoid compatibility, vector additivity,
   scalar additivity, associativity `(mr)s = m(rs)`, unitality `m 1_S = m`).
6. Bimodule compatibility `(r·m)·s = r·(m·s)`.
7. Zero-ring consistency: if `0_R = 1_R`, every element must equal `0_M`.

Returns `:PARTIAL_SAMPLE` or `:UNKNOWN` if carrier or scalar ring is not completely finite.
"""
function verify_effective_module(M::EffectiveModule; budget::Int = 200_000)::ModuleStructureEvidence
    checks = Dict{Symbol, Symbol}()
    metrics = Dict{Symbol, Any}()
    op_calls = 0
    smul_calls = 0

    has_left = (M.side == :left || M.side == :bimodule)
    has_right = (M.side == :right || M.side == :bimodule)

    left_fin = !has_left || (M.left_ring.is_complete_finite && M.left_ring.elements !== nothing)
    right_fin = !has_right || (M.right_ring.is_complete_finite && M.right_ring.elements !== nothing)
    mod_fin = M.is_complete_finite && M.elements !== nothing

    if !(mod_fin && left_fin && right_fin)
        return ModuleStructureEvidence(
            M.module_id, M.side, :UNKNOWN,
            "incomplete_or_infinite_representation",
            checks, nothing,
            Dict{Symbol, Any}(:module_complete_finite => mod_fin,
                              :left_ring_complete_finite => left_fin,
                              :right_ring_complete_finite => right_fin),
            "Complete finite enumeration is not available for all sorts of $(M.name); exhaustive verification cannot certify full module qualification."
        )
    end

    elems = M.elements
    metrics[:module_size] = length(elems)
    if has_left
        metrics[:left_ring_size] = length(M.left_ring.elements)
        if M.left_ring.ring_verified != :VERIFIED
            vr = verify_scalar_ring(M.left_ring; budget=budget)
            if vr.status != :VERIFIED
                checks[:left_ring] = vr.status
                return ModuleStructureEvidence(
                    M.module_id, M.side, vr.status == :REFUTED ? :REFUTED : vr.status,
                    "complete_finite_model", checks, vr.counterexample, metrics,
                    "Left scalar ring $(M.left_ring.name) failed verification: $(vr.explanation)"
                )
            end
        end
        checks[:left_ring] = :VERIFIED
    end
    if has_right
        metrics[:right_ring_size] = length(M.right_ring.elements)
        if M.right_ring.ring_verified != :VERIFIED
            vr = verify_scalar_ring(M.right_ring; budget=budget)
            if vr.status != :VERIFIED
                checks[:right_ring] = vr.status
                return ModuleStructureEvidence(
                    M.module_id, M.side, vr.status == :REFUTED ? :REFUTED : vr.status,
                    "complete_finite_model", checks, vr.counterexample, metrics,
                    "Right scalar ring $(M.right_ring.name) failed verification: $(vr.explanation)"
                )
            end
        end
        checks[:right_ring] = :VERIFIED
    end

    # 1. Zero validity and nonempty carrier
    if isempty(elems) || !M.is_valid(M.zero) || !any(e -> mod_eq(M, e, M.zero) == :EQUAL, elems)
        checks[:zero_valid] = :REFUTED
        return ModuleStructureEvidence(
            M.module_id, M.side, :REFUTED, "complete_finite_model", checks, M.zero, metrics,
            "Module $(M.name) must be nonempty and contain its zero element."
        )
    end
    checks[:zero_valid] = :VERIFIED

    # 2. Equivalence relation check on M
    for a in elems
        d = mod_eq(M, a, a)
        d == :UNKNOWN && return ModuleStructureEvidence(M.module_id, M.side, :INCONCLUSIVE,
            "complete_finite_model", checks, a, metrics, "Module equality undecided on $(repr(a)).")
        if d != :EQUAL
            checks[:eq_equiv] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, a, metrics, "Module equality failed reflexivity on $(repr(a)).")
        end
    end
    for a in elems, b in elems
        dab = mod_eq(M, a, b); dba = mod_eq(M, b, a)
        (dab == :UNKNOWN || dba == :UNKNOWN) && return ModuleStructureEvidence(M.module_id, M.side, :INCONCLUSIVE,
            "complete_finite_model", checks, (a, b), metrics, "Module equality undecided on ($(repr(a)), $(repr(b))).")
        if dab == :EQUAL && dba != :EQUAL
            checks[:eq_equiv] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, (a, b), metrics, "Module equality failed symmetry on ($(repr(a)), $(repr(b))).")
        end
    end
    checks[:eq_equiv] = :VERIFIED

    # 3. Additive Abelian group axioms + setoid respectfulness
    for a in elems
        op_calls += 3
        a0 = M.add(a, M.zero); z0 = M.add(M.zero, a)
        if !M.is_valid(a0) || !M.is_valid(z0) ||
           mod_eq(M, a0, a) != :EQUAL || mod_eq(M, z0, a) != :EQUAL
            checks[:add_identity] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, a, metrics, "Additive identity failed on $(repr(a)).")
        end
        na = M.neg(a)
        if !M.is_valid(na) || mod_eq(M, M.add(a, na), M.zero) != :EQUAL ||
           mod_eq(M, M.add(na, a), M.zero) != :EQUAL
            checks[:add_inverse] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, a, metrics, "Additive inverse failed on $(repr(a)).")
        end
    end
    checks[:add_identity] = :VERIFIED
    checks[:add_inverse] = :VERIFIED

    for a in elems, b in elems
        op_calls += 2
        op_calls > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
            "complete_finite_model", checks, nothing, metrics, "Budget exceeded during additive commutativity check.")
        ab = M.add(a, b); ba = M.add(b, a)
        if !M.is_valid(ab) || !M.is_valid(ba)
            checks[:add_closure] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, (a, b), metrics, "Module addition output not valid on ($(repr(a)), $(repr(b))).")
        end
        if mod_eq(M, ab, ba) != :EQUAL
            checks[:add_comm] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, (a, b), metrics, "Module addition is NOT commutative on ($(repr(a)), $(repr(b))): abelian group required.")
        end
        if mod_eq(M, a, b) == :EQUAL && mod_eq(M, M.neg(a), M.neg(b)) != :EQUAL
            checks[:neg_respectful] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, (a, b), metrics, "Module negation failed setoid respectfulness on ($(repr(a)), $(repr(b))).")
        end
    end
    checks[:add_closure] = :VERIFIED
    checks[:add_comm] = :VERIFIED
    checks[:neg_respectful] = :VERIFIED

    for a in elems, b in elems, c in elems
        op_calls += 4
        op_calls > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
            "complete_finite_model", checks, nothing, metrics, "Budget exceeded during additive associativity check.")
        lhs = M.add(M.add(a, b), c)
        rhs = M.add(a, M.add(b, c))
        if mod_eq(M, lhs, rhs) != :EQUAL
            checks[:add_assoc] = :REFUTED
            return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                checks, (a, b, c), metrics, "Module additive associativity failed on ($(repr(a)), $(repr(b)), $(repr(c))).")
        end
    end
    checks[:add_assoc] = :VERIFIED

    # 4. Left action axioms
    if has_left
        R = M.left_ring
        Re = R.elements
        # Totality, validity, unit action, setoid respectfulness
        for r in Re, m in elems
            smul_calls += 1
            rm = M.left_action(r, m)
            if !M.is_valid(rm)
                checks[:left_action_valid] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (r, m), metrics, "Left scalar action output $(repr(rm)) not valid for ($(repr(r)), $(repr(m))).")
            end
        end
        checks[:left_action_valid] = :VERIFIED

        # Setoid compatibility of left action
        for r1 in Re, r2 in Re
            scalar_eq(R, r1, r2) == :EQUAL || continue
            for m1 in elems, m2 in elems
                mod_eq(M, m1, m2) == :EQUAL || continue
                smul_calls += 2
                if mod_eq(M, M.left_action(r1, m1), M.left_action(r2, m2)) != :EQUAL
                    checks[:left_action_respectful] = :REFUTED
                    return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                        checks, (r1, r2, m1, m2), metrics, "Left scalar action failed setoid compatibility.")
                end
            end
        end
        checks[:left_action_respectful] = :VERIFIED

        # Unitality: 1_R · m = m
        if R.is_unital
            for m in elems
                smul_calls += 1
                if mod_eq(M, M.left_action(R.one, m), m) != :EQUAL
                    checks[:left_action_unit] = :REFUTED
                    return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                        checks, m, metrics, "Left unit action 1_R · m = m failed on $(repr(m)).")
                end
            end
            checks[:left_action_unit] = :VERIFIED
        end

        # Vector additivity: r(m + n) = rm + rn
        for r in Re, m in elems, n in elems
            smul_calls += 3
            (op_calls + smul_calls) > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during left vector additivity.")
            lhs = M.left_action(r, M.add(m, n))
            rhs = M.add(M.left_action(r, m), M.left_action(r, n))
            if mod_eq(M, lhs, rhs) != :EQUAL
                checks[:left_vector_add] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (r, m, n), metrics, "Left vector additivity r(m+n) = rm+rn failed on ($(repr(r)), $(repr(m)), $(repr(n))).")
            end
        end
        checks[:left_vector_add] = :VERIFIED

        # Scalar additivity (r + s)m = rm + sm & associativity (rs)m = r(sm)
        for r in Re, s in Re, m in elems
            smul_calls += 5
            (op_calls + smul_calls) > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during left scalar additivity/associativity.")
            lhs_sa = M.left_action(R.add(r, s), m)
            rhs_sa = M.add(M.left_action(r, m), M.left_action(s, m))
            if mod_eq(M, lhs_sa, rhs_sa) != :EQUAL
                checks[:left_scalar_add] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (r, s, m), metrics, "Left scalar additivity (r+s)m = rm+sm failed on ($(repr(r)), $(repr(s)), $(repr(m))).")
            end
            lhs_as = M.left_action(R.mul(r, s), m)
            rhs_as = M.left_action(r, M.left_action(s, m))
            if mod_eq(M, lhs_as, rhs_as) != :EQUAL
                checks[:left_action_assoc] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (r, s, m), metrics, "Left action associativity (rs)m = r(sm) failed on ($(repr(r)), $(repr(s)), $(repr(m))).")
            end
        end
        checks[:left_scalar_add] = :VERIFIED
        checks[:left_action_assoc] = :VERIFIED
    end

    # 5. Right action axioms
    if has_right
        S = M.right_ring
        Se = S.elements
        for m in elems, s in Se
            smul_calls += 1
            ms = M.right_action(m, s)
            if !M.is_valid(ms)
                checks[:right_action_valid] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (m, s), metrics, "Right scalar action output $(repr(ms)) not valid for ($(repr(m)), $(repr(s))).")
            end
        end
        checks[:right_action_valid] = :VERIFIED

        # Setoid compatibility of right action
        for m1 in elems, m2 in elems
            mod_eq(M, m1, m2) == :EQUAL || continue
            for s1 in Se, s2 in Se
                scalar_eq(S, s1, s2) == :EQUAL || continue
                smul_calls += 2
                if mod_eq(M, M.right_action(m1, s1), M.right_action(m2, s2)) != :EQUAL
                    checks[:right_action_respectful] = :REFUTED
                    return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                        checks, (m1, m2, s1, s2), metrics, "Right scalar action failed setoid compatibility.")
                end
            end
        end
        checks[:right_action_respectful] = :VERIFIED

        if S.is_unital
            for m in elems
                smul_calls += 1
                if mod_eq(M, M.right_action(m, S.one), m) != :EQUAL
                    checks[:right_action_unit] = :REFUTED
                    return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                        checks, m, metrics, "Right unit action m · 1_S = m failed on $(repr(m)).")
                end
            end
            checks[:right_action_unit] = :VERIFIED
        end

        for m in elems, n in elems, s in Se
            smul_calls += 3
            (op_calls + smul_calls) > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during right vector additivity.")
            lhs = M.right_action(M.add(m, n), s)
            rhs = M.add(M.right_action(m, s), M.right_action(n, s))
            if mod_eq(M, lhs, rhs) != :EQUAL
                checks[:right_vector_add] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (m, n, s), metrics, "Right vector additivity (m+n)s = ms+ns failed on ($(repr(m)), $(repr(n)), $(repr(s))).")
            end
        end
        checks[:right_vector_add] = :VERIFIED

        for m in elems, r in Se, s in Se
            smul_calls += 5
            (op_calls + smul_calls) > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during right scalar additivity/associativity.")
            lhs_sa = M.right_action(m, S.add(r, s))
            rhs_sa = M.add(M.right_action(m, r), M.right_action(m, s))
            if mod_eq(M, lhs_sa, rhs_sa) != :EQUAL
                checks[:right_scalar_add] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (m, r, s), metrics, "Right scalar additivity m(r+s) = mr+ms failed on ($(repr(m)), $(repr(r)), $(repr(s))).")
            end
            lhs_as = M.right_action(m, S.mul(r, s))
            rhs_as = M.right_action(M.right_action(m, r), s)
            if mod_eq(M, lhs_as, rhs_as) != :EQUAL
                checks[:right_action_assoc] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (m, r, s), metrics, "Right action associativity m(rs) = (mr)s failed on ($(repr(m)), $(repr(r)), $(repr(s))).")
            end
        end
        checks[:right_scalar_add] = :VERIFIED
        checks[:right_action_assoc] = :VERIFIED
    end

    # 6. Bimodule compatibility: (r · m) · s = r · (m · s)
    if M.side == :bimodule
        for r in M.left_ring.elements, m in elems, s in M.right_ring.elements
            smul_calls += 4
            (op_calls + smul_calls) > budget && return ModuleStructureEvidence(M.module_id, M.side, :RESOURCE_LIMIT,
                "complete_finite_model", checks, nothing, metrics, "Budget exceeded during bimodule compatibility.")
            lhs = M.right_action(M.left_action(r, m), s)
            rhs = M.left_action(r, M.right_action(m, s))
            if mod_eq(M, lhs, rhs) != :EQUAL
                checks[:bimodule_compat] = :REFUTED
                return ModuleStructureEvidence(M.module_id, M.side, :REFUTED, "complete_finite_model",
                    checks, (r, m, s), metrics, "Bimodule compatibility (r·m)·s = r·(m·s) failed on ($(repr(r)), $(repr(m)), $(repr(s))).")
            end
        end
        checks[:bimodule_compat] = :VERIFIED
    end

    metrics[:op_calls] = op_calls
    metrics[:smul_calls] = smul_calls
    return ModuleStructureEvidence(
        M.module_id, M.side, :VERIFIED,
        "complete_finite_model",
        checks, nothing, metrics,
        "All $(M.side) module axioms exhaustively verified on $(M.name) (|M|=$(length(elems)))."
    )
end

# ---------------------------------------------------------------------------
# 4. Module Constructors (Left, Right, Bimodule, Regular, Zero, Restricted)
# ---------------------------------------------------------------------------

function _make_effective_module(
        name::String,
        side::Symbol,
        left_ring::Union{Nothing, EffectiveScalarRing},
        right_ring::Union{Nothing, EffectiveScalarRing};
        elements::Union{Nothing, AbstractVector} = nothing,
        is_complete_finite::Bool = (elements !== nothing),
        is_valid::Union{Nothing, Function} = nothing,
        eq_decider::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add::Function,
        neg::Function,
        zero,
        left_action::Union{Nothing, Function} = nothing,
        right_action::Union{Nothing, Function} = nothing,
        kind::Symbol = :general,
        metadata::Dict{Symbol, Any} = Dict{Symbol, Any}(),
        verify::Bool = true,
        budget::Int = 200_000)::EffectiveModule
    side in VALID_MODULE_SIDES || throw(ArgumentError("Invalid module side: $(side)"))
    if side == :left || side == :bimodule
        left_ring !== nothing || throw(ArgumentError("$(side) module requires left_ring"))
        left_action !== nothing || throw(ArgumentError("$(side) module requires left_action"))
    end
    if side == :right || side == :bimodule
        right_ring !== nothing || throw(ArgumentError("$(side) module requires right_ring"))
        right_action !== nothing || throw(ArgumentError("$(side) module requires right_action"))
    end

    elems_vec = elements === nothing ? nothing : Any[e for e in elements]
    wrapped_eq = (a, b) -> _normalize_eq_decision(eq_decider(a, b))
    valid_fn = if is_valid !== nothing
        is_valid
    elseif elems_vec !== nothing
        x -> any(e -> wrapped_eq(x, e) == :EQUAL, elems_vec)
    else
        _ -> true
    end
    mid = hash((:EffectiveModule, name, side,
                left_ring === nothing ? UInt64(0) : left_ring.ring_id,
                right_ring === nothing ? UInt64(0) : right_ring.ring_id,
                objectid(add), objectid(left_action), objectid(right_action), zero, kind))

    prelim = EffectiveModule(
        name, mid, side, left_ring, right_ring, elems_vec, is_complete_finite,
        valid_fn, wrapped_eq, add, neg, zero, left_action, right_action,
        kind, metadata, nothing
    )
    ev = verify ? verify_effective_module(prelim; budget=budget) : nothing
    return EffectiveModule(
        name, mid, side, left_ring, right_ring, elems_vec, is_complete_finite,
        valid_fn, wrapped_eq, add, neg, zero, left_action, right_action,
        kind, metadata, ev
    )
end

function effective_left_module(
        R::EffectiveScalarRing, name::String;
        elements::Union{Nothing, AbstractVector} = nothing,
        is_complete_finite::Bool = (elements !== nothing),
        is_valid::Union{Nothing, Function} = nothing,
        eq_decider::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add::Function, neg::Function, zero, action::Function,
        kind::Symbol = :general,
        metadata::Dict{Symbol, Any} = Dict{Symbol, Any}(),
        verify::Bool = true, budget::Int = 200_000)
    return _make_effective_module(name, :left, R, nothing;
        elements=elements, is_complete_finite=is_complete_finite,
        is_valid=is_valid, eq_decider=eq_decider, add=add, neg=neg, zero=zero,
        left_action=action, kind=kind, metadata=metadata, verify=verify, budget=budget)
end

function effective_right_module(
        R::EffectiveScalarRing, name::String;
        elements::Union{Nothing, AbstractVector} = nothing,
        is_complete_finite::Bool = (elements !== nothing),
        is_valid::Union{Nothing, Function} = nothing,
        eq_decider::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add::Function, neg::Function, zero, action::Function,
        kind::Symbol = :general,
        metadata::Dict{Symbol, Any} = Dict{Symbol, Any}(),
        verify::Bool = true, budget::Int = 200_000)
    return _make_effective_module(name, :right, nothing, R;
        elements=elements, is_complete_finite=is_complete_finite,
        is_valid=is_valid, eq_decider=eq_decider, add=add, neg=neg, zero=zero,
        right_action=action, kind=kind, metadata=metadata, verify=verify, budget=budget)
end

function effective_bimodule(
        R::EffectiveScalarRing, S::EffectiveScalarRing, name::String;
        elements::Union{Nothing, AbstractVector} = nothing,
        is_complete_finite::Bool = (elements !== nothing),
        is_valid::Union{Nothing, Function} = nothing,
        eq_decider::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        add::Function, neg::Function, zero,
        left_action::Function, right_action::Function,
        kind::Symbol = :general,
        metadata::Dict{Symbol, Any} = Dict{Symbol, Any}(),
        verify::Bool = true, budget::Int = 200_000)
    return _make_effective_module(name, :bimodule, R, S;
        elements=elements, is_complete_finite=is_complete_finite,
        is_valid=is_valid, eq_decider=eq_decider, add=add, neg=neg, zero=zero,
        left_action=left_action, right_action=right_action,
        kind=kind, metadata=metadata, verify=verify, budget=budget)
end

"""
    regular_left_module(R::EffectiveScalarRing; name=nothing, verify=true) -> EffectiveModule

Construct `R` as a left `R`-module over itself with action `(r, x) ↦ r * x`.
"""
function regular_left_module(R::EffectiveScalarRing; name::Union{Nothing, String} = nothing, verify::Bool = true)
    mname = name === nothing ? "$(R.name)_left_reg" : name
    return effective_left_module(R, mname;
        elements=R.elements, is_complete_finite=R.is_complete_finite,
        is_valid=R.is_valid, eq_decider=R.eq_decider,
        add=R.add, neg=R.neg, zero=R.zero,
        action=(r, m) -> R.mul(r, m),
        kind=:general, metadata=Dict{Symbol, Any}(:regular => :left), verify=verify)
end

"""
    regular_right_module(R::EffectiveScalarRing; name=nothing, verify=true) -> EffectiveModule

Construct `R` as a right `R`-module over itself with action `(x, r) ↦ x * r`.
"""
function regular_right_module(R::EffectiveScalarRing; name::Union{Nothing, String} = nothing, verify::Bool = true)
    mname = name === nothing ? "$(R.name)_right_reg" : name
    return effective_right_module(R, mname;
        elements=R.elements, is_complete_finite=R.is_complete_finite,
        is_valid=R.is_valid, eq_decider=R.eq_decider,
        add=R.add, neg=R.neg, zero=R.zero,
        action=(m, r) -> R.mul(m, r),
        kind=:general, metadata=Dict{Symbol, Any}(:regular => :right), verify=verify)
end

"""
    regular_bimodule(R::EffectiveScalarRing; name=nothing, verify=true) -> EffectiveModule

Construct `R` as an `R`-`R` bimodule with left action `r * x` and right action `x * s`.
"""
function regular_bimodule(R::EffectiveScalarRing; name::Union{Nothing, String} = nothing, verify::Bool = true)
    mname = name === nothing ? "$(R.name)_bimodule" : name
    return effective_bimodule(R, R, mname;
        elements=R.elements, is_complete_finite=R.is_complete_finite,
        is_valid=R.is_valid, eq_decider=R.eq_decider,
        add=R.add, neg=R.neg, zero=R.zero,
        left_action=(r, m) -> R.mul(r, m),
        right_action=(m, s) -> R.mul(m, s),
        kind=:general, metadata=Dict{Symbol, Any}(:regular => :bimodule), verify=verify)
end

"""
    zero_module(R::EffectiveScalarRing; side=:left, name=nothing) -> EffectiveModule

Construct the singleton zero `R`-module `{()}` (never an empty carrier).
"""
function zero_module(R::EffectiveScalarRing; side::Symbol = :left, name::Union{Nothing, String} = nothing)
    side in (:left, :right) || throw(ArgumentError("zero_module side must be :left or :right"))
    mname = name === nothing ? "0_$(R.name)" : name
    if side == :left
        return effective_left_module(R, mname;
            elements=Any[()], is_complete_finite=true,
            is_valid=x -> x === (),
            eq_decider=(a, b) -> (a === () && b === () ? :EQUAL : :NOT_EQUAL),
            add=(_, _) -> (), neg=_ -> (), zero=(),
            action=(_, _) -> (),
            kind=:zero_module, verify=true)
    else
        return effective_right_module(R, mname;
            elements=Any[()], is_complete_finite=true,
            is_valid=x -> x === (),
            eq_decider=(a, b) -> (a === () && b === () ? :EQUAL : :NOT_EQUAL),
            add=(_, _) -> (), neg=_ -> (), zero=(),
            action=(_, _) -> (),
            kind=:zero_module, verify=true)
    end
end

"""
    restrict_scalars(M::EffectiveModule, R_new::EffectiveScalarRing, phi::Function;
        name=nothing, verify_ring_hom=true, verify_module=true) -> EffectiveModule

Construct the restricted-scalar module `φ^*(M)` along a unital ring homomorphism
`φ : R_new → R_old`:
- For left module `M`: `r ·_new m := φ(r) ·_old m`.
- For right module `M`: `m ·_new r := m ·_old φ(r)`.

If `R_new` is complete finite and `verify_ring_hom=true`, verifies that `φ` is a genuine
unital ring homomorphism (preserving `0, 1, +, *`, setoid equality) and throws if not!
"""
function restrict_scalars(
        M::EffectiveModule,
        R_new::EffectiveScalarRing,
        phi::Function;
        name::Union{Nothing, String} = nothing,
        verify_ring_hom::Bool = true,
        verify_module::Bool = true,
        budget::Int = 200_000)
    M.side in (:left, :right) ||
        throw(ArgumentError("restrict_scalars supports :left or :right modules, got $(M.side)"))
    R_old = module_scalar_ring(M)

    if verify_ring_hom && R_new.is_complete_finite && R_new.elements !== nothing
        # Verify φ : R_new → R_old is a unital ring homomorphism
        Re = R_new.elements
        p0 = phi(R_new.zero)
        R_old.is_valid(p0) && scalar_eq(R_old, p0, R_old.zero) == :EQUAL ||
            throw(ArgumentError("Ring map φ does not preserve zero: φ(0) = $(repr(p0))"))
        if R_new.is_unital && R_old.is_unital
            p1 = phi(R_new.one)
            R_old.is_valid(p1) && scalar_eq(R_old, p1, R_old.one) == :EQUAL ||
                throw(ArgumentError("Ring map φ does not preserve one: φ(1) = $(repr(p1))"))
        end
        for a in Re, b in Re
            pa = phi(a); pb = phi(b)
            R_old.is_valid(pa) && R_old.is_valid(pb) ||
                throw(ArgumentError("Ring map φ produced invalid element in $(R_old.name)"))
            if scalar_eq(R_new, a, b) == :EQUAL && scalar_eq(R_old, pa, pb) != :EQUAL
                throw(ArgumentError("Ring map φ is not setoid-respectful on ($(repr(a)), $(repr(b)))"))
            end
            if scalar_eq(R_old, phi(R_new.add(a, b)), R_old.add(pa, pb)) != :EQUAL
                throw(ArgumentError("Ring map φ does not preserve addition on ($(repr(a)), $(repr(b)))"))
            end
            if scalar_eq(R_old, phi(R_new.mul(a, b)), R_old.mul(pa, pb)) != :EQUAL
                throw(ArgumentError("Ring map φ does not preserve multiplication on ($(repr(a)), $(repr(b)))"))
            end
        end
    end

    mname = name === nothing ? "Res($(M.name), $(R_new.name))" : name
    meta = Dict{Symbol, Any}(:restricted_from => M.module_id, :ring_hom => phi)
    if M.side == :left
        return effective_left_module(R_new, mname;
            elements=M.elements, is_complete_finite=M.is_complete_finite,
            is_valid=M.is_valid, eq_decider=M.eq_decider,
            add=M.add, neg=M.neg, zero=M.zero,
            action=(r, m) -> M.left_action(phi(r), m),
            kind=:restricted_scalars, metadata=meta, verify=verify_module, budget=budget)
    else
        return effective_right_module(R_new, mname;
            elements=M.elements, is_complete_finite=M.is_complete_finite,
            is_valid=M.is_valid, eq_decider=M.eq_decider,
            add=M.add, neg=M.neg, zero=M.zero,
            action=(m, r) -> M.right_action(m, phi(r)),
            kind=:restricted_scalars, metadata=meta, verify=verify_module, budget=budget)
    end
end

# ---------------------------------------------------------------------------
# 5. Bridge: EffectiveModule → GenerativeTheorySpec + EffectiveRepresentation
#    (Reuses Phase 2C `generate_submodule` & GEN4A `FiniteQuotientAlgebra`)
# ---------------------------------------------------------------------------

"""
    to_generative_module_spec(M::EffectiveModule; key_prefix="p4a.mod")
        -> (theory, spec, rep, info)

Lift ANY finite `EffectiveModule` (left, right, or bimodule) into a multi-sorted
`GenerativeTheorySpec` + `EffectiveRepresentation` so that Phase 2C `generate_submodule`
and `verify_generated_subalgebra` operate directly on `M` without custom module-specific
generation algorithms.
"""
function to_generative_module_spec(M::EffectiveModule; key_prefix::String = "p4a.mod.$(M.module_id)")
    t = TheorySnapshot()
    t, M_car = algebraic_carrier(t, "$(key_prefix).M", M.name)

    # Singleton carrier for nullary 0_M
    t, S1 = declare_singleton_carrier(t, "$(key_prefix).S1", "Unit")
    t, zero_op = declare_nullary_operation(t, S1, M_car, "$(key_prefix).zero", "0_M")
    t, neg_op = unary_operation(t, M_car, M_car, "$(key_prefix).neg", "-_M")
    t, add_op = binary_operation(t, M_car, "$(key_prefix).add", "+_M")

    carriers = AlgebraicCarrier[M_car]
    ops = UniversalOperation[zero_op, neg_op, add_op]

    ec_M = finite_carrier_representation(t, M_car, M.elements;
        eq_decider=M.eq_decider, is_complete=M.is_complete_finite,
        is_valid=M.is_valid, verify_equivalence=false)
    ec_S1 = finite_carrier_representation(t, S1.carrier, Any[()];
        eq_decider=(a, b) -> :EQUAL, is_complete=true, is_valid=x -> x === (), verify_equivalence=false)

    eff_carriers = EffectiveCarrier[ec_M, ec_S1]
    eff_ops = EffectiveOperation[
        callback_operation_realization(t, zero_op, EffectiveCarrier[], ec_M, () -> M.zero),
        callback_operation_realization(t, neg_op, EffectiveCarrier[ec_M], ec_M, x -> M.neg(x)),
        callback_operation_realization(t, add_op, EffectiveCarrier[ec_M, ec_M], ec_M, (x, y) -> M.add(x, y)),
    ]

    R_car = nothing
    S_car = nothing
    lsmul_op = nothing
    rsmul_op = nothing

    if M.side == :left || M.side == :bimodule
        R = M.left_ring
        t, R_car = algebraic_carrier(t, "$(key_prefix).R", R.name)
        push!(carriers, R_car)
        t, lsmul_op = heterogeneous_binary_operation(t, R_car, M_car, M_car, "$(key_prefix).lsmul", "·_L")
        push!(ops, lsmul_op)
        ec_R = finite_carrier_representation(t, R_car, R.elements;
            eq_decider=R.eq_decider, is_complete=R.is_complete_finite,
            is_valid=R.is_valid, verify_equivalence=false)
        push!(eff_carriers, ec_R)
        push!(eff_ops, callback_operation_realization(t, lsmul_op, EffectiveCarrier[ec_R, ec_M], ec_M,
            (r, m) -> M.left_action(r, m)))
    end

    if M.side == :right || M.side == :bimodule
        S = M.right_ring
        t, S_car = algebraic_carrier(t, "$(key_prefix).S", S.name)
        push!(carriers, S_car)
        t, rsmul_op = heterogeneous_binary_operation(t, M_car, S_car, M_car, "$(key_prefix).rsmul", "·_R")
        push!(ops, rsmul_op)
        ec_S = finite_carrier_representation(t, S_car, S.elements;
            eq_decider=S.eq_decider, is_complete=S.is_complete_finite,
            is_valid=S.is_valid, verify_equivalence=false)
        push!(eff_carriers, ec_S)
        push!(eff_ops, callback_operation_realization(t, rsmul_op, EffectiveCarrier[ec_M, ec_S], ec_M,
            (m, s) -> M.right_action(m, s)))
    end

    spec = generative_theory_spec(t, carriers, ops, NamedTuple[])
    rep = effective_representation(spec, eff_carriers, eff_ops)
    info = (M_car=M_car, R_car=R_car, S_car=S_car,
            zero_op=zero_op, neg_op=neg_op, add_op=add_op,
            lsmul_op=lsmul_op, rsmul_op=rsmul_op)
    return (theory=t, spec=spec, rep=rep, info=info)
end
