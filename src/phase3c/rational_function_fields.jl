# Algebra Phase 3C — Rational Function Fields K(x), K(x₁,...,x_n),
# RationalFunctionDomain <: CoefficientDomain, GEN4C Symbolic Linear Solving
# & Exact Matrix Resolvent G(z) = (zI - H)⁻¹
#
# Mathematical contracts:
# - Reuses Phase 3B `FractionFieldEvidence` (requiring integral domain qualification
#   so `S = R[x] \ {0}` is multiplicatively closed and cancellative: `f/g == h/k ⇔ f*k == h*g`).
# - Strictly rejects zero denominator polynomials (`DomainError`).
# - Strictly distinguishes:
#     (1) Field equality in `K(x)` (where `(x² - 1)/(x - 1) == x + 1`),
#     (2) Original unreduced denominator restrictions (`x - 1 != 0` for direct substitution),
#     (3) Formal nonzero polynomial `p != 0` (invertible in `K(x)`) vs. pointwise
#         nonzero function (`p(1) == 0` forbids evaluating `1/(x-1)` at `x = 1`!).
# - `RationalFunctionDomain <: CoefficientDomain` feeds directly into GEN4C
#   `solve_exact_linear_system` with ZERO reimplementation of Gaussian elimination!
# - Records all elimination pivot non-zero conditions and labels symbolic linear
#   solutions honestly as `:generic_rational_function_solution` (never pretending
#   full parameter-space stratification is complete).
# - Computes exact symbolic Resolvent `G(z) = (zI - H)⁻¹` (and parametric `G(z, t)`)
#   via generic GEN4C linear solving — NEVER via hardcoded 2×2 inverse formulas —
#   and independently verifies BOTH `(zI - H) G(z) == I` and `G(z) (zI - H) == I`
#   symbolically in the rational function field!

# ---------------------------------------------------------------------------
# 1. Rational Function Field K(x) and K(x₁, ..., x_n)
# ---------------------------------------------------------------------------

"""
    RationalFunctionField{PR}

Effective fraction field `Frac(PR)` of an integral-domain polynomial ring `PR`
(either `UnivariatePolynomialRing` or `MultivariatePolynomialRing`).
Reuses Phase 3B `FractionFieldEvidence`.
"""
struct RationalFunctionField{PR}
    poly_ring::PR
    normalize_with_gcd::Bool
    evidence::FractionFieldEvidence
    fingerprint::UInt64
    name::String
end

Base.:(==)(a::RationalFunctionField, b::RationalFunctionField)::Bool =
    a.fingerprint == b.fingerprint
Base.hash(f::RationalFunctionField, h::UInt) = hash((:RationalFunctionField, f.fingerprint), h)
Base.show(io::IO, f::RationalFunctionField) = print(io, f.name)

"""
    fraction_field(P::UnivariatePolynomialRing; normalize_with_gcd=true) -> RationalFunctionField

Construct the univariate rational function field `Frac(P) = K(x)` (reusing Phase 3B
`FractionFieldEvidence`). Strictly rejects non-integral-domain polynomial rings (e.g. `(ℤ/4ℤ)[x]`).
"""
function fraction_field(
        P::UnivariatePolynomialRing{D, C};
        normalize_with_gcd::Bool = true)::RationalFunctionField{UnivariatePolynomialRing{D, C}} where {D, C}
    P.is_integral_domain ||
        throw(ArgumentError("Cannot form fraction field of '$(P.name)': base ring '$(coeff_domain_name(P.domain))' is not a verified integral domain."))
    can_gcd = coeff_is_field(P.domain)
    use_gcd = normalize_with_gcd && can_gcd
    ev = FractionFieldEvidence(
        :VERIFIED, :computational,
        "exact univariate rational function field Frac($(P.name)) (gcd_normalization=$(use_gcd))",
        true, true, true, use_gcd,
        "Integral domain $(P.name) admits cancellative fraction field Frac($(P.name)) with S = $(P.name) \\ {0}.",
        P.fingerprint)
    fp = hash((:RationalFunctionField, P.fingerprint, use_gcd))
    fname = "$(coeff_domain_name(P.domain))($(P.var.display_name))"
    return RationalFunctionField{UnivariatePolynomialRing{D, C}}(P, use_gcd, ev, fp, fname)
end

"""
    fraction_field(P::MultivariatePolynomialRing; normalize_with_gcd=false) -> RationalFunctionField

Construct the multivariate rational function field `Frac(P) = K(x₁,...,x_n)`.
Uses exact cross-multiplication equality without requiring general multivariate GCD.
"""
function fraction_field(
        P::MultivariatePolynomialRing{D, C};
        normalize_with_gcd::Bool = false)::RationalFunctionField{MultivariatePolynomialRing{D, C}} where {D, C}
    P.is_integral_domain ||
        throw(ArgumentError("Cannot form fraction field of '$(P.name)': base ring '$(coeff_domain_name(P.domain))' is not a verified integral domain."))
    ev = FractionFieldEvidence(
        :VERIFIED, :computational,
        "exact multivariate rational function field Frac($(P.name)) (unreduced cross-multiplication equality)",
        true, true, true, false,
        "Integral domain $(P.name) admits cancellative fraction field Frac($(P.name)) with S = $(P.name) \\ {0}.",
        P.fingerprint)
    fp = hash((:RationalFunctionField, P.fingerprint, false))
    vlist = join([v.display_name for v in P.vars], ", ")
    fname = "$(coeff_domain_name(P.domain))($(vlist))"
    return RationalFunctionField{MultivariatePolynomialRing{D, C}}(P, false, ev, fp, fname)
end

# ---------------------------------------------------------------------------
# 2. Rational Function Elements (With Original Denominator Restrictions)
# ---------------------------------------------------------------------------

"""
    RationalFunctionElement{PR, P}

An exact element `num / den` in `RationalFunctionField{PR}`:
- `num::P`, `den::P` with `den != 0` (normalized by GCD when enabled on univariate `K(x)`).
- `original_denominators::Vector{P}`: preserves the uncancelled denominator(s) from
  the expression that produced this element, so direct-substitution domain restrictions
  (e.g. `x - 1 != 0` for `(x^2 - 1)/(x - 1)`) are NEVER silently forgotten after cancellation!
"""
struct RationalFunctionElement{PR, P}
    field::RationalFunctionField{PR}
    num::P
    den::P
    original_denominators::Vector{P}
end

function _rf_zero_poly(P::UnivariatePolynomialRing)
    return poly_zero(P)
end
function _rf_one_poly(P::UnivariatePolynomialRing)
    return poly_one(P)
end
function _rf_zero_poly(P::MultivariatePolynomialRing)
    return mv_zero(P)
end
function _rf_one_poly(P::MultivariatePolynomialRing)
    return mv_one(P)
end

function _rf_check_same_field(a::RationalFunctionElement, b::RationalFunctionElement)
    a.field.fingerprint == b.field.fingerprint ||
        throw(ArgumentError("Cannot mix rational functions from distinct fields '$(a.field.name)' and '$(b.field.name)'."))
end

function _rf_normalize_pair(F::RationalFunctionField{UnivariatePolynomialRing{D, C}},
                            num::UnivariatePolynomial{D, C},
                            den::UnivariatePolynomial{D, C}) where {D, C}
    if poly_iszero(num)
        return (poly_zero(F.poly_ring), poly_one(F.poly_ring))
    end
    if F.normalize_with_gcd && coeff_is_field(F.poly_ring.domain)
        g = poly_gcd(num, den)
        if poly_degree(g) > 0
            num, _ = poly_divrem(num, g)
            den, _ = poly_divrem(den, g)
        end
        # Make denominator monic for canonical representation
        lc_inv = coeff_inv(F.poly_ring.domain, poly_leading_coeff(den))
        num = poly_smul(lc_inv, num)
        den = poly_smul(lc_inv, den)
    end
    return (num, den)
end

function _rf_normalize_pair(F::RationalFunctionField{MultivariatePolynomialRing{D, C}},
                            num::MultivariatePolynomial{D, C},
                            den::MultivariatePolynomial{D, C}) where {D, C}
    if iszero(num)
        return (mv_zero(F.poly_ring), mv_one(F.poly_ring))
    end
    # Normalize leading coeff of den to 1 over fields if helpful (keeps expressions clean without needing mv GCD)
    if coeff_is_field(F.poly_ring.domain)
        lc = leading_coefficient(den)
        if !coeff_iszero(F.poly_ring.domain, lc) && !coeff_equal(F.poly_ring.domain, lc, coeff_one(F.poly_ring.domain))
            lc_inv = coeff_inv(F.poly_ring.domain, lc)
            s = mv_const(F.poly_ring, lc_inv)
            num = s * num
            den = s * den
        end
    end
    return (num, den)
end

function _merge_orig_dens(v1::Vector{P}, v2::Vector{P}) where {P}
    out = copy(v1)
    for p in v2
        if !any(q -> q == p, out)
            push!(out, p)
        end
    end
    return out
end

"""
    rational_function(F::RationalFunctionField, num, den=_rf_one_poly(F.poly_ring);
                      normalize=F.normalize_with_gcd) -> RationalFunctionElement

Construct `num / den ∈ F`. Strictly rejects zero denominator `den == 0` (`DomainError`).
Preserves `den` in `original_denominators` even if GCD cancellation simplifies `num/den`.
"""
function rational_function(
        F::RationalFunctionField{PR},
        num::P,
        den::P = _rf_one_poly(F.poly_ring);
        normalize::Bool = F.normalize_with_gcd) where {PR, P}
    num.ring.fingerprint == F.poly_ring.fingerprint ||
        throw(ArgumentError("Numerator does not belong to $(F.poly_ring.name)."))
    den.ring.fingerprint == F.poly_ring.fingerprint ||
        throw(ArgumentError("Denominator does not belong to $(F.poly_ring.name)."))
    iszero(den) && throw(DomainError(den, "Denominator polynomial cannot be zero in $(F.name)."))
    orig = P[den]
    n2, d2 = normalize ? _rf_normalize_pair(F, num, den) : (num, den)
    return RationalFunctionElement{PR, P}(F, n2, d2, orig)
end

rf_zero(F::RationalFunctionField) = rational_function(F, _rf_zero_poly(F.poly_ring), _rf_one_poly(F.poly_ring))
rf_one(F::RationalFunctionField) = rational_function(F, _rf_one_poly(F.poly_ring), _rf_one_poly(F.poly_ring))
rf_iszero(r::RationalFunctionElement)::Bool = iszero(r.num)

function rf_normalize(r::RationalFunctionElement{PR, P})::RationalFunctionElement{PR, P} where {PR, P}
    n2, d2 = _rf_normalize_pair(r.field, r.num, r.den)
    return RationalFunctionElement{PR, P}(r.field, n2, d2, copy(r.original_denominators))
end

function rf_equal(a::RationalFunctionElement, b::RationalFunctionElement)::Bool
    _rf_check_same_field(a, b)
    # Exact cancellative cross-multiplication: a.num * b.den == b.num * a.den
    return (a.num * b.den) == (b.num * a.den)
end

Base.:(==)(a::RationalFunctionElement, b::RationalFunctionElement)::Bool = rf_equal(a, b)
Base.iszero(r::RationalFunctionElement)::Bool = rf_iszero(r)

function Base.:+(a::RationalFunctionElement{PR, P}, b::RationalFunctionElement{PR, P}) where {PR, P}
    _rf_check_same_field(a, b)
    F = a.field
    num = a.num * b.den + b.num * a.den
    den = a.den * b.den
    orig = _merge_orig_dens(a.original_denominators, b.original_denominators)
    n2, d2 = F.normalize_with_gcd ? _rf_normalize_pair(F, num, den) : (num, den)
    return RationalFunctionElement{PR, P}(F, n2, d2, orig)
end

function Base.:-(a::RationalFunctionElement{PR, P}) where {PR, P}
    return RationalFunctionElement{PR, P}(a.field, -a.num, a.den, copy(a.original_denominators))
end

Base.:-(a::RationalFunctionElement, b::RationalFunctionElement) = a + (-b)

function Base.:*(a::RationalFunctionElement{PR, P}, b::RationalFunctionElement{PR, P}) where {PR, P}
    _rf_check_same_field(a, b)
    F = a.field
    num = a.num * b.num
    den = a.den * b.den
    orig = _merge_orig_dens(a.original_denominators, b.original_denominators)
    n2, d2 = F.normalize_with_gcd ? _rf_normalize_pair(F, num, den) : (num, den)
    return RationalFunctionElement{PR, P}(F, n2, d2, orig)
end

function rf_inv(a::RationalFunctionElement{PR, P})::RationalFunctionElement{PR, P} where {PR, P}
    iszero(a.num) && throw(DomainError(a, "Cannot invert zero rational function in $(a.field.name)."))
    F = a.field
    orig = _merge_orig_dens(a.original_denominators, P[a.num])
    n2, d2 = F.normalize_with_gcd ? _rf_normalize_pair(F, a.den, a.num) : (a.den, a.num)
    return RationalFunctionElement{PR, P}(F, n2, d2, orig)
end

Base.inv(a::RationalFunctionElement) = rf_inv(a)
Base.:/(a::RationalFunctionElement, b::RationalFunctionElement) = a * rf_inv(b)

function Base.show(io::IO, r::RationalFunctionElement)
    if r.den == _rf_one_poly(r.field.poly_ring)
        print(io, "($(r.num))")
    else
        print(io, "($(r.num)) / ($(r.den))")
    end
end

"""
    eval_rational_function(r::RationalFunctionElement, x; check_original_denominators=true) -> NamedTuple

Evaluates a univariate rational function `r(x)` at a concrete point `x ∈ K`:
- Distinguishes direct evaluation (checking `original_denominators` for removable singularities,
  e.g. `(x^2-1)/(x-1)` at `x=1`) from extended/reduced evaluation (`r.den(x) != 0`).
- Strictly refuses division by zero when `r.den(x) == 0`!
"""
function eval_rational_function(
        r::RationalFunctionElement{UnivariatePolynomialRing{D, C}, UnivariatePolynomial{D, C}},
        x;
        check_original_denominators::Bool = true) where {D, C}
    d = r.field.poly_ring.domain
    coeff_is_field(d) || return (status = :UNSUPPORTED, value = nothing,
        reason = "Exact division in evaluation requires a field coefficient domain.")
    xv = _coerce_poly_coeff(d, x)
    den_val = poly_eval(r.den, xv)
    if coeff_iszero(d, den_val)
        return (status = :UNDEFINED_POLE, value = nothing,
                reason = "Reduced denominator $(r.den) vanishes at x = $(coeff_format(d, xv)); expression is undefined.")
    end
    orig_vanished = any(od -> coeff_iszero(d, poly_eval(od, xv)), r.original_denominators)
    num_val = poly_eval(r.num, xv)
    val = coeff_mul(d, num_val, coeff_inv(d, den_val))
    if check_original_denominators && orig_vanished
        return (status = :REMOVABLE_SINGULARITY, value = val,
                reason = "Original expression denominator vanishes at x = $(coeff_format(d, xv)); direct substitution undefined, reduced limit value is $(coeff_format(d, val)).")
    end
    return (status = :DEFINED, value = val,
            reason = "Evaluated cleanly at x = $(coeff_format(d, xv)).")
end

# ---------------------------------------------------------------------------
# 3. RationalFunctionDomain <: CoefficientDomain (GEN4C Bridge!)
# ---------------------------------------------------------------------------

"""
    RationalFunctionDomain{PR, P} <: CoefficientDomain

Adapts any `RationalFunctionField{PR}` (`K(x)` or `K(x₁,...,x_n)`) to a GEN4B
`CoefficientDomain` with `coeff_is_field == true`, enabling GEN4C `solve_exact_linear_system`
to execute directly on matrices with rational-function entries!
"""
struct RationalFunctionDomain{PR, P} <: CoefficientDomain
    field::RationalFunctionField{PR}
    characteristic::BigInt
    name::String

    function RationalFunctionDomain(F::RationalFunctionField{PR}; name::Union{Nothing, String}=nothing) where {PR}
        P = PR <: UnivariatePolynomialRing ? UnivariatePolynomial{typeof(F.poly_ring.domain), coeff_type(F.poly_ring.domain)} :
                                             MultivariatePolynomial{typeof(F.poly_ring.domain), coeff_type(F.poly_ring.domain)}
        ch = coeff_characteristic(F.poly_ring.domain)
        dname = name === nothing ? F.name : name
        return new{PR, P}(F, ch, dname)
    end
end

Base.:(==)(a::RationalFunctionDomain, b::RationalFunctionDomain) = a.field.fingerprint == b.field.fingerprint
Base.hash(a::RationalFunctionDomain, h::UInt) = hash((:RationalFunctionDomain, a.field.fingerprint), h)

coeff_type(::RationalFunctionDomain{PR, P}) where {PR, P} = RationalFunctionElement{PR, P}
coeff_characteristic(d::RationalFunctionDomain) = d.characteristic
coeff_is_field(::RationalFunctionDomain) = true
coeff_is_commutative(::RationalFunctionDomain) = true
coeff_is_unital(::RationalFunctionDomain) = true
coeff_is_integral_domain(::RationalFunctionDomain) = true
coeff_is_finite(::RationalFunctionDomain) = false
coeff_domain_name(d::RationalFunctionDomain) = d.name
coeff_zero(d::RationalFunctionDomain) = rf_zero(d.field)
coeff_one(d::RationalFunctionDomain) = rf_one(d.field)

function coeff_from_int(d::RationalFunctionDomain{UnivariatePolynomialRing{D, C}, P}, n::Integer) where {D, C, P}
    return rational_function(d.field, poly_const(d.field.poly_ring, n))
end
function coeff_from_int(d::RationalFunctionDomain{MultivariatePolynomialRing{D, C}, P}, n::Integer) where {D, C, P}
    return rational_function(d.field, mv_const(d.field.poly_ring, n))
end

function coeff_coerce(d::RationalFunctionDomain{PR, P}, c) where {PR, P}
    if c isa RationalFunctionElement{PR, P}
        c.field.fingerprint == d.field.fingerprint ||
            throw(ArgumentError("Rational function belongs to '$(c.field.name)', not '$(d.name)'."))
        return c
    elseif c isa P
        return rational_function(d.field, c)
    elseif c isa AbstractFloat
        throw(ArgumentError("Floating-point coercion ($(repr(c))) into $(d.name) is prohibited."))
    elseif PR <: UnivariatePolynomialRing
        return rational_function(d.field, poly_const(d.field.poly_ring, c))
    else
        return rational_function(d.field, mv_const(d.field.poly_ring, c))
    end
end

coeff_add(::RationalFunctionDomain, a::RationalFunctionElement, b::RationalFunctionElement) = a + b
coeff_sub(::RationalFunctionDomain, a::RationalFunctionElement, b::RationalFunctionElement) = a - b
coeff_neg(::RationalFunctionDomain, a::RationalFunctionElement) = -a
coeff_mul(::RationalFunctionDomain, a::RationalFunctionElement, b::RationalFunctionElement) = a * b
coeff_iszero(::RationalFunctionDomain, a::RationalFunctionElement) = rf_iszero(a)
coeff_equal(::RationalFunctionDomain, a::RationalFunctionElement, b::RationalFunctionElement) = rf_equal(a, b)
coeff_isunit(::RationalFunctionDomain, a::RationalFunctionElement) = !rf_iszero(a)
coeff_inv(::RationalFunctionDomain, a::RationalFunctionElement) = rf_inv(a)
coeff_format(::RationalFunctionDomain, a::RationalFunctionElement) = string(a)

effective_coefficient_domain(F::RationalFunctionField; name::Union{Nothing, String}=nothing) =
    RationalFunctionDomain(F; name=name)

# ---------------------------------------------------------------------------
# 4. Symbolic Linear Solving over RationalFunctionDomain (Reusing GEN4C!)
# ---------------------------------------------------------------------------

"""
    SymbolicLinearSolutionEvidence

Records the result of solving `A x = b` over `RationalFunctionDomain` via GEN4C
`solve_exact_linear_system`, explicitly tracking:
- `pivot_nonzero_conditions`: non-constant denominators inverted during elimination
  (special parameter points where elimination degenerates and must be re-solved!)
- `result_denominators`: denominators appearing in the symbolic solution
- `solution_scope`: `:generic_rational_function_solution` (honestly noting this is
  NOT a full parameter-space branch classification).
"""
struct SymbolicLinearSolutionEvidence{PR, P}
    status::Symbol
    domain::RationalFunctionDomain{PR, P}
    solve_result::LinearSolveResult{RationalFunctionDomain{PR, P}, RationalFunctionElement{PR, P}}
    pivot_nonzero_conditions::Vector{P}
    result_denominators::Vector{P}
    solution_scope::Symbol
    verified::Bool
    reason::String
end

function _is_nonconstant_poly(p::UnivariatePolynomial)::Bool
    return poly_degree(p) >= 1
end
function _is_nonconstant_poly(p::MultivariatePolynomial)::Bool
    return total_degree(p) >= 1
end

"""
    solve_symbolic_linear_system(F::RationalFunctionField, A::AbstractMatrix, b::AbstractVector;
                                 max_steps=200_000) -> SymbolicLinearSolutionEvidence

Solves `A x = b` over `F` using GEN4C `solve_exact_linear_system` and independently
verifies `A * x0 == b` in `F`.
"""
function solve_symbolic_linear_system(
        F::RationalFunctionField{PR},
        A::AbstractMatrix,
        b::AbstractVector;
        max_steps::Int = 200_000) where {PR}
    dom = effective_coefficient_domain(F)
    E = coeff_type(dom)
    P = typeof(_rf_one_poly(F.poly_ring))
    m, n = size(A)
    A_mat = Matrix{E}(undef, m, n)
    for i in 1:m, j in 1:n
        A_mat[i, j] = coeff_coerce(dom, A[i, j])
    end
    b_vec = E[coeff_coerce(dom, b[i]) for i in 1:m]
    unks = [ScalarUnknown("x$(j)", dom; scope_id="rf_linear") for j in 1:n]
    sys = ExactLinearSystem{typeof(dom), E}(dom, A_mat, b_vec, unks, ScalarConstraint[],
        Dict{Symbol, Any}(:source => "phase3c_rational_function_field"))
    res = solve_exact_linear_system(sys; max_steps=max_steps,
        completeness_scope="generic rational function field $(dom.name)")

    # Collect pivot non-zero conditions from EliminationTrace (:scale operations invert pivots!)
    pivots = P[]
    res_dens = P[]
    if res.solution_space !== nothing
        for op in res.solution_space.elimination_trace.operations
            if op.kind == :scale
                # op.factor = inv(pivot), so pivot's numerator is op.factor.den!
                if _is_nonconstant_poly(op.factor.den) && !any(q -> q == op.factor.den, pivots)
                    push!(pivots, op.factor.den)
                end
            end
        end
        for x_i in res.solution_space.particular
            if _is_nonconstant_poly(x_i.den) && !any(q -> q == x_i.den, res_dens)
                push!(res_dens, x_i.den)
            end
        end
    end

    # Independent verification: A * x0 == b in F
    verified = false
    if res.solution_space !== nothing
        Ax = _dom_matvec(dom, A_mat, res.solution_space.particular)
        verified = _dom_vec_eq(dom, Ax, b_vec)
    end

    return SymbolicLinearSolutionEvidence{PR, P}(
        res.status, dom, res, pivots, res_dens,
        :generic_rational_function_solution, verified, res.reason)
end

# ---------------------------------------------------------------------------
# 5. Exact Symbolic Matrix Resolvent G(z) = (zI - H)⁻¹ (Reusing GEN4C!)
# ---------------------------------------------------------------------------

"""
    ResolventResult{PR, P}

Result of computing the exact symbolic Resolvent `G(z) = (zI - H)⁻¹` (or parametric
`G(z, t) = (zI - H(t))⁻¹`) over `RationalFunctionField{PR}` via generic GEN4C
linear solving, with independent symbolic left & right inverse verification.
"""
struct ResolventResult{PR, P}
    status::Symbol
    field::RationalFunctionField{PR}
    domain::RationalFunctionDomain{PR, P}
    M_matrix::Matrix{RationalFunctionElement{PR, P}}      # zI - H
    resolvent::Union{Nothing, Matrix{RationalFunctionElement{PR, P}}}   # (zI - H)⁻¹
    pivot_nonzero_conditions::Vector{P}
    left_inverse_verified::Bool
    right_inverse_verified::Bool
    reason::String
end

function _exact_rf_matmul(dom::RationalFunctionDomain{PR, P},
                          A::Matrix{RationalFunctionElement{PR, P}},
                          B::Matrix{RationalFunctionElement{PR, P}}) where {PR, P}
    m, k = size(A)
    k2, n = size(B)
    @assert k == k2
    C = Matrix{RationalFunctionElement{PR, P}}(undef, m, n)
    for i in 1:m, j in 1:n
        acc = coeff_zero(dom)
        for r in 1:k
            acc = coeff_add(dom, acc, coeff_mul(dom, A[i, r], B[r, j]))
        end
        C[i, j] = acc
    end
    return C
end

function _exact_rf_identity(dom::RationalFunctionDomain{PR, P}, n::Int) where {PR, P}
    I_n = Matrix{RationalFunctionElement{PR, P}}(undef, n, n)
    for i in 1:n, j in 1:n
        I_n[i, j] = (i == j) ? coeff_one(dom) : coeff_zero(dom)
    end
    return I_n
end

"""
    compute_resolvent(H::AbstractMatrix, base_domain::D; var=:z, max_steps=200_000) -> ResolventResult

Computes the exact symbolic Resolvent `G(z) = (zI - H)⁻¹` over `K(z)` by solving
`(zI - H) * G[:, j] = e_j` for each column `j = 1..n` using GEN4C `solve_exact_linear_system`.
Independently verifies BOTH `(zI - H) * G(z) == I` AND `G(z) * (zI - H) == I` in `K(z)`.
"""
function compute_resolvent(
        H::AbstractMatrix,
        base_domain::D;
        var::Symbol = :z,
        max_steps::Int = 200_000) where {D<:CoefficientDomain}
    n, m = size(H)
    n == m || throw(DimensionMismatch("Resolvent requires a square matrix H, got ($(n)×$(m))."))
    P_ring = univariate_polynomial_ring(base_domain, var)
    F = fraction_field(P_ring; normalize_with_gcd=true)
    dom = effective_coefficient_domain(F)
    z = generator(P_ring, var)
    E = coeff_type(dom)
    P_type = typeof(z)

    M = Matrix{E}(undef, n, n)
    for i in 1:n, j in 1:n
        h_ij = poly_const(P_ring, _coerce_poly_coeff(base_domain, H[i, j]))
        entry = (i == j) ? poly_sub(z, h_ij) : poly_neg(h_ij)
        M[i, j] = rational_function(F, entry)
    end
    return _solve_matrix_inverse_over_rf(F, dom, M; max_steps=max_steps)
end

"""
    compute_parametric_resolvent(F::RationalFunctionField, M_matrix::AbstractMatrix; max_steps=200_000) -> ResolventResult

Computes the exact symbolic inverse `M⁻¹` over an arbitrary (univariate or multivariate)
`RationalFunctionField` `F` (e.g. `G(z, t) = (zI - H(t))⁻¹` over `ℚ(z, t)`) via GEN4C
`solve_exact_linear_system`, independently verifying BOTH `M * G == I` and `G * M == I`.
"""
function compute_parametric_resolvent(
        F::RationalFunctionField{PR},
        M_matrix::AbstractMatrix;
        max_steps::Int = 200_000) where {PR}
    n, m = size(M_matrix)
    n == m || throw(DimensionMismatch("Matrix must be square, got ($(n)×$(m))."))
    dom = effective_coefficient_domain(F)
    E = coeff_type(dom)
    M = Matrix{E}(undef, n, n)
    for i in 1:n, j in 1:n
        M[i, j] = coeff_coerce(dom, M_matrix[i, j])
    end
    return _solve_matrix_inverse_over_rf(F, dom, M; max_steps=max_steps)
end

function _solve_matrix_inverse_over_rf(
        F::RationalFunctionField{PR},
        dom::RationalFunctionDomain{PR, P},
        M::Matrix{RationalFunctionElement{PR, P}};
        max_steps::Int = 200_000)::ResolventResult{PR, P} where {PR, P}
    n = size(M, 1)
    E = RationalFunctionElement{PR, P}
    G = Matrix{E}(undef, n, n)
    all_pivots = P[]

    for col in 1:n
        e_col = E[(i == col ? coeff_one(dom) : coeff_zero(dom)) for i in 1:n]
        sol_ev = solve_symbolic_linear_system(F, M, e_col; max_steps=max_steps)
        if sol_ev.status != :UNIQUE_SOLUTION || sol_ev.solve_result.solution_space === nothing
            return ResolventResult{PR, P}(
                sol_ev.status, F, dom, M, nothing, all_pivots, false, false,
                "Failed to solve column $(col) of Resolvent: $(sol_ev.reason)")
        end
        for pv in sol_ev.pivot_nonzero_conditions
            if !any(q -> q == pv, all_pivots)
                push!(all_pivots, pv)
            end
        end
        x_col = sol_ev.solve_result.solution_space.particular
        for i in 1:n
            G[i, col] = x_col[i]
        end
    end

    # Independent symbolic verification: M * G == I and G * M == I in F
    I_n = _exact_rf_identity(dom, n)
    MG = _exact_rf_matmul(dom, M, G)
    GM = _exact_rf_matmul(dom, G, M)
    right_ok = _dom_mat_eq(dom, MG, I_n)
    left_ok = _dom_mat_eq(dom, GM, I_n)
    st = (left_ok && right_ok) ? :VERIFIED : :VERIFICATION_FAILED
    return ResolventResult{PR, P}(
        st, F, dom, M, G, all_pivots, left_ok, right_ok,
        (left_ok && right_ok) ?
            "Exact symbolic Resolvent G = M⁻¹ computed via GEN4C and independently verified (M*G == I and G*M == I in $(F.name))." :
            "Resolvent inverse verification failed.")
end

"""
    verify_resolvent(res::ResolventResult) -> NamedTuple

Independent verifier for a `ResolventResult` (re-checks `M * G == I` and `G * M == I`
symbolically in `res.field`, without trusting `res.status`).
"""
function verify_resolvent(res::ResolventResult)
    if res.resolvent === nothing
        return (verified = false, left_ok = false, right_ok = false,
                reason = "Resolvent matrix is nothing (status=$(res.status)).")
    end
    dom = res.domain
    n = size(res.M_matrix, 1)
    I_n = _exact_rf_identity(dom, n)
    right_ok = _dom_mat_eq(dom, _exact_rf_matmul(dom, res.M_matrix, res.resolvent), I_n)
    left_ok = _dom_mat_eq(dom, _exact_rf_matmul(dom, res.resolvent, res.M_matrix), I_n)
    return (verified = (left_ok && right_ok), left_ok = left_ok, right_ok = right_ok,
            reason = (left_ok && right_ok) ? "Independently verified M*G = I and G*M = I in $(res.field.name)." :
                                             "Symbolic Resolvent verification failed.")
end
