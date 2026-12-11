# JMC-GEN4D: Inner Products, Gram Matrices, G-Adjoints & Matrix Property Inspection.
#
# Mathematical contracts:
# - Strictly distinguishes transpose (Aᵀ) from conjugate transpose / adjoint (A†).
# - Distinguishes standard orthonormal inner product (G = I) from non-orthogonal
#   Gram matrices (⟨x, y⟩_G = x† G y) with G-adjoint A^{†_G} = G⁻¹ A† G and
#   G-self-adjoint condition A† G = G A.
# - Distinguishes exact algebraic property checks (exact_check=true) from numerical
#   tolerance checks (exact_check=false, tol=...); NEVER reports approximate
#   floating-point symmetry as exact mathematical symmetry.
# - Exact positive definiteness over RationalDomain uses Sylvester's criterion
#   (all leading principal minors strictly > 0) via exact Gaussian elimination.

# ---------------------------------------------------------------------------
# 1. Exact Determinant & Trace over Field CoefficientDomain
# ---------------------------------------------------------------------------

"""
    exact_trace(d::D, A::Matrix{C}) -> C

Computes the exact trace of a square matrix `A` over `d`.
"""
function exact_trace(d::D, A::Matrix{C})::C where {D<:CoefficientDomain, C}
    n, m = size(A)
    n == m || throw(DimensionMismatch("Trace requires a square matrix, got ($(n)×$(m))"))
    acc = coeff_zero(d)
    for i in 1:n
        acc = coeff_add(d, acc, A[i, i])
    end
    return acc
end

"""
    exact_determinant(d::D, A::Matrix{C}) -> C

Computes the exact determinant of a square matrix `A` over a field `d` via
exact Gaussian elimination with pivoting. Supports `n == 0` (det = 1).
"""
function exact_determinant(d::D, A::Matrix{C})::C where {D<:CoefficientDomain, C}
    n, m = size(A)
    n == m || throw(DimensionMismatch("Determinant requires a square matrix, got ($(n)×$(m))"))
    coeff_is_field(d) || throw(ArgumentError("exact_determinant requires a field, got $(coeff_domain_name(d))"))
    n == 0 && return coeff_one(d)
    M = copy(A)
    det_val = coeff_one(d)
    swaps = 0
    for k in 1:n
        piv = 0
        for i in k:n
            if !coeff_iszero(d, M[i, k])
                piv = i
                break
            end
        end
        if piv == 0
            return coeff_zero(d)
        end
        if piv != k
            for j in k:n
                M[k, j], M[piv, j] = M[piv, j], M[k, j]
            end
            swaps += 1
        end
        pv = M[k, k]
        det_val = coeff_mul(d, det_val, pv)
        pv_inv = coeff_inv(d, pv)
        for i in (k+1):n
            if !coeff_iszero(d, M[i, k])
                factor = coeff_mul(d, M[i, k], pv_inv)
                for j in (k+1):n
                    M[i, j] = coeff_sub(d, M[i, j], coeff_mul(d, factor, M[k, j]))
                end
                M[i, k] = coeff_zero(d)
            end
        end
    end
    return isodd(swaps) ? coeff_neg(d, det_val) : det_val
end

# ---------------------------------------------------------------------------
# 2. Inner Product / Gram Matrix Realization
# ---------------------------------------------------------------------------

struct InnerProductRealization
    space_id::String
    dimension::Int
    gram::Matrix
    is_exact::Bool
    is_hermitian::Bool
    is_positive_definite::Bool
    is_orthonormal::Bool
    verification_method::Symbol     # :exact_sylvester, :numerical_cholesky, :rejected
    tolerance::Float64
    reason::String
end

"""
    inner_product_realization(space_id::String, G::AbstractMatrix; domain=nothing, tol=1e-12) -> InnerProductRealization

Validates a Gram matrix `G` for an inner product `⟨x, y⟩_G = x† G y` on `space_id`:
- Checks squareness and Hermitian condition (`G == G†` exact or within `tol`).
- Checks positive definiteness:
  - For exact `RationalDomain`: Sylvester's criterion (all leading principal minors > 0).
  - For numeric (`Float64` / `ComplexF64`): Cholesky factorization (`LinearAlgebra.isposdef`).
- Rejects non-Hermitian or non-positive-definite Gram matrices cleanly.
"""
function inner_product_realization(
        space_id::String,
        G::AbstractMatrix;
        domain::Union{Nothing, CoefficientDomain} = nothing,
        tol::Float64 = 1e-12)::InnerProductRealization
    n, m = size(G)
    if n != m
        return InnerProductRealization(space_id, n, Matrix(G), domain !== nothing,
            false, false, false, :rejected, tol, "Gram matrix must be square, got ($(n)×$(m)).")
    end

    if domain isa RationalDomain
        G_ex = Matrix{Rational{BigInt}}([coeff_coerce(domain, G[i, j]) for i in 1:n, j in 1:n])
        is_herm = (G_ex == Matrix{Rational{BigInt}}(transpose(G_ex)))
        if !is_herm
            return InnerProductRealization(space_id, n, G_ex, true, false, false, false,
                :rejected, 0.0, "Exact rational Gram matrix is not symmetric/Hermitian.")
        end
        # Sylvester's criterion: all leading principal minors strictly > 0
        posdef = true
        for k in 1:n
            minor = exact_determinant(domain, G_ex[1:k, 1:k])
            if minor <= 0
                posdef = false
                break
            end
        end
        is_ortho = posdef && (G_ex == _exact_identity_matrix(domain, n))
        method = posdef ? :exact_sylvester : :rejected
        reason = posdef ?
            "Exact rational Gram matrix verified symmetric and positive definite via Sylvester's criterion." :
            "Exact rational Gram matrix failed Sylvester's criterion (not positive definite)."
        return InnerProductRealization(space_id, n, G_ex, true, true, posdef, is_ortho, method, 0.0, reason)
    else
        G_num = Matrix(G)
        herm_err = n == 0 ? 0.0 : norm(G_num - adjoint(G_num))
        is_herm = herm_err <= tol
        if !is_herm
            return InnerProductRealization(space_id, n, G_num, false, false, false, false,
                :rejected, tol, "Numerical Gram matrix is not Hermitian (||G - G†|| = $(herm_err) > $(tol)).")
        end
        posdef = n == 0 ? true : isposdef(Hermitian(0.5 * (G_num + adjoint(G_num))))
        is_ortho = posdef && (n == 0 ? true : norm(G_num - Matrix(I, n, n)) <= tol)
        method = posdef ? :numerical_cholesky : :rejected
        reason = posdef ?
            "Numerical Gram matrix checked Hermitian (err=$(herm_err)) and positive definite via Cholesky (NOT a formal theorem)." :
            "Numerical Gram matrix is not positive definite (Cholesky failed)."
        return InnerProductRealization(space_id, n, G_num, false, true, posdef, is_ortho, method, tol, reason)
    end
end

# ---------------------------------------------------------------------------
# 3. Matrix Property Inspection (Exact vs Numerical, Transpose vs Adjoint)
# ---------------------------------------------------------------------------

struct MatrixPropertyReport
    dimensions::Tuple{Int, Int}
    exact_check::Bool
    tolerance::Float64
    is_square::Bool
    is_symmetric::Bool              # A == transpose(A)
    is_hermitian::Bool              # A == adjoint(A)
    is_g_self_adjoint::Union{Nothing, Bool}  # A† G == G A (when gram provided)
    is_normal::Bool                 # A† A == A A†
    is_orthogonal::Bool             # Aᵀ A == I && A Aᵀ == I
    is_unitary::Bool                # A† A == I && A A† == I
    is_diagonal::Bool
    is_upper_triangular::Bool
    is_lower_triangular::Bool
    is_projector::Bool              # A^2 == A
    is_nilpotent::Bool              # A^k == 0 for some 1 <= k <= n
    is_positive_definite::Union{Nothing, Bool}
    hermitian_deviation::Float64    # ||A - A†||
    notes::Vector{String}
end

"""
    inspect_matrix_properties(A::AbstractMatrix; domain=nothing, gram=nothing, tol=1e-12) -> MatrixPropertyReport

Inspects mathematical properties of `A`, strictly separating:
- Exact arithmetic checks (when `domain isa RationalDomain` or `eltype(A) <: Rational` or `Integer`)
  from numerical tolerance checks (`tol`).
- Transpose (`Aᵀ`) from conjugate transpose (`A†`).
- Standard Hermitian (`A† = A`) from G-self-adjoint (`A† G = G A`) when `gram` is provided.
"""
function inspect_matrix_properties(
        A::AbstractMatrix;
        domain::Union{Nothing, CoefficientDomain} = nothing,
        gram::Union{Nothing, InnerProductRealization} = nothing,
        tol::Float64 = 1e-12)::MatrixPropertyReport
    m, n = size(A)
    is_sq = (m == n)
    notes = String[]

    if !is_sq
        return MatrixPropertyReport((m, n), domain !== nothing, tol, false,
            false, false, nothing, false, false, false, false, false, false, false, false, nothing,
            NaN, ["Rectangular $(m)×$(n) matrix: endomorphism spectral properties do not apply."])
    end

    is_exact = (domain isa RationalDomain) || (domain isa FiniteFieldPrimeDomain) ||
               (domain === nothing && (eltype(A) <: Rational || eltype(A) <: Integer))

    if is_exact && (domain isa RationalDomain || (domain === nothing && (eltype(A) <: Rational || eltype(A) <: Integer)))
        rdom = RationalDomain()
        Ae = Matrix{Rational{BigInt}}([Rational{BigInt}(A[i, j]) for i in 1:n, j in 1:n])
        At = Matrix{Rational{BigInt}}(transpose(Ae))
        I_n = _exact_identity_matrix(rdom, n)
        Z_n = _exact_zero_matrix(rdom, n, n)

        is_sym = (Ae == At)
        is_herm = is_sym # real rational entries: A† == Aᵀ
        is_norm = (_exact_matmul(rdom, At, Ae) == _exact_matmul(rdom, Ae, At))
        is_orth = (_exact_matmul(rdom, At, Ae) == I_n)
        is_unit = is_orth
        is_diag = all(Ae[i, j] == 0 for i in 1:n, j in 1:n if i != j)
        is_utri = all(Ae[i, j] == 0 for i in 1:n, j in 1:n if i > j)
        is_ltri = all(Ae[i, j] == 0 for i in 1:n, j in 1:n if i < j)
        is_proj = (_exact_matmul(rdom, Ae, Ae) == Ae)

        is_nilp = false
        if n > 0
            P = copy(Ae)
            for _ in 1:n
                if P == Z_n
                    is_nilp = true
                    break
                end
                P = _exact_matmul(rdom, P, Ae)
            end
        end

        is_pd = if is_herm
            all(exact_determinant(rdom, Ae[1:k, 1:k]) > 0 for k in 1:n)
        else
            false
        end

        g_sa = nothing
        if gram !== nothing
            if gram.dimension != n
                push!(notes, "Gram matrix dimension $(gram.dimension) != matrix dimension $(n).")
            elseif gram.is_exact && gram.is_positive_definite
                Ge = Matrix{Rational{BigInt}}(gram.gram)
                g_sa = (_exact_matmul(rdom, At, Ge) == _exact_matmul(rdom, Ge, Ae))
                if g_sa && !is_herm
                    push!(notes, "Operator is G-self-adjoint (Aᵀ G = G A) in non-orthogonal basis, though Aᵀ ≠ A.")
                end
            else
                push!(notes, "Gram matrix is not an exact positive-definite inner product.")
            end
        end

        push!(notes, "All properties checked in exact Rational{BigInt} arithmetic (tol = 0).")
        return MatrixPropertyReport((n, n), true, 0.0, true, is_sym, is_herm, g_sa,
            is_norm, is_orth, is_unit, is_diag, is_utri, is_ltri, is_proj, is_nilp, is_pd,
            is_herm ? 0.0 : Float64(norm(Float64.(Ae) - Float64.(At))), notes)
    elseif domain isa FiniteFieldPrimeDomain
        Cf = coeff_type(domain)
        Ae = Matrix{Cf}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])
        At = Matrix{Cf}(transpose(Ae))
        I_n = _exact_identity_matrix(domain, n)
        Z_n = _exact_zero_matrix(domain, n, n)
        is_sym = (Ae == At)
        is_diag = all(Ae[i, j] == 0 for i in 1:n, j in 1:n if i != j)
        is_utri = all(Ae[i, j] == 0 for i in 1:n, j in 1:n if i > j)
        is_ltri = all(Ae[i, j] == 0 for i in 1:n, j in 1:n if i < j)
        is_proj = (_exact_matmul(domain, Ae, Ae) == Ae)
        is_nilp = false
        if n > 0
            P = copy(Ae)
            for _ in 1:n
                if P == Z_n; is_nilp = true; break; end
                P = _exact_matmul(domain, P, Ae)
            end
        end
        push!(notes, "Exact check over finite field $(coeff_domain_name(domain)); complex Hermitian/positive-definite Hilbert properties do not apply.")
        return MatrixPropertyReport((n, n), true, 0.0, true, is_sym, false, nothing,
            false, _exact_matmul(domain, At, Ae) == I_n, false, is_diag, is_utri, is_ltri,
            is_proj, is_nilp, nothing, NaN, notes)
    else
        # Numerical check (Float64 / ComplexF64 / etc.)
        An = Matrix(A)
        At = Matrix(transpose(An))
        Ah = Matrix(adjoint(An))
        I_n = Matrix(I, n, n)
        scale = max(1.0, n == 0 ? 0.0 : norm(An))

        sym_err = n == 0 ? 0.0 : norm(An - At)
        herm_err = n == 0 ? 0.0 : norm(An - Ah)
        is_sym = sym_err <= tol * scale
        is_herm = herm_err <= tol * scale
        is_norm = n == 0 ? true : norm(Ah * An - An * Ah) <= tol * scale^2
        is_orth = n == 0 ? true : (norm(At * An - I_n) <= tol * scale && norm(An * At - I_n) <= tol * scale)
        is_unit = n == 0 ? true : (norm(Ah * An - I_n) <= tol * scale && norm(An * Ah - I_n) <= tol * scale)
        is_diag = all(abs(An[i, j]) <= tol * scale for i in 1:n, j in 1:n if i != j)
        is_utri = all(abs(An[i, j]) <= tol * scale for i in 1:n, j in 1:n if i > j)
        is_ltri = all(abs(An[i, j]) <= tol * scale for i in 1:n, j in 1:n if i < j)
        is_proj = n == 0 ? true : norm(An * An - An) <= tol * scale^2

        is_nilp = false
        if n > 0
            P = copy(An)
            for _ in 1:n
                if norm(P) <= tol * scale
                    is_nilp = true
                    break
                end
                P = P * An
            end
        end

        is_pd = if is_herm && n > 0
            isposdef(Hermitian(0.5 * (An + Ah)))
        elseif is_herm && n == 0
            true
        else
            false
        end

        g_sa = nothing
        if gram !== nothing && gram.dimension == n && gram.is_positive_definite
            Gn = Matrix(gram.gram)
            g_sa = norm(Ah * Gn - Gn * An) <= tol * scale * max(1.0, norm(Gn))
        end

        push!(notes, "Numerical property check with tol=$(tol) (NOT exact mathematical proof).")
        return MatrixPropertyReport((n, n), false, tol, true, is_sym, is_herm, g_sa,
            is_norm, is_orth, is_unit, is_diag, is_utri, is_ltri, is_proj, is_nilp, is_pd,
            Float64(herm_err), notes)
    end
end
