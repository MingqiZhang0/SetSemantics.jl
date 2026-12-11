# JMC-GEN4D: Property-Driven Spectral Computation, Verification,
# Generalized Hermitian Eigenproblems & Mathematical Backflow.
#
# Mathematical contracts:
# - Strategy selection is driven strictly by verified mathematical properties
#   (Hermitian, G-self-adjoint, commuting symmetry decomposition, exact field),
#   NEVER by object/Hamiltonian names.
# - NEVER wraps an unverified non-Hermitian matrix in `Hermitian(A)` and NEVER
#   silently symmetrizes `A -> (A + A†)/2`.
# - Strictly separates exact spectral information (charpoly, minpoly, exact
#   eigenspaces, ℚ(√d) roots) from numerical floating-point approximations,
#   explicitly recording `numeric_conversion_occurred`.
# - Numerical eigenpair residuals (`||Av - λv||`) are reported as
#   `:independently_checked` / numerically residual-validated — NEVER as formal
#   proofs or strict forward error bounds for non-normal matrices.
# - Generalized eigenproblem `Av = λBv` verifies `A†=A`, `B†=B`, and `B > 0`
#   before using `Hermitian` generalized solver; rejects singular/indefinite/
#   non-Hermitian `B` with `:UNSUPPORTED`.

# ---------------------------------------------------------------------------
# 1. Eigenpair & Spectral Verification
# ---------------------------------------------------------------------------

struct EigenpairVerification
    eigenvalue::Any
    abs_residual::Float64           # ||A v - λ v||
    scaled_residual::Float64        # ||A v - λ v|| / ((||A|| + |λ|) ||v||)
    eigenvector_norm::Float64
    nonzero_eigenvector::Bool
    passed::Bool
end

struct SpectralVerificationResult
    passed::Bool
    eigenpair_checks::Vector{EigenpairVerification}
    max_abs_residual::Float64
    max_scaled_residual::Float64
    orthogonality_error::Union{Nothing, Float64}    # ||V† V - I|| (Hermitian) or ||V† B V - I|| (generalized)
    reconstruction_error::Union{Nothing, Float64}   # ||A - V Λ V†|| (Hermitian)
    eigenvector_basis_complete::Bool
    tolerance::Float64
    notes::Vector{String}
end

"""
    verify_numerical_spectrum(A_num, evals, evecs; is_hermitian=false, B_num=nothing, tol=1e-9) -> SpectralVerificationResult

Independently verifies numerical eigenpairs `(λ_i, v_i)`:
- Checks `v_i` is nonzero (`||v_i|| > tol`).
- Computes absolute residual `||A v_i - λ_i v_i||` (or `||A v_i - λ_i B v_i||` for generalized).
- Computes scaled residual `||r_i|| / ((||A|| + |λ_i| * ||B||) * ||v_i||)` (safely handling zero denominator).
- For Hermitian standard problems: checks `||V† V - I||` and `||A - V Λ V†||`.
- For Hermitian-definite generalized problems: checks `||V† B V - I||`.
- Checks whether `V` has full numerical rank (detects defective matrices!).
"""
function verify_numerical_spectrum(
        A_num::AbstractMatrix,
        evals::AbstractVector,
        evecs::Union{Nothing, AbstractMatrix};
        is_hermitian::Bool = false,
        B_num::Union{Nothing, AbstractMatrix} = nothing,
        tol::Float64 = 1e-9)::SpectralVerificationResult
    n = size(A_num, 1)
    normA = n == 0 ? 0.0 : Float64(norm(A_num))
    normB = B_num === nothing ? 1.0 : Float64(norm(B_num))
    checks = EigenpairVerification[]
    max_abs = 0.0
    max_scaled = 0.0
    notes = String[]

    if evecs === nothing || n == 0
        return SpectralVerificationResult(true, checks, 0.0, 0.0, nothing, nothing, true, tol,
            [n == 0 ? "0×0 trivial spectrum." : "Eigenvectors not requested."])
    end

    for i in eachindex(evals)
        λ = evals[i]
        v = evecs[:, i]
        vn = Float64(norm(v))
        nz = vn > tol
        r = B_num === nothing ? (A_num * v - λ * v) : (A_num * v - λ * (B_num * v))
        abs_r = Float64(norm(r))
        denom = (normA + abs(λ) * normB) * vn
        scaled_r = denom > 0.0 ? abs_r / denom : abs_r
        ok = nz && (scaled_r <= tol || abs_r <= tol)
        max_abs = max(max_abs, abs_r)
        max_scaled = max(max_scaled, scaled_r)
        push!(checks, EigenpairVerification(λ, abs_r, scaled_r, vn, nz, ok))
    end

    ortho_err = nothing
    recon_err = nothing
    basis_complete = true

    if n > 0
        # Check numerical rank of V to detect defective matrices
        sv = svdvals(Matrix(evecs))
        if isempty(sv) || sv[end] <= tol * max(1.0, sv[1])
            basis_complete = false
            push!(notes, "Eigenvector matrix V is numerically rank-deficient (σ_min/σ_max = $(sv[end]/max(1e-30, sv[1]))); matrix may be defective / non-diagonalizable.")
        end

        if is_hermitian && B_num === nothing
            I_n = Matrix(I, n, n)
            ortho_err = Float64(norm(adjoint(evecs) * evecs - I_n))
            recon_err = Float64(norm(A_num - evecs * Diagonal(evals) * adjoint(evecs)))
            if ortho_err > tol * max(1.0, Float64(n))
                push!(notes, "Orthogonality error ||V†V - I|| = $(ortho_err) exceeds tolerance.")
            end
            if recon_err > tol * max(1.0, normA)
                push!(notes, "Reconstruction error ||A - VΛV†|| = $(recon_err) exceeds tolerance.")
            end
        elseif is_hermitian && B_num !== nothing
            I_n = Matrix(I, n, n)
            ortho_err = Float64(norm(adjoint(evecs) * B_num * evecs - I_n))
            if ortho_err > tol * max(1.0, normB)
                push!(notes, "B-orthonormality error ||V†BV - I|| = $(ortho_err) exceeds tolerance.")
            end
        end
    end

    all_pairs_ok = all(c -> c.passed, checks)
    ortho_ok = ortho_err === nothing || ortho_err <= tol * max(1.0, normB, Float64(n))
    recon_ok = recon_err === nothing || recon_err <= tol * max(1.0, normA)
    passed = all_pairs_ok && ortho_ok && recon_ok

    push!(notes, "Numerical residual validation only (tol=$(tol)); NOT a formal proof or strict forward error bound for non-normal matrices.")
    return SpectralVerificationResult(passed, checks, max_abs, max_scaled, ortho_err, recon_err, basis_complete, tol, notes)
end

# ---------------------------------------------------------------------------
# 2. Spectral Result & Property-Driven Computation
# ---------------------------------------------------------------------------

struct SpectralResult
    status::Symbol                  # :NUMERICALLY_VERIFIED, :EXACT_COMPLETE, :DEFECTIVE_NOT_DIAGONALIZABLE, :UNSUPPORTED, :INVALID_INPUT
    strategy_name::String
    rejected_strategies::Vector{Pair{String, String}}
    property_report::Union{Nothing, MatrixPropertyReport}
    charpoly::Union{Nothing, CharacteristicPolyResult}
    minpoly::Union{Nothing, MinimalPolyResult}
    exact_rational_eigenvalues::Vector{Tuple{Rational{BigInt}, Int}}
    exact_eigenspaces::Dict{Any, ExactEigenspaceResult}
    numeric_eigenvalues::Union{Nothing, Vector}
    numeric_eigenvectors::Union{Nothing, Matrix}
    numeric_conversion_occurred::Bool
    numeric_precision::String
    symmetry_labels::Vector{String}
    verification::Union{Nothing, SpectralVerificationResult}
    explanation::String
    evidence::ComputationalEvidence
end

function _to_numeric_matrix(A::AbstractMatrix)
    if eltype(A) <: Rational || eltype(A) <: Integer
        return Float64.(A), true, "Float64 (converted from exact $(eltype(A)))"
    elseif eltype(A) <: Complex{<:Rational} || eltype(A) <: Complex{<:Integer}
        return ComplexF64.(A), true, "ComplexF64 (converted from exact $(eltype(A)))"
    else
        return Matrix(A), false, string(eltype(A))
    end
end

"""
    compute_spectrum(A::AbstractMatrix; domain=nothing, gram=nothing, symmetry=nothing, exact_info=true, eigenvectors=true, tol=1e-9) -> SpectralResult

Property-driven spectral computation:
1. Inspects mathematical properties (`inspect_matrix_properties`).
2. Computes exact characteristic & minimal polynomials (and exact rational eigenspaces)
   when `exact_info=true` and `domain` is an exact field (`RationalDomain` or `FiniteFieldPrimeDomain`).
3. Selects numerical spectral strategy strictly from verified properties:
   - `InvariantSubspaceBlockSpectrum` when `symmetry` yields a complete block decomposition.
   - `GeneralizedHermitianSpectrum` when a non-orthonormal positive-definite `gram` is provided
     and `A` is verified G-self-adjoint (`A†G = G A`).
   - `HermitianSpectrum` ONLY when `props.is_hermitian` is verified.
   - `GeneralMatrixSpectrum` otherwise (detecting defective matrices).
"""
function compute_spectrum(
        A::AbstractMatrix;
        domain::Union{Nothing, CoefficientDomain} = nothing,
        gram::Union{Nothing, InnerProductRealization} = nothing,
        symmetry::Union{Nothing, AbstractMatrix} = nothing,
        exact_info::Bool = true,
        eigenvectors::Bool = true,
        tol::Float64 = 1e-9)::SpectralResult
    m, n = size(A)
    if m != n
        ev = ComputationalEvidence(:executed; limitations=["Rectangular $(m)×$(n) matrix is not an endomorphism."])
        return SpectralResult(:INVALID_INPUT, "EndomorphismGuard", Pair{String, String}[],
            nothing, nothing, nothing, Tuple{Rational{BigInt}, Int}[], Dict{Any, ExactEigenspaceResult}(),
            nothing, nothing, false, "", String[], nothing,
            "Spectrum requires a square endomorphism, got $(m)×$(n).", ev)
    end

    props = inspect_matrix_properties(A; domain=domain, gram=gram, tol=tol)
    rejected = Pair{String, String}[]

    # Exact polynomial analysis when domain is an exact field
    cp_res = nothing
    mp_res = nothing
    rat_roots = Tuple{Rational{BigInt}, Int}[]
    ex_spaces = Dict{Any, ExactEigenspaceResult}()
    is_exact_defective = false

    if exact_info && domain !== nothing && coeff_is_field(domain)
        cp_res = characteristic_polynomial(A, domain)
        mp_res = minimal_polynomial(A, domain; charpoly=(cp_res.status == :SUCCESS ? cp_res.polynomial : nothing))
        if domain isa RationalDomain && cp_res.status == :SUCCESS
            rat_roots = rational_roots(cp_res.polynomial)
            for (r, amult) in rat_roots
                es = exact_eigenspace(A, r, domain)
                ex_spaces[r] = es
                if es.geometric_multiplicity < amult
                    is_exact_defective = true
                end
            end
        end
    end

    # Finite field: exact polynomial only (no Float64 numerical spectrum!)
    if domain isa FiniteFieldPrimeDomain
        ev = ComputationalEvidence(:independently_checked;
            limitations=["Finite field $(coeff_domain_name(domain)): exact polynomial spectrum only; real/complex numerical eigensolver does not apply."])
        return SpectralResult(:EXACT_COMPLETE, "ExactPolynomialSpectrum",
            ["HermitianSpectrum" => "Finite field does not support complex Hilbert Hermitian spectrum."],
            props, cp_res, mp_res, rat_roots, ex_spaces,
            nothing, nothing, false, "Exact $(coeff_domain_name(domain))", String[], nothing,
            "Computed exact characteristic and minimal polynomials over $(coeff_domain_name(domain)).", ev)
    end

    # Zero-dimensional space
    if n == 0
        ev = ComputationalEvidence(:exact_computational; limitations=["0-dimensional trivial endomorphism."])
        return SpectralResult(:EXACT_COMPLETE, "ZeroDimSpectrum", rejected,
            props, cp_res, mp_res, rat_roots, ex_spaces,
            Float64[], Matrix{Float64}(undef, 0, 0), false, "Exact(n=0)", String[],
            verify_numerical_spectrum(Matrix{Float64}(undef, 0, 0), Float64[], Matrix{Float64}(undef, 0, 0)),
            "0-dimensional endomorphism has empty spectrum and characteristic polynomial 1.", ev)
    end

    # Strategy 1: Symmetry Block Decomposition
    if symmetry !== nothing && domain !== nothing && coeff_is_field(domain)
        sdec = symmetry_invariant_decomposition(A, symmetry, domain)
        if sdec.status == :COMPLETE_BLOCK_DECOMPOSITION && sdec.verified
            all_evals = ComplexF64[]
            all_evecs_cols = Vector{Vector{ComplexF64}}()
            sym_labels = String[]
            P_num, _, _ = _to_numeric_matrix(sdec.transform_P)
            col_offset = 0
            for (b_idx, blk) in enumerate(sdec.blocks)
                k = size(blk, 1)
                sub_res = compute_spectrum(blk; domain=domain, exact_info=false, eigenvectors=eigenvectors, tol=tol)
                for j in 1:k
                    push!(all_evals, ComplexF64(sub_res.numeric_eigenvalues[j]))
                    push!(sym_labels, sdec.subspaces[b_idx].label)
                    if eigenvectors && sub_res.numeric_eigenvectors !== nothing
                        v_blk = zeros(ComplexF64, n)
                        v_blk[(col_offset + 1):(col_offset + k)] = ComplexF64.(sub_res.numeric_eigenvectors[:, j])
                        v_orig = P_num * v_blk
                        vn = norm(v_orig)
                        push!(all_evecs_cols, vn > 0 ? v_orig / vn : v_orig)
                    end
                end
                col_offset += k
            end
            V_mat = eigenvectors ? hcat(all_evecs_cols...) : nothing
            A_num, conv, prec = _to_numeric_matrix(A)
            ver = verify_numerical_spectrum(A_num, all_evals, V_mat; is_hermitian=false, tol=tol)
            ev = ComputationalEvidence(:independently_checked;
                dependencies=["verified_symmetry_block_decomposition"],
                limitations=["Block spectrum computed numerically per symmetry sector; Layer 4 evidence."])
            return SpectralResult(:NUMERICALLY_VERIFIED, "InvariantSubspaceBlockSpectrum", rejected,
                props, cp_res, mp_res, rat_roots, ex_spaces,
                all_evals, V_mat, conv, prec, sym_labels, ver,
                "Complete symmetry decomposition into $(length(sdec.blocks)) blocks; block spectra merged and lifted to original basis.", ev)
        else
            push!(rejected, "InvariantSubspaceBlockSpectrum" => sdec.reason)
        end
    else
        push!(rejected, "InvariantSubspaceBlockSpectrum" => "No commuting symmetry operator supplied.")
    end

    # Strategy 2: Non-orthogonal Gram matrix (G-self-adjoint -> Generalized Hermitian (G*A, G))
    if gram !== nothing && !gram.is_orthonormal
        if !gram.is_positive_definite
            ev = ComputationalEvidence(:executed; limitations=["Provided Gram matrix is not positive definite."])
            return SpectralResult(:UNSUPPORTED, "GramGuard", rejected, props, cp_res, mp_res,
                rat_roots, ex_spaces, nothing, nothing, false, "", String[], nothing,
                "Refused: Gram matrix is not a valid positive-definite inner product.", ev)
        end
        if props.is_g_self_adjoint == true
            G_num, _, _ = _to_numeric_matrix(gram.gram)
            A_num, conv, prec = _to_numeric_matrix(A)
            GA_num = G_num * A_num
            gres = solve_generalized_eigenproblem(GA_num, G_num; tol=tol)
            push!(rejected, "HermitianSpectrum" => "Non-orthogonal basis (G ≠ I): A is G-self-adjoint, not Euclidean Hermitian; used GeneralizedHermitianSpectrum on (GA, G).")
            ev = ComputationalEvidence(:independently_checked;
                dependencies=["verified_g_self_adjoint", "positive_definite_gram"],
                limitations=["Solved via generalized Hermitian problem G*A*v = λ*G*v without falsifying Hermitian(A)."])
            return SpectralResult(gres.status, "GeneralizedHermitianSpectrum(G-self-adjoint)", rejected,
                props, cp_res, mp_res, rat_roots, ex_spaces,
                gres.eigenvalues, gres.eigenvectors, conv, prec, String[], gres.verification,
                "Operator is G-self-adjoint in non-orthogonal basis; solved via generalized Hermitian eigenproblem (G*A, G).", ev)
        end
    end

    A_num, conv, prec = _to_numeric_matrix(A)

    # Strategy 3: Hermitian Spectrum (ONLY when verified Hermitian!)
    if props.is_hermitian
        F = eigen(Hermitian(A_num))
        evals = F.values
        evecs = eigenvectors ? Matrix(F.vectors) : nothing
        ver = verify_numerical_spectrum(A_num, evals, evecs; is_hermitian=true, tol=tol)
        st = ver.passed ? :NUMERICALLY_VERIFIED : :INVALID_INPUT
        ev = ComputationalEvidence(:independently_checked;
            dependencies=[props.exact_check ? "exact_hermitian_verified" : "numerical_hermitian_verified"],
            limitations=["Numerical Hermitian spectrum ($(prec)); residual-checked, NOT a formal proof."])
        return SpectralResult(st, "HermitianSpectrum", rejected,
            props, cp_res, mp_res, rat_roots, ex_spaces,
            evals, evecs, conv, prec, String[], ver,
            "Verified Hermitian matrix; selected HermitianSpectrum and verified eigenpairs, orthogonality, and reconstruction.", ev)
    else
        push!(rejected, "HermitianSpectrum" => "Matrix is NOT Hermitian (||A - A†|| = $(props.hermitian_deviation)); refused to wrap in Hermitian(A).")
    end

    # Strategy 4: General Matrix Spectrum
    F = eigen(A_num)
    evals = F.values
    evecs = eigenvectors ? Matrix(F.vectors) : nothing
    ver = verify_numerical_spectrum(A_num, evals, evecs; is_hermitian=false, tol=tol)
    defective = is_exact_defective || !ver.eigenvector_basis_complete
    st = defective ? :DEFECTIVE_NOT_DIAGONALIZABLE : (ver.passed ? :NUMERICALLY_VERIFIED : :INVALID_INPUT)
    ev = ComputationalEvidence(:independently_checked;
        limitations=[
            "General non-Hermitian numerical spectrum ($(prec)); residuals do NOT imply strict forward error bounds.",
            defective ? "Matrix is defective (incomplete eigenvector basis)." : "Eigenvector basis numerically full-rank."
        ])
    return SpectralResult(st, "GeneralMatrixSpectrum", rejected,
        props, cp_res, mp_res, rat_roots, ex_spaces,
        evals, evecs, conv, prec, String[], ver,
        defective ?
            "GeneralMatrixSpectrum detected a defective / non-diagonalizable matrix (incomplete eigenvector basis)." :
            "Selected GeneralMatrixSpectrum for non-Hermitian matrix; eigenpair residuals verified.", ev)
end

"""
    compute_spectrum(real::MatrixRealization; gram=nothing, symmetry=nothing, exact_info=true, eigenvectors=true, tol=1e-9) -> SpectralResult

Computes the spectrum of a `MatrixRealization` (first verifying `:CLOSED` and endomorphism
contract, and converting to `:column_coordinate` convention).
"""
function compute_spectrum(
        real::MatrixRealization{D, C};
        gram::Union{Nothing, InnerProductRealization} = nothing,
        symmetry::Union{Nothing, AbstractMatrix} = nothing,
        exact_info::Bool = true,
        eigenvectors::Bool = true,
        tol::Float64 = 1e-9)::SpectralResult where {D, C}
    if real.status != :CLOSED
        ev = ComputationalEvidence(:executed; limitations=[real.reason])
        return SpectralResult(:INVALID_INPUT, "RealizationGuard", Pair{String, String}[],
            nothing, nothing, nothing, Tuple{Rational{BigInt}, Int}[], Dict{Any, ExactEigenspaceResult}(),
            nothing, nothing, false, "", String[], nothing,
            "Cannot compute spectrum: MatrixRealization status is :$(real.status) ($(real.reason)).", ev)
    end
    if !is_endomorphism(real.operator)
        ev = ComputationalEvidence(:executed; limitations=["Domain '$(real.domain_space.space_id)' != codomain '$(real.codomain_space.space_id)'."])
        return SpectralResult(:INVALID_INPUT, "EndomorphismGuard", Pair{String, String}[],
            nothing, nothing, nothing, Tuple{Rational{BigInt}, Int}[], Dict{Any, ExactEigenspaceResult}(),
            nothing, nothing, false, "", String[], nothing,
            "Cannot compute spectrum of non-endomorphism from '$(real.domain_space.space_id)' to '$(real.codomain_space.space_id)'.", ev)
    end
    A_col = to_column_convention(real).matrix
    return compute_spectrum(A_col; domain=real.domain_space.domain, gram=gram, symmetry=symmetry,
        exact_info=exact_info, eigenvectors=eigenvectors, tol=tol)
end

# ---------------------------------------------------------------------------
# 3. Generalized Hermitian-Definite Eigenproblem (A v = λ B v)
# ---------------------------------------------------------------------------

struct GeneralizedSpectrumResult
    status::Symbol                  # :NUMERICALLY_VERIFIED, :UNSUPPORTED, :INVALID_INPUT
    strategy_name::String
    eigenvalues::Union{Nothing, Vector}
    eigenvectors::Union{Nothing, Matrix}
    verification::Union{Nothing, SpectralVerificationResult}
    reason::String
    evidence::ComputationalEvidence
end

"""
    solve_generalized_eigenproblem(A, B; domain=nothing, tol=1e-9) -> GeneralizedSpectrumResult

Solves the Hermitian-definite generalized eigenproblem `A v = λ B v`:
- Verifies `A` and `B` are square of the same dimension.
- Verifies `A` is Hermitian, `B` is Hermitian, and `B` is strictly positive definite.
- Rejects non-Hermitian, indefinite, or singular `B` with `:UNSUPPORTED` (NEVER blindly
  computes `B⁻¹ A` or calls `Hermitian` on non-Hermitian inputs!).
- Independently verifies `||A v_i - λ_i B v_i||` and `||V† B V - I||`.
"""
function solve_generalized_eigenproblem(
        A::AbstractMatrix,
        B::AbstractMatrix;
        domain::Union{Nothing, CoefficientDomain} = nothing,
        tol::Float64 = 1e-9)::GeneralizedSpectrumResult
    if size(A) != size(B) || size(A, 1) != size(A, 2)
        ev = ComputationalEvidence(:executed; limitations=["Dimension mismatch or non-square matrices."])
        return GeneralizedSpectrumResult(:INVALID_INPUT, "GeneralizedGuard", nothing, nothing, nothing,
            "Expected square matrices of equal size, got A=$(size(A)), B=$(size(B)).", ev)
    end
    propsA = inspect_matrix_properties(A; domain=domain, tol=tol)
    propsB = inspect_matrix_properties(B; domain=domain, tol=tol)

    if !propsA.is_hermitian
        ev = ComputationalEvidence(:executed; limitations=["A is not Hermitian."])
        return GeneralizedSpectrumResult(:UNSUPPORTED, "GeneralizedHermitianGuard", nothing, nothing, nothing,
            "Refused: A is not Hermitian (||A - A†|| = $(propsA.hermitian_deviation)).", ev)
    end
    if !propsB.is_hermitian
        ev = ComputationalEvidence(:executed; limitations=["B is not Hermitian."])
        return GeneralizedSpectrumResult(:UNSUPPORTED, "GeneralizedHermitianGuard", nothing, nothing, nothing,
            "Refused: B is not Hermitian (||B - B†|| = $(propsB.hermitian_deviation)).", ev)
    end
    if propsB.is_positive_definite != true
        ev = ComputationalEvidence(:executed; limitations=["B is not strictly positive definite (may be singular or indefinite)."])
        return GeneralizedSpectrumResult(:UNSUPPORTED, "GeneralizedHermitianGuard", nothing, nothing, nothing,
            "Refused: B is not positive definite (singular or indefinite pencil is outside the Hermitian-definite contract).", ev)
    end

    A_num, _, prec = _to_numeric_matrix(A)
    B_num, _, _ = _to_numeric_matrix(B)
    F = eigen(Hermitian(A_num), Hermitian(B_num))
    evals = F.values
    evecs = Matrix(F.vectors)
    ver = verify_numerical_spectrum(A_num, evals, evecs; is_hermitian=true, B_num=B_num, tol=tol)
    st = ver.passed ? :NUMERICALLY_VERIFIED : :INVALID_INPUT
    ev = ComputationalEvidence(:independently_checked;
        dependencies=["hermitian_A", "hermitian_positive_definite_B"],
        limitations=["Numerical generalized Hermitian spectrum ($(prec)); residual and B-orthonormality verified."])
    return GeneralizedSpectrumResult(st, "GeneralizedHermitianSpectrum", evals, evecs, ver,
        "Solved Hermitian-definite generalized eigenproblem A v = λ B v; residuals and V†BV ≈ I verified.", ev)
end

# ---------------------------------------------------------------------------
# 4. Mathematical Backflow: Reconstruct Eigen-Operator in Original Algebra
# ---------------------------------------------------------------------------

"""
    reconstruct_eigenoperator(real::MatrixRealization{D, C}, eigvec::AbstractVector)

Reconstructs the mathematical element `Σ_i eigvec[i] * basis[i]` in `real.domain_space`
from an exact coordinate eigenvector `eigvec`, so spectral results can immediately
re-enter algebraic computation (e.g. computing `L(v)` and verifying `L(v) == λ * v`).
"""
function reconstruct_eigenoperator(real::MatrixRealization{D, C}, eigvec::AbstractVector) where {D, C}
    return reconstruct_element(real.domain_space, eigvec)
end
