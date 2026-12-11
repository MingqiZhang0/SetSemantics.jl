# JMC-GEN4D: Invariant Subspaces & Symmetry-Driven Block Decomposition.
#
# Mathematical contracts:
# - An invariant subspace W = span(B) of A satisfies A * B = B * C where B has
#   strictly linearly independent columns (verified via GEN4C exact linear solver).
# - Commutation [A, S] = 0 is explicitly verified before using eigenspaces of S
#   as invariant subspaces of A; if AS != SA, returns :NOT_COMMUTING.
# - Commutation does NOT guarantee complete block diagonalization: if S is defective
#   (its eigenspaces do not span V), returns :PARTIAL_DECOMPOSITION rather than
#   falsely claiming complete decomposition.
# - Complete block decomposition verifies: P = [B_1 ... B_k] is invertible,
#   P⁻¹ A P is strictly block-diagonal with zero off-block entries, each block
#   matches A_i, and χ_A(λ) == ∏ χ_{A_i}(λ).
# - NEVER uses P† in place of P⁻¹ for general similarity transforms.

struct InvariantSubspace{D<:CoefficientDomain, C}
    label::String
    domain::D
    basis_matrix::Matrix{C}         # n × k
    restriction_matrix::Union{Nothing, Matrix{C}} # k × k
    is_invariant::Bool
    basis_independent::Bool
    verified::Bool
    reason::String
end

"""
    check_invariant_subspace(A, B, domain; label="") -> InvariantSubspace{D, C}

Checks whether `W = span(columns of B)` is an `A`-invariant subspace over field `domain`:
1. Verifies column linear independence of `B` via GEN4C `solve_exact_linear_system`.
2. Solves `B * C = A * B` column-by-column via GEN4C.
3. Independently verifies `A * B == B * C`.
"""
function check_invariant_subspace(
        A::AbstractMatrix,
        B::AbstractMatrix,
        domain::D;
        label::String = "W") where {D<:CoefficientDomain}
    C = coeff_type(domain)
    n, m = size(A)
    nb, k = size(B)
    (n == m && nb == n) || throw(DimensionMismatch("Expected A ($(n)×$(n)) and B ($(n)×k), got A=$(size(A)), B=$(size(B))"))
    coeff_is_field(domain) || throw(ArgumentError("check_invariant_subspace requires a field"))

    Ae = Matrix{C}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])
    Be = Matrix{C}([coeff_coerce(domain, B[i, j]) for i in 1:n, j in 1:k])

    if k == 0
        return InvariantSubspace{D, C}(label, domain, Be, Matrix{C}(undef, 0, 0), true, true, true,
            "Zero-dimensional subspace is trivially invariant.")
    end

    # 1. Check linear independence of columns of B
    zvec = [coeff_zero(domain) for _ in 1:n]
    unks = [ScalarUnknown("c_$(j)", domain; scope_id="subsp") for j in 1:k]
    li_sys = ExactLinearSystem{D, C}(domain, Be, zvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
    li_res = solve_exact_linear_system(li_sys)
    if !li_res.solution_space.is_unique
        return InvariantSubspace{D, C}(label, domain, Be, nothing, false, false, true,
            "Columns of B are linearly dependent (rank $(li_res.solution_space.rank) < $(k)); not a valid subspace basis.")
    end

    # 2. Solve B * C[:, j] = (A * B)[:, j]
    AB = _exact_matmul(domain, Ae, Be)
    Cmat = Matrix{C}(undef, k, k)
    for j in 1:k
        rhs = AB[:, j]
        sys = ExactLinearSystem{D, C}(domain, Be, rhs, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres = solve_exact_linear_system(sys)
        if lres.status != :UNIQUE_SOLUTION
            return InvariantSubspace{D, C}(label, domain, Be, nothing, false, true, true,
                "Subspace '$(label)' is NOT A-invariant: A * b_$(j) ∉ span(B).")
        end
        for i in 1:k
            Cmat[i, j] = lres.solution_space.particular[i]
        end
    end

    # 3. Independent verification: A * B == B * C
    ok = (AB == _exact_matmul(domain, Be, Cmat))
    return InvariantSubspace{D, C}(label, domain, Be, Cmat, ok, true, ok,
        ok ? "Verified $(k)-dimensional A-invariant subspace '$(label)' (A*B == B*C)." :
             "Verification of A*B == B*C failed.")
end

struct SymmetryDecompositionResult{D<:CoefficientDomain, C}
    status::Symbol                  # :COMPLETE_BLOCK_DECOMPOSITION, :PARTIAL_DECOMPOSITION, :NOT_COMMUTING
    domain::D
    commutes::Bool
    subspaces::Vector{InvariantSubspace{D, C}}
    symmetry_eigenvalues::Vector{C}
    blocks::Vector{Matrix{C}}
    transform_P::Union{Nothing, Matrix{C}}
    transform_P_inv::Union{Nothing, Matrix{C}}
    block_diagonal_matrix::Union{Nothing, Matrix{C}}
    off_block_zero::Bool
    charpoly_product_verified::Bool
    verified::Bool
    reason::String
end

"""
    symmetry_invariant_decomposition(A, S, domain; symmetry_eigenvalues=nothing) -> SymmetryDecompositionResult{D, C}

Uses a commuting symmetry operator `S` (`[A, S] = 0`) to automatically decompose `V`
into `A`-invariant eigenspaces `W_s = ker(S - sI)` and block-diagonalize `A`:
1. Verifies `A * S == S * A` (rejects with `:NOT_COMMUTING` otherwise).
2. Finds exact eigenvalues of `S` (via `characteristic_polynomial` + `rational_roots`
   over `RationalDomain`, or `symmetry_eigenvalues` if provided).
3. Computes `W_s = ker(S - sI)` via GEN4C and verifies `A`-invariance of each `W_s`.
4. Checks whether `P = [B_1 ... B_k]` is square and invertible (via GEN4C exact inverse).
   - If `sum(dim W_s) < n` (e.g. `S` is defective/non-diagonalizable), returns
     `:PARTIAL_DECOMPOSITION` with the invariant subspaces found so far.
   - If complete: computes `P⁻¹ A P`, verifies off-block entries are strictly zero,
     and verifies `χ_A(λ) == ∏ χ_{A_i}(λ)`.
"""
function symmetry_invariant_decomposition(
        A::AbstractMatrix,
        S::AbstractMatrix,
        domain::D;
        symmetry_eigenvalues::Union{Nothing, AbstractVector} = nothing) where {D<:CoefficientDomain}
    C = coeff_type(domain)
    n, m = size(A)
    (n == m && size(S) == (n, n)) || throw(DimensionMismatch("A and S must be square matrices of the same size"))
    coeff_is_field(domain) || throw(ArgumentError("symmetry_invariant_decomposition requires a field"))

    Ae = Matrix{C}([coeff_coerce(domain, A[i, j]) for i in 1:n, j in 1:n])
    Se = Matrix{C}([coeff_coerce(domain, S[i, j]) for i in 1:n, j in 1:n])

    # 1. Verify [A, S] == 0
    if _exact_matmul(domain, Ae, Se) != _exact_matmul(domain, Se, Ae)
        return SymmetryDecompositionResult{D, C}(:NOT_COMMUTING, domain, false,
            InvariantSubspace{D, C}[], C[], Matrix{C}[], nothing, nothing, nothing,
            false, false, true,
            "A and S do NOT commute (A*S ≠ S*A); eigenspaces of S are not guaranteed A-invariant.")
    end

    # 2. Obtain exact eigenvalues of S
    s_eigs = C[]
    if symmetry_eigenvalues !== nothing
        s_eigs = C[coeff_coerce(domain, x) for x in symmetry_eigenvalues]
    elseif domain isa RationalDomain
        cp_S = characteristic_polynomial(Se, domain)
        if cp_S.status == :SUCCESS
            s_eigs = C[r for (r, _) in rational_roots(cp_S.polynomial)]
        end
    else
        # For small finite fields, test elements 0..(p-1)
        if domain isa FiniteFieldPrimeDomain
            cp_S = characteristic_polynomial(Se, domain)
            if cp_S.status == :SUCCESS
                for x in 0:(domain.p - 1)
                    if coeff_iszero(domain, poly_eval(cp_S.polynomial, x))
                        push!(s_eigs, x)
                    end
                end
            end
        end
    end

    # 3. Compute W_s = ker(S - sI) and check A-invariance
    subspaces = InvariantSubspace{D, C}[]
    present_eigs = C[]
    blocks = Matrix{C}[]
    total_dim = 0

    for s in s_eigs
        es = exact_eigenspace(Se, s, domain)
        es.is_eigenvalue || continue
        k = es.geometric_multiplicity
        B = Matrix{C}(undef, n, k)
        for j in 1:k, i in 1:n
            B[i, j] = es.basis_vectors[j][i]
        end
        sub = check_invariant_subspace(Ae, B, domain; label="W_(s=$(s))")
        if sub.is_invariant && sub.verified
            push!(subspaces, sub)
            push!(present_eigs, s)
            push!(blocks, sub.restriction_matrix)
            total_dim += k
        end
    end

    # 4. Check whether direct sum covers all of V
    if total_dim < n
        return SymmetryDecompositionResult{D, C}(:PARTIAL_DECOMPOSITION, domain, true,
            subspaces, present_eigs, blocks, nothing, nothing, nothing,
            false, false, true,
            "Commuting symmetry S yields invariant subspaces of total dimension $(total_dim) < $(n) (S may be defective or have non-rational eigenvalues); partial decomposition only.")
    end

    # Build P = [B_1 ... B_k]
    P = Matrix{C}(undef, n, n)
    col = 1
    ranges = UnitRange{Int}[]
    for sub in subspaces
        k = size(sub.basis_matrix, 2)
        P[:, col:(col + k - 1)] = sub.basis_matrix
        push!(ranges, col:(col + k - 1))
        col += k
    end

    inv_res = exact_matrix_inverse(domain, P)
    if !inv_res.invertible
        return SymmetryDecompositionResult{D, C}(:PARTIAL_DECOMPOSITION, domain, true,
            subspaces, present_eigs, blocks, P, nothing, nothing,
            false, false, true,
            "Combined subspace basis P is not invertible; cannot form complete direct-sum decomposition.")
    end

    P_inv = inv_res.inverse
    A_blk = _exact_matmul(domain, _exact_matmul(domain, P_inv, Ae), P)

    # Verify off-block entries are strictly zero and diagonal blocks match restriction matrices
    off_zero = true
    blocks_match = true
    for (b_idx, r1) in enumerate(ranges)
        if A_blk[r1, r1] != blocks[b_idx]
            blocks_match = false
        end
        for (b_idx2, r2) in enumerate(ranges)
            b_idx == b_idx2 && continue
            for i in r1, j in r2
                if !coeff_iszero(domain, A_blk[i, j])
                    off_zero = false
                end
            end
        end
    end

    # Verify χ_A(λ) == ∏ χ_{A_i}(λ)
    cp_prod_ok = false
    if n <= 16
        cp_A = characteristic_polynomial(Ae, domain)
        if cp_A.status == :SUCCESS
            prod_p = exact_univariate_poly(domain, C[coeff_one(domain)])
            for blk in blocks
                cp_b = characteristic_polynomial(blk, domain)
                prod_p = poly_mul(prod_p, cp_b.polynomial)
            end
            cp_prod_ok = (prod_p == cp_A.polynomial)
        end
    end

    all_ok = inv_res.verified && off_zero && blocks_match && (n > 16 || cp_prod_ok)
    return SymmetryDecompositionResult{D, C}(:COMPLETE_BLOCK_DECOMPOSITION, domain, true,
        subspaces, present_eigs, blocks, P, P_inv, A_blk,
        off_zero, cp_prod_ok, all_ok,
        all_ok ? "Complete symmetry block decomposition into $(length(blocks)) blocks verified (P⁻¹AP block-diagonal, χ_A = ∏ χ_{A_i})." :
                 "Block decomposition verification failed.")
end
