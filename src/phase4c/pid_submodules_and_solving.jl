# Algebra Phase 4C — PID Linear Equation Solving, Submodules, Kernel/Image & Column HNF
#
# Mathematical contracts:
# - Solves A * x = b strictly over R (NEVER silently lifting to Frac(R)):
#   Using U * A * V = D, sets c = U * b and solves D * y = c over R:
#   - For 1 ≤ i ≤ r: requires d_i | c_i (otherwise returns :INCONSISTENT with divisibility witness).
#   - For r < i ≤ m: requires c_i == 0 (otherwise returns :INCONSISTENT with zero-row witness).
#   - Particular solution x_0 = V * y; complete homogeneous kernel basis = columns r+1..n of V.
# - Submodules N = im(A) ≤ R^m have exact free basis {d_1 * u'_1, ..., d_r * u'_r}
#   where u'_i are the columns of U⁻¹ (since A*V = U⁻¹*D).
# - Membership v ∈ N is decided exactly even on infinite free modules R^m.
# - Submodule sum N_1 + N_2 = im([B_1, B_2]) and intersection N_1 ∩ N_2 via
#   exact PID kernel of [B_1, -B_2].

"""
    PIDLinearSolution{E}

Exact solution of `A * x = b` over an `EffectiveEuclideanDomain{E}`.
"""
struct PIDLinearSolution{E}
    status::Symbol   # :SOLVED, :INCONSISTENT, :RESOURCE_LIMIT
    ring::EffectiveEuclideanDomain{E}
    matrix::RingMatrix{E}
    rhs::Vector{E}
    particular::Union{Nothing, Vector{E}}
    kernel_basis::Vector{Vector{E}}
    inconsistency_kind::Symbol   # :NONE, :DIVISIBILITY_OBSTRUCTION, :ZERO_ROW_OBSTRUCTION
    inconsistency_witness::Any
    snf::SmithNormalFormResult{E}
    reason::String
end

Base.show(io::IO, sol::PIDLinearSolution) =
    print(io, "PIDLinearSolution(status=$(sol.status), kernel_rank=$(length(sol.kernel_basis)), ring=$(sol.ring.contract.name))")

function _extract_col(A::RingMatrix{E}, j::Int)::Vector{E} where {E}
    return E[A.entries[i, j] for i in 1:A.nrows]
end

"""
    solve_pid_linear_system(A::RingMatrix{E}, b::AbstractVector; snf=nothing, max_ops=100_000) -> PIDLinearSolution{E}

Solves `A * x = b` strictly over `R = A.ring`. Reuses `snf` if supplied.
"""
function solve_pid_linear_system(
        A::RingMatrix{E},
        b::AbstractVector;
        snf::Union{Nothing, SmithNormalFormResult{E}} = nothing,
        max_ops::Int = 100_000)::PIDLinearSolution{E} where {E}
    R = A.ring
    length(b) == A.nrows ||
        throw(DimensionMismatch("RHS length $(length(b)) does not match matrix rows $(A.nrows)."))
    b_vec = E[pid_coerce(R, x) for x in b]

    S = if snf !== nothing
        _assert_same_pid(A.ring, snf.ring, "solve_pid_linear_system snf")
        ring_mat_eq(A, snf.original) ||
            throw(ArgumentError("Supplied SmithNormalFormResult does not match matrix A."))
        snf
    else
        smith_normal_form(A; max_ops=max_ops)
    end

    if S.status != :VERIFIED
        return PIDLinearSolution{E}(
            :RESOURCE_LIMIT, R, copy(A), b_vec, nothing, Vector{E}[],
            :NONE, nothing, S,
            "Smith Normal Form did not complete (status=$(S.status)); cannot decide solvability."
        )
    end

    m, n = A.nrows, A.ncols
    r = S.rank
    V = S.right_transform
    ker_basis = Vector{E}[_extract_col(V, j) for j in (r + 1):n]

    c = ring_mat_vec_mul(S.left_transform, b_vec)

    # Check zero-row obstructions (i > r)
    for i in (r + 1):m
        if !pid_iszero(R, c[i])
            return PIDLinearSolution{E}(
                :INCONSISTENT, R, copy(A), b_vec, nothing, ker_basis,
                :ZERO_ROW_OBSTRUCTION, (row = i, transformed_rhs = c[i]), S,
                "Inconsistent over $(R.contract.name): zero row $(i) of D has nonzero transformed RHS $(R.format_fn(c[i]))."
            )
        end
    end

    # Check divisibility obstructions (1 ≤ i ≤ r) and build y
    y = fill(pid_zero(R), n)
    for i in 1:r
        d_i = S.invariant_factors[i]
        div_ev = pid_exact_div(R, c[i], d_i)
        if !div_ev.divides
            return PIDLinearSolution{E}(
                :INCONSISTENT, R, copy(A), b_vec, nothing, ker_basis,
                :DIVISIBILITY_OBSTRUCTION, (row = i, divisor = d_i, transformed_rhs = c[i], remainder = div_ev.remainder), S,
                "Inconsistent over $(R.contract.name): d_$(i) = $(R.format_fn(d_i)) does not divide (Ub)_$(i) = $(R.format_fn(c[i]))."
            )
        end
        y[i] = div_ev.quotient
    end

    x0 = ring_mat_vec_mul(V, y)
    return PIDLinearSolution{E}(
        :SOLVED, R, copy(A), b_vec, x0, ker_basis,
        :NONE, nothing, S,
        "Solved A*x = b over $(R.contract.name) with kernel rank $(length(ker_basis))."
    )
end

"""
    verify_pid_linear_solution(sol::PIDLinearSolution{E}) -> NamedTuple

Independently verifies a `PIDLinearSolution`:
- Verifies the underlying Smith Normal Form.
- If `:SOLVED`: verifies `A * x_0 == b` and `A * k == 0` for every `k ∈ kernel_basis`.
- If `:INCONSISTENT`: verifies the zero-row or divisibility obstruction directly on `c = U * b`.
"""
function verify_pid_linear_solution(sol::PIDLinearSolution{E}) where {E}
    R = sol.ring
    A = sol.matrix
    snf_chk = verify_smith_normal_form(sol.snf; check_replay=false)
    checks = Dict{Symbol, Bool}(:snf_verified => snf_chk.verified)

    # Verify kernel basis vectors are annihilated by A
    ker_ok = true
    for k in sol.kernel_basis
        ak = ring_mat_vec_mul(A, k)
        if any(x -> !pid_iszero(R, x), ak)
            ker_ok = false
            break
        end
    end
    checks[:kernel_annihilated] = ker_ok

    if sol.status == :SOLVED
        sol.particular === nothing && return (verified = false, checks = checks, reason = "Missing particular solution.")
        ax = ring_mat_vec_mul(A, sol.particular)
        checks[:particular_satisfies_eq] = all(i -> pid_equal(R, ax[i], sol.rhs[i]), 1:A.nrows)
    elseif sol.status == :INCONSISTENT
        c = ring_mat_vec_mul(sol.snf.left_transform, sol.rhs)
        if sol.inconsistency_kind == :ZERO_ROW_OBSTRUCTION
            w = sol.inconsistency_witness
            checks[:obstruction_verified] = (w.row > sol.snf.rank) && !pid_iszero(R, c[w.row]) && pid_equal(R, c[w.row], w.transformed_rhs)
        elseif sol.inconsistency_kind == :DIVISIBILITY_OBSTRUCTION
            w = sol.inconsistency_witness
            d_i = sol.snf.invariant_factors[w.row]
            checks[:obstruction_verified] = !pid_exact_div(R, c[w.row], d_i).divides
        else
            checks[:obstruction_verified] = false
        end
    else
        checks[:completed] = false
    end

    ok = all(values(checks))
    return (verified = ok, checks = checks, reason = ok ? "PID linear solution independently verified." : "Verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# Submodules of Free Modules R^m (Image, Kernel, Free Basis, Membership, Sum, Intersection)
# ---------------------------------------------------------------------------

"""
    PIDSubmodule{E}

A finitely generated submodule `N ≤ R^m` with an exact free `R`-basis `basis_vectors`
(every submodule of a finite-rank free module over a PID is free of rank ≤ m).
"""
struct PIDSubmodule{E}
    ring::EffectiveEuclideanDomain{E}
    ambient_rank::Int
    basis_vectors::Vector{Vector{E}}
    basis_matrix::RingMatrix{E}   # m × r matrix whose columns are basis_vectors
    snf::SmithNormalFormResult{E}
end

Base.show(io::IO, N::PIDSubmodule) =
    print(io, "PIDSubmodule(rank=$(length(N.basis_vectors)) in $(N.ring.contract.name)^$(N.ambient_rank))")

function _matrix_from_cols(R::EffectiveEuclideanDomain{E}, m::Int, cols::Vector{Vector{E}})::RingMatrix{E} where {E}
    n = length(cols)
    M = ring_zero_matrix(R, m, n)
    for j in 1:n, i in 1:m
        M.entries[i, j] = cols[j][i]
    end
    return M
end

"""
    pid_image_submodule(A::RingMatrix{E}; snf=nothing) -> PIDSubmodule{E}

Computes an exact free `R`-basis for `im(A) ≤ R^m`.
Since `U * A * V = D`, we have `A * V = U⁻¹ * D`, so the first `r` columns of
`U⁻¹ * D` (i.e. `d_i * (U⁻¹)[:, i]`) form a free `R`-basis of `im(A)`.
"""
function pid_image_submodule(
        A::RingMatrix{E};
        snf::Union{Nothing, SmithNormalFormResult{E}} = nothing)::PIDSubmodule{E} where {E}
    R = A.ring
    S = snf !== nothing ? snf : smith_normal_form(A)
    S.status == :VERIFIED || throw(ErrorException("SNF failed: $(S.reason)"))
    r = S.rank
    Uinv = S.left_inverse
    basis = Vector{E}[]
    for j in 1:r
        d_j = S.invariant_factors[j]
        col = E[pid_mul(R, Uinv.entries[i, j], d_j) for i in 1:A.nrows]
        push!(basis, col)
    end
    B = _matrix_from_cols(R, A.nrows, basis)
    return PIDSubmodule{E}(R, A.nrows, basis, B, S)
end

"""
    pid_kernel_submodule(A::RingMatrix{E}; snf=nothing) -> PIDSubmodule{E}

Computes an exact free `R`-basis for `ker(A) ≤ R^n`, given by columns `r+1..n` of `V`.
"""
function pid_kernel_submodule(
        A::RingMatrix{E};
        snf::Union{Nothing, SmithNormalFormResult{E}} = nothing)::PIDSubmodule{E} where {E}
    R = A.ring
    S = snf !== nothing ? snf : smith_normal_form(A)
    S.status == :VERIFIED || throw(ErrorException("SNF failed: $(S.reason)"))
    V = S.right_transform
    basis = Vector{E}[_extract_col(V, j) for j in (S.rank + 1):A.ncols]
    B = _matrix_from_cols(R, A.ncols, basis)
    return PIDSubmodule{E}(R, A.ncols, basis, B, S)
end

"""
    pid_submodule_contains(N::PIDSubmodule{E}, v::AbstractVector) -> NamedTuple

Decides exact membership `v ∈ N ≤ R^m` (even when `R^m` is infinite) by solving
`N.basis_matrix * c = v` over `R`.
"""
function pid_submodule_contains(N::PIDSubmodule{E}, v::AbstractVector) where {E}
    sol = solve_pid_linear_system(N.basis_matrix, v)
    return (
        in_submodule = (sol.status == :SOLVED),
        coordinates = sol.particular,
        solution = sol
    )
end

"""
    pid_submodule_sum(N1::PIDSubmodule{E}, N2::PIDSubmodule{E}) -> PIDSubmodule{E}

Computes the sum `N1 + N2 ≤ R^m` with an exact free `R`-basis.
"""
function pid_submodule_sum(N1::PIDSubmodule{E}, N2::PIDSubmodule{E})::PIDSubmodule{E} where {E}
    _assert_same_pid(N1.ring, N2.ring, "pid_submodule_sum")
    N1.ambient_rank == N2.ambient_rank || throw(DimensionMismatch("Ambient ranks must match."))
    cols = vcat(N1.basis_vectors, N2.basis_vectors)
    M = _matrix_from_cols(N1.ring, N1.ambient_rank, cols)
    return pid_image_submodule(M)
end

"""
    pid_submodule_intersection(N1::PIDSubmodule{E}, N2::PIDSubmodule{E}) -> PIDSubmodule{E}

Computes the exact intersection `N1 ∩ N2 ≤ R^m` over `R` via the PID kernel of `[B_1, -B_2]`.
"""
function pid_submodule_intersection(N1::PIDSubmodule{E}, N2::PIDSubmodule{E})::PIDSubmodule{E} where {E}
    _assert_same_pid(N1.ring, N2.ring, "pid_submodule_intersection")
    N1.ambient_rank == N2.ambient_rank || throw(DimensionMismatch("Ambient ranks must match."))
    R = N1.ring
    m = N1.ambient_rank
    r1 = length(N1.basis_vectors)
    r2 = length(N2.basis_vectors)
    M = ring_zero_matrix(R, m, r1 + r2)
    for j in 1:r1, i in 1:m
        M.entries[i, j] = N1.basis_vectors[j][i]
    end
    for j in 1:r2, i in 1:m
        M.entries[i, r1 + j] = pid_neg(R, N2.basis_vectors[j][i])
    end
    ker = pid_kernel_submodule(M)
    # Each kernel vector (x; y) yields B_1 * x ∈ N1 ∩ N2
    inter_gens = Vector{E}[]
    for kv in ker.basis_vectors
        x_part = kv[1:r1]
        push!(inter_gens, ring_mat_vec_mul(N1.basis_matrix, x_part))
    end
    G = _matrix_from_cols(R, m, inter_gens)
    return pid_image_submodule(G)
end

# ---------------------------------------------------------------------------
# P1: Column Hermite Normal Form over ℤ (preserves column lattice Aℤ^n ≤ ℤ^m)
# ---------------------------------------------------------------------------

"""
    ColumnHNFResult

Result of column Hermite Normal Form `A * W = H` over `ℤ`, with `W ∈ GL_n(ℤ)`.
Preserves the exact column lattice `Aℤ^n = Hℤ^n ≤ ℤ^m`.
"""
struct ColumnHNFResult
    ring::EffectiveEuclideanDomain{BigInt}
    original::RingMatrix{BigInt}
    hermite::RingMatrix{BigInt}
    right_transform::RingMatrix{BigInt}
    right_inverse::RingMatrix{BigInt}
    pivot_rows::Vector{Int}
end

"""
    column_hermite_normal_form(A::RingMatrix{BigInt}) -> ColumnHNFResult

Computes the column Hermite Normal Form `H = A * W` over `ℤ` (`W ∈ GL_n(ℤ)`):
- Nonzero columns precede zero columns.
- Pivot entries `H[p_j, j] > 0` with strictly increasing pivot rows `p_1 < p_2 < ... < p_r`.
- For `k < j`: `0 ≤ H[p_j, k] < H[p_j, j]`.
"""
function column_hermite_normal_form(A::RingMatrix{BigInt})::ColumnHNFResult
    R = A.ring
    m, n = A.nrows, A.ncols
    H = copy(A)
    W = ring_identity_matrix(R, n)
    Winv = ring_identity_matrix(R, n)

    function do_col!(op)
        apply_elementary_op!(H, op)
        apply_elementary_op!(W, op)
        apply_inverse_left_to_Vinv!(Winv, op)
    end

    pivot_rows = Int[]
    col = 1
    for row in 1:m
        col > n && break
        # Find nonzero entry in H[row, col:n]
        nz = 0
        for j in col:n
            if H.entries[row, j] != 0
                nz = j
                break
            end
        end
        nz == 0 && continue
        if nz != col
            do_col!(elem_col_swap(R, col, nz))
        end
        # Eliminate H[row, col+1:n] via Bézout / division
        for j in (col + 1):n
            val = H.entries[row, j]
            val == 0 && continue
            piv = H.entries[row, col]
            q, r = pid_divrem(R, val, piv)
            if r == 0
                do_col!(elem_col_add(R, j, col, -q))
            else
                ev = pid_extended_gcd(R, piv, val)
                do_col!(elem_col_bezout(R, col, j, ev.bezout_u, ev.bezout_v, ev.a_cofactor, ev.b_cofactor))
            end
        end
        # Make pivot positive
        if H.entries[row, col] < 0
            do_col!(elem_col_scale(R, col, BigInt(-1)))
        end
        # Reduce entries to the left: 0 <= H[row, k] < H[row, col]
        piv = H.entries[row, col]
        for k in 1:(col - 1)
            q, _ = pid_divrem(R, H.entries[row, k], piv)
            if q != 0
                do_col!(elem_col_add(R, k, col, -q))
            end
        end
        push!(pivot_rows, row)
        col += 1
    end
    return ColumnHNFResult(R, copy(A), H, W, Winv, pivot_rows)
end

function verify_column_hnf(res::ColumnHNFResult)
    H = res.hermite
    checks = Dict{Symbol, Bool}()
    checks[:aw_equals_h] = ring_mat_eq(ring_mat_mul_pid(res.original, res.right_transform), H)
    checks[:w_unimodular] = verify_unimodular_matrix(res.right_transform, res.right_inverse)
    r = length(res.pivot_rows)
    piv_ok = true
    for j in 1:r
        p = res.pivot_rows[j]
        piv = H.entries[p, j]
        if piv <= 0
            piv_ok = false
        end
        for i in 1:(p - 1)
            H.entries[i, j] == 0 || (piv_ok = false)
        end
        for k in 1:(j - 1)
            (0 <= H.entries[p, k] < piv) || (piv_ok = false)
        end
        for k in (j + 1):H.ncols
            H.entries[p, k] == 0 || (piv_ok = false)
        end
    end
    for j in (r + 1):H.ncols, i in 1:H.nrows
        H.entries[i, j] == 0 || (piv_ok = false)
    end
    checks[:hnf_canonical] = piv_ok
    ok = all(values(checks))
    return (verified = ok, checks = checks)
end
