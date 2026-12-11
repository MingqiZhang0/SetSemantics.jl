# JMC-GEN4C: Exact Linear Algebra Solver, Checkable Elimination Traces,
# Complete Solution Spaces, Inconsistency Certificates & Independent Verification.
#
# Mathematical boundaries:
# - Exact Gauss-Jordan elimination is permitted ONLY when `coeff_is_field(domain)`
#   holds (e.g. `RationalDomain`, `FiniteFieldPrimeDomain(p)` for prime `p`).
# - Non-field rings (`IntegerDomain`, `ScalarPolyDomain`) are rejected with
#   `:UNSUPPORTED` — NEVER silently promoted to `RationalDomain` or `Q(params)`.
# - Every row operation is recorded in `EliminationTrace` and independently
#   replayable by `replay_elimination_trace`.
# - Inconsistency is certified by an explicit witness `y` with `y^T A == 0` and
#   `y^T b != 0`, independently checkable by `verify_inconsistency_certificate`.
# - Completeness of `LinearSolutionSpace` is verified by checking:
#   (1) replayed RREF trace, (2) `A * x0 == b`, (3) `A * v_k == 0`,
#   (4) `length(nullspace_basis) == n - rank`, and (5) linear independence of `v_k`.

# ---------------------------------------------------------------------------
# 1. Exact Matrix-Vector Helpers over CoefficientDomain
# ---------------------------------------------------------------------------

function _dom_matvec(d::D, A::Matrix{C}, x::Vector{C})::Vector{C} where {D<:CoefficientDomain, C}
    m, n = size(A)
    length(x) == n || throw(DimensionMismatch("Matrix columns ($(n)) != vector length ($(length(x)))"))
    y = [coeff_zero(d) for _ in 1:m]
    for i in 1:m
        acc = coeff_zero(d)
        for j in 1:n
            acc = coeff_add(d, acc, coeff_mul(d, A[i, j], x[j]))
        end
        y[i] = acc
    end
    return y
end

function _dom_vecmat(d::D, y::Vector{C}, A::Matrix{C})::Vector{C} where {D<:CoefficientDomain, C}
    m, n = size(A)
    length(y) == m || throw(DimensionMismatch("Vector length ($(length(y))) != matrix rows ($(m))"))
    out = [coeff_zero(d) for _ in 1:n]
    for j in 1:n
        acc = coeff_zero(d)
        for i in 1:m
            acc = coeff_add(d, acc, coeff_mul(d, y[i], A[i, j]))
        end
        out[j] = acc
    end
    return out
end

function _dom_dot(d::D, u::Vector{C}, v::Vector{C})::C where {D<:CoefficientDomain, C}
    length(u) == length(v) || throw(DimensionMismatch("Vector lengths $(length(u)) != $(length(v))"))
    acc = coeff_zero(d)
    for i in eachindex(u)
        acc = coeff_add(d, acc, coeff_mul(d, u[i], v[i]))
    end
    return acc
end

function _dom_vec_eq(d::D, u::Vector{C}, v::Vector{C})::Bool where {D<:CoefficientDomain, C}
    length(u) == length(v) || return false
    for i in eachindex(u)
        coeff_iszero(d, coeff_sub(d, u[i], v[i])) || return false
    end
    return true
end

function _dom_vec_iszero(d::D, u::Vector{C})::Bool where {D<:CoefficientDomain, C}
    for x in u
        coeff_iszero(d, x) || return false
    end
    return true
end

function _dom_mat_eq(d::D, A::Matrix{C}, B::Matrix{C})::Bool where {D<:CoefficientDomain, C}
    size(A) == size(B) || return false
    for idx in eachindex(A)
        coeff_iszero(d, coeff_sub(d, A[idx], B[idx])) || return false
    end
    return true
end

# ---------------------------------------------------------------------------
# 2. Row Operations, Elimination Trace, Solution Space & Inconsistency Cert
# ---------------------------------------------------------------------------

struct RowOperation{C}
    kind::Symbol                # :swap, :scale, :add_multiple
    row1::Int
    row2::Int                   # unused (0) for :scale; target row for :add_multiple (row2 += factor * row1)
    factor::C
    invertibility_basis::String
end

struct EliminationTrace{D<:CoefficientDomain, C}
    domain::D
    m::Int
    n::Int
    operations::Vector{RowOperation{C}}
    pivot_cols::Vector{Int}
    free_cols::Vector{Int}
    rank::Int
    rref_A::Matrix{C}
    rref_b::Vector{C}
    steps_count::Int
end

struct InconsistencyCertificate{D<:CoefficientDomain, C}
    domain::D
    witness_y::Vector{C}        # y^T A == 0 and y^T b != 0
    y_dot_b::C
    elimination_trace::EliminationTrace{D, C}
end

struct LinearSolutionSpace{D<:CoefficientDomain, C}
    domain::D
    unknowns::Vector{ScalarUnknown}
    particular::Vector{C}
    nullspace_basis::Vector{Vector{C}}
    pivot_cols::Vector{Int}
    free_cols::Vector{Int}
    rank::Int
    dimension::Int
    is_unique::Bool
    completeness_scope::String
    elimination_trace::EliminationTrace{D, C}
end

struct LinearSolveResult{D<:CoefficientDomain, C}
    status::Symbol              # :UNIQUE_SOLUTION, :PARAMETRIZED_ALL_SOLUTIONS, :NO_SOLUTION, :UNSUPPORTED, :RESOURCE_LIMIT
    solution_space::Union{Nothing, LinearSolutionSpace{D, C}}
    inconsistency_cert::Union{Nothing, InconsistencyCertificate{D, C}}
    reason::String
    metrics::Dict{Symbol, Any}
end

# ---------------------------------------------------------------------------
# 3. Exact Gauss-Jordan Elimination over a Field CoefficientDomain
# ---------------------------------------------------------------------------

"""
    solve_exact_linear_system(sys::ExactLinearSystem{D, C}; max_steps=200_000, completeness_scope="") -> LinearSolveResult{D, C}

Solves `A * x = b` exactly over field `D` via Gauss-Jordan elimination, recording
every elementary row operation and tracking the row transformation matrix `E` so
inconsistent systems yield an independently checkable Farkas witness `y` with
`y^T A = 0` and `y^T b != 0`.
"""
function solve_exact_linear_system(
        sys::ExactLinearSystem{D, C};
        max_steps::Int = 200_000,
        completeness_scope::String = "")::LinearSolveResult{D, C} where {D<:CoefficientDomain, C}
    d = sys.domain
    m, n = size(sys.A)
    if !coeff_is_field(d)
        return LinearSolveResult{D, C}(
            :UNSUPPORTED, nothing, nothing,
            "Exact Gauss-Jordan elimination requires a field; $(coeff_domain_name(d)) is not a field (division by non-units is prohibited).",
            Dict{Symbol, Any}(:m => m, :n => n, :domain => coeff_domain_name(d)))
    end

    M = copy(sys.A)
    rhs = copy(sys.b)
    # Row transformation matrix E such that E * [A | b] == [M | rhs]
    E = Matrix{C}(undef, m, m)
    for i in 1:m, j in 1:m
        E[i, j] = (i == j) ? coeff_one(d) : coeff_zero(d)
    end

    ops = RowOperation{C}[]
    pivot_cols = Int[]
    pivot_row = 1
    steps = 0

    for col in 1:n
        pivot_row > m && break
        # Find first non-zero entry in column `col` at or below `pivot_row`
        found = 0
        for r in pivot_row:m
            if !coeff_iszero(d, M[r, col])
                found = r
                break
            end
        end
        found == 0 && continue

        # Swap if needed
        if found != pivot_row
            steps += 1
            if steps > max_steps
                return LinearSolveResult{D, C}(:RESOURCE_LIMIT, nothing, nothing,
                    "Exceeded max_steps=$(max_steps) during elimination.",
                    Dict{Symbol, Any}(:m => m, :n => n, :steps => steps))
            end
            for j in 1:n
                M[pivot_row, j], M[found, j] = M[found, j], M[pivot_row, j]
            end
            rhs[pivot_row], rhs[found] = rhs[found], rhs[pivot_row]
            for j in 1:m
                E[pivot_row, j], E[found, j] = E[found, j], E[pivot_row, j]
            end
            push!(ops, RowOperation{C}(:swap, pivot_row, found, coeff_one(d), "Row permutation is invertible"))
        end

        # Scale pivot row so pivot entry becomes 1
        piv = M[pivot_row, col]
        if !coeff_iszero(d, coeff_sub(d, piv, coeff_one(d)))
            steps += 1
            if steps > max_steps
                return LinearSolveResult{D, C}(:RESOURCE_LIMIT, nothing, nothing,
                    "Exceeded max_steps=$(max_steps) during elimination.",
                    Dict{Symbol, Any}(:m => m, :n => n, :steps => steps))
            end
            inv_piv = coeff_inv(d, piv)
            for j in 1:n
                M[pivot_row, j] = coeff_mul(d, inv_piv, M[pivot_row, j])
            end
            rhs[pivot_row] = coeff_mul(d, inv_piv, rhs[pivot_row])
            for j in 1:m
                E[pivot_row, j] = coeff_mul(d, inv_piv, E[pivot_row, j])
            end
            push!(ops, RowOperation{C}(:scale, pivot_row, 0, inv_piv,
                "Non-zero element is a unit in field $(coeff_domain_name(d))"))
        end

        # Eliminate all other entries in column `col`
        for r in 1:m
            r == pivot_row && continue
            val = M[r, col]
            coeff_iszero(d, val) && continue
            steps += 1
            if steps > max_steps
                return LinearSolveResult{D, C}(:RESOURCE_LIMIT, nothing, nothing,
                    "Exceeded max_steps=$(max_steps) during elimination.",
                    Dict{Symbol, Any}(:m => m, :n => n, :steps => steps))
            end
            factor = coeff_neg(d, val)
            for j in 1:n
                M[r, j] = coeff_add(d, M[r, j], coeff_mul(d, factor, M[pivot_row, j]))
            end
            rhs[r] = coeff_add(d, rhs[r], coeff_mul(d, factor, rhs[pivot_row]))
            for j in 1:m
                E[r, j] = coeff_add(d, E[r, j], coeff_mul(d, factor, E[pivot_row, j]))
            end
            push!(ops, RowOperation{C}(:add_multiple, pivot_row, r, factor,
                "Elementary row addition is invertible"))
        end

        push!(pivot_cols, col)
        pivot_row += 1
    end

    rk = length(pivot_cols)
    piv_set = Set{Int}(pivot_cols)
    free_cols = Int[j for j in 1:n if !(j in piv_set)]

    trace = EliminationTrace{D, C}(d, m, n, ops, pivot_cols, free_cols, rk, M, rhs, steps)

    # Check consistency: any row > rk with non-zero rhs is 0 = c (c != 0)
    for r in (rk + 1):m
        if !coeff_iszero(d, rhs[r])
            y = C[E[r, j] for j in 1:m]
            ydb = _dom_dot(d, y, sys.b)
            cert = InconsistencyCertificate{D, C}(d, y, ydb, trace)
            return LinearSolveResult{D, C}(
                :NO_SOLUTION, nothing, cert,
                "System is inconsistent: row $(r) reduces to 0 = $(coeff_format(d, rhs[r])) with certified witness y^T A = 0, y^T b != 0.",
                Dict{Symbol, Any}(:m => m, :n => n, :rank => rk, :elimination_steps => steps))
        end
    end

    # Construct particular solution x0 (free variables = 0)
    x0 = [coeff_zero(d) for _ in 1:n]
    for (r, pcol) in enumerate(pivot_cols)
        x0[pcol] = rhs[r]
    end

    # Construct nullspace basis vectors (one per free column)
    null_basis = Vector{C}[]
    for fcol in free_cols
        v = [coeff_zero(d) for _ in 1:n]
        v[fcol] = coeff_one(d)
        for (r, pcol) in enumerate(pivot_cols)
            v[pcol] = coeff_neg(d, M[r, fcol])
        end
        push!(null_basis, v)
    end

    dim = length(null_basis)
    is_uniq = (dim == 0)
    scope = isempty(completeness_scope) ?
        "Complete solution space of $(m)×$(n) linear system over $(coeff_domain_name(d))" :
        completeness_scope
    sol = LinearSolutionSpace{D, C}(
        d, copy(sys.unknowns), x0, null_basis, pivot_cols, free_cols,
        rk, dim, is_uniq, scope, trace)

    status = is_uniq ? :UNIQUE_SOLUTION : :PARAMETRIZED_ALL_SOLUTIONS
    reason = is_uniq ?
        "Consistent linear system with full column rank $(rk)/$(n); unique solution over $(coeff_domain_name(d))." :
        "Consistent linear system of rank $(rk)/$(n); complete $(dim)-dimensional affine solution space over $(coeff_domain_name(d))."

    return LinearSolveResult{D, C}(
        status, sol, nothing, reason,
        Dict{Symbol, Any}(:m => m, :n => n, :rank => rk, :nullity => dim, :elimination_steps => steps))
end

# ---------------------------------------------------------------------------
# 4. Independent Verification (Elimination Trace, Solutions, Completeness, Inconsistency)
# ---------------------------------------------------------------------------

struct LinearVerificationResult
    valid::Bool
    reason::String
    checks::Dict{Symbol, Bool}
end

"""
    replay_elimination_trace(sys::ExactLinearSystem, trace::EliminationTrace) -> LinearVerificationResult

Independently replays every `RowOperation` in `trace` on `[sys.A | sys.b]`,
verifying invertibility of every scaling factor, exact match with `trace.rref_A`
and `trace.rref_b`, and true Reduced Row Echelon Form (RREF) structure.
"""
function replay_elimination_trace(
        sys::ExactLinearSystem{D, C},
        trace::EliminationTrace{D, C})::LinearVerificationResult where {D, C}
    d = sys.domain
    m, n = size(sys.A)
    if (m, n) != (trace.m, trace.n) || trace.domain != d
        return LinearVerificationResult(false, "Trace dimensions or domain mismatch.", Dict{Symbol, Bool}(:dims => false))
    end
    M = copy(sys.A)
    rhs = copy(sys.b)
    for (idx, op) in enumerate(trace.operations)
        if op.kind == :swap
            (1 <= op.row1 <= m && 1 <= op.row2 <= m) ||
                return LinearVerificationResult(false, "Invalid swap row indices at step $(idx).", Dict{Symbol, Bool}(:ops => false))
            for j in 1:n
                M[op.row1, j], M[op.row2, j] = M[op.row2, j], M[op.row1, j]
            end
            rhs[op.row1], rhs[op.row2] = rhs[op.row2], rhs[op.row1]
        elseif op.kind == :scale
            (1 <= op.row1 <= m) ||
                return LinearVerificationResult(false, "Invalid scale row index at step $(idx).", Dict{Symbol, Bool}(:ops => false))
            coeff_isunit(d, op.factor) ||
                return LinearVerificationResult(false, "Non-unit scaling factor at step $(idx).", Dict{Symbol, Bool}(:ops => false))
            for j in 1:n
                M[op.row1, j] = coeff_mul(d, op.factor, M[op.row1, j])
            end
            rhs[op.row1] = coeff_mul(d, op.factor, rhs[op.row1])
        elseif op.kind == :add_multiple
            (1 <= op.row1 <= m && 1 <= op.row2 <= m && op.row1 != op.row2) ||
                return LinearVerificationResult(false, "Invalid add_multiple row indices at step $(idx).", Dict{Symbol, Bool}(:ops => false))
            for j in 1:n
                M[op.row2, j] = coeff_add(d, M[op.row2, j], coeff_mul(d, op.factor, M[op.row1, j]))
            end
            rhs[op.row2] = coeff_add(d, rhs[op.row2], coeff_mul(d, op.factor, rhs[op.row1]))
        else
            return LinearVerificationResult(false, "Unknown row operation kind $(op.kind) at step $(idx).", Dict{Symbol, Bool}(:ops => false))
        end
    end

    mat_match = _dom_mat_eq(d, M, trace.rref_A) && _dom_vec_eq(d, rhs, trace.rref_b)
    if !mat_match
        return LinearVerificationResult(false, "Replayed matrix/rhs does not match trace.rref_A/rref_b.",
            Dict{Symbol, Bool}(:replay_match => false))
    end

    # Verify true RREF structure
    rk = length(trace.pivot_cols)
    if rk != trace.rank
        return LinearVerificationResult(false, "trace.rank != length(trace.pivot_cols).", Dict{Symbol, Bool}(:rref => false))
    end
    prev_col = 0
    for (r, pcol) in enumerate(trace.pivot_cols)
        if pcol <= prev_col || pcol > n
            return LinearVerificationResult(false, "Pivot columns not strictly increasing.", Dict{Symbol, Bool}(:rref => false))
        end
        prev_col = pcol
        # Leading entry must be 1, entries before it in row r must be 0, other entries in col pcol must be 0
        if !coeff_iszero(d, coeff_sub(d, M[r, pcol], coeff_one(d)))
            return LinearVerificationResult(false, "Pivot entry ($(r),$(pcol)) is not 1.", Dict{Symbol, Bool}(:rref => false))
        end
        for j in 1:(pcol - 1)
            coeff_iszero(d, M[r, j]) || return LinearVerificationResult(false, "Non-zero entry before pivot in row $(r).", Dict{Symbol, Bool}(:rref => false))
        end
        for r2 in 1:m
            r2 == r && continue
            coeff_iszero(d, M[r2, pcol]) || return LinearVerificationResult(false, "Non-zero entry in pivot column $(pcol) at row $(r2).", Dict{Symbol, Bool}(:rref => false))
        end
    end
    for r in (rk + 1):m, j in 1:n
        coeff_iszero(d, M[r, j]) || return LinearVerificationResult(false, "Non-zero entry in zero row $(r).", Dict{Symbol, Bool}(:rref => false))
    end

    return LinearVerificationResult(true, "Elimination trace independently replayed and verified as true RREF.",
        Dict{Symbol, Bool}(:replay_match => true, :rref => true))
end

function verify_linear_solution(sys::ExactLinearSystem{D, C}, x::Vector{C})::Bool where {D, C}
    length(x) == size(sys.A, 2) || return false
    return _dom_vec_eq(sys.domain, _dom_matvec(sys.domain, sys.A, x), sys.b)
end

"""
    verify_linear_solution_space(sys::ExactLinearSystem, sol::LinearSolutionSpace) -> LinearVerificationResult

Independently verifies both soundness and completeness of `sol`:
1. Replays `sol.elimination_trace` and verifies true RREF.
2. Verifies `A * particular == b`.
3. Verifies `A * v == 0` for every `v` in `nullspace_basis`.
4. Verifies completeness: `length(nullspace_basis) == n - trace.rank`.
5. Verifies linear independence of `nullspace_basis` via exact rank check.
"""
function verify_linear_solution_space(
        sys::ExactLinearSystem{D, C},
        sol::LinearSolutionSpace{D, C})::LinearVerificationResult where {D, C}
    d = sys.domain
    m, n = size(sys.A)
    checks = Dict{Symbol, Bool}()

    tr_res = replay_elimination_trace(sys, sol.elimination_trace)
    checks[:trace_valid] = tr_res.valid
    tr_res.valid || return LinearVerificationResult(false, "Elimination trace verification failed: $(tr_res.reason)", checks)

    part_ok = verify_linear_solution(sys, sol.particular)
    checks[:particular_valid] = part_ok
    part_ok || return LinearVerificationResult(false, "Particular solution does not satisfy A*x0 = b.", checks)

    zero_rhs = [coeff_zero(d) for _ in 1:m]
    null_ok = all(v -> length(v) == n && _dom_vec_eq(d, _dom_matvec(d, sys.A, v), zero_rhs), sol.nullspace_basis)
    checks[:nullspace_vectors_valid] = null_ok
    null_ok || return LinearVerificationResult(false, "One or more nullspace basis vectors do not satisfy A*v = 0.", checks)

    expected_dim = n - sol.elimination_trace.rank
    dim_ok = (length(sol.nullspace_basis) == expected_dim) &&
             (sol.dimension == expected_dim) &&
             (sol.is_unique == (expected_dim == 0))
    checks[:dimension_complete] = dim_ok
    dim_ok || return LinearVerificationResult(false,
        "Incomplete or inconsistent nullspace dimension: got $(length(sol.nullspace_basis)), expected n - rank = $(expected_dim).", checks)

    # Verify linear independence of nullspace_basis vectors via exact rank of [v_1 ... v_k]
    if expected_dim > 0
        Bmat = Matrix{C}(undef, n, expected_dim)
        for (j, v) in enumerate(sol.nullspace_basis), i in 1:n
            Bmat[i, j] = v[i]
        end
        dummy_unks = [ScalarUnknown("li_$(j)", d) for j in 1:expected_dim]
        li_sys = ExactLinearSystem{D, C}(d, Bmat, [coeff_zero(d) for _ in 1:n], dummy_unks, ScalarConstraint[], Dict{Symbol, Any}())
        li_res = solve_exact_linear_system(li_sys)
        li_ok = (li_res.status == :UNIQUE_SOLUTION && li_res.solution_space !== nothing && li_res.solution_space.rank == expected_dim)
        checks[:nullspace_linearly_independent] = li_ok
        li_ok || return LinearVerificationResult(false,
            "Nullspace basis vectors are linearly dependent (rank < $(expected_dim)).", checks)
    else
        checks[:nullspace_linearly_independent] = true
    end

    return LinearVerificationResult(true,
        "Solution space independently verified: RREF trace, particular solution, nullspace soundness, dimension completeness ($(expected_dim)), and linear independence.",
        checks)
end

"""
    verify_inconsistency_certificate(sys::ExactLinearSystem, cert::InconsistencyCertificate) -> LinearVerificationResult

Independently checks `cert.witness_y`: `y^T A == 0` AND `y^T b != 0` in `sys.domain`.
"""
function verify_inconsistency_certificate(
        sys::ExactLinearSystem{D, C},
        cert::InconsistencyCertificate{D, C})::LinearVerificationResult where {D, C}
    d = sys.domain
    m, _ = size(sys.A)
    checks = Dict{Symbol, Bool}()
    if length(cert.witness_y) != m || cert.domain != d
        return LinearVerificationResult(false, "Witness vector length or domain mismatch.", Dict{Symbol, Bool}(:dims => false))
    end
    yA = _dom_vecmat(d, cert.witness_y, sys.A)
    yA_zero = _dom_vec_iszero(d, yA)
    checks[:yT_A_is_zero] = yA_zero
    yb = _dom_dot(d, cert.witness_y, sys.b)
    yb_nonzero = !coeff_iszero(d, yb)
    checks[:yT_b_is_nonzero] = yb_nonzero
    if yA_zero && yb_nonzero
        return LinearVerificationResult(true,
            "Inconsistency certificate independently verified: y^T A = 0 and y^T b = $(coeff_format(d, yb)) != 0.",
            checks)
    else
        return LinearVerificationResult(false,
            "Invalid inconsistency certificate: y^T A == 0 is $(yA_zero), y^T b != 0 is $(yb_nonzero).",
            checks)
    end
end

# ---------------------------------------------------------------------------
# 5. Minimal Conditional Parametric Scalar Linear Solver (a * x = b)
# ---------------------------------------------------------------------------

struct ConditionalBranch
    condition::String
    status::Symbol                  # :UNIQUE_SOLUTION, :PARAMETRIZED_ALL_SOLUTIONS, :NO_SOLUTION
    solution_expression::String
    reason::String
end

struct ConditionalLinearResult
    status::Symbol                  # :CONDITIONAL_SOLUTION, :UNIQUE_SOLUTION, :PARAMETRIZED_ALL_SOLUTIONS, :NO_SOLUTION
    branches::Vector{ConditionalBranch}
    is_exhaustive::Bool
    reason::String
end

"""
    solve_conditional_scalar_linear(a::ScalarPoly, b::ScalarPoly, unknown::ScalarUnknown; assumption=:none) -> ConditionalLinearResult

Solves the 1-variable parametric linear equation `a * x = b` over `Q[params]`
WITHOUT silently dividing by a symbolic parameter `a`.
- If `assumption == :nonzero`, returns the conditional branch `a != 0 => x = (b)/(a)`.
- Otherwise returns an exhaustive case split:
  (1) `a != 0`: unique solution `x = (b) / (a)` (valid in fraction field where `a != 0`)
  (2) `a == 0 && b == 0`: arbitrary `x`
  (3) `a == 0 && b != 0`: no solution
"""
function solve_conditional_scalar_linear(
        a::ScalarPoly,
        b::ScalarPoly,
        unknown::ScalarUnknown;
        assumption::Symbol = :none)::ConditionalLinearResult
    if iszero(a)
        if iszero(b)
            br = ConditionalBranch("unconditional (0 * $(unknown.display_name) = 0)",
                :PARAMETRIZED_ALL_SOLUTIONS, "arbitrary $(unknown.display_name)",
                "Both coefficient and RHS are identically zero.")
            return ConditionalLinearResult(:PARAMETRIZED_ALL_SOLUTIONS, [br], true, br.reason)
        else
            br = ConditionalBranch("b != 0 (0 * $(unknown.display_name) = $(b))",
                :NO_SOLUTION, "none",
                "Zero coefficient with non-zero RHS $(b).")
            return ConditionalLinearResult(:NO_SOLUTION, [br], true, br.reason)
        end
    end

    # Constant non-zero a: unconditional unique solution
    if length(a.terms) == 1 && haskey(a.terms, ())
        inv_a = scalar_const(inv(a.terms[()]))
        sol_poly = inv_a * b
        br = ConditionalBranch("unconditional (constant non-zero coefficient $(a))",
            :UNIQUE_SOLUTION, "$(unknown.display_name) = $(sol_poly)",
            "Non-zero constant coefficient is unconditionally invertible in Q.")
        return ConditionalLinearResult(:UNIQUE_SOLUTION, [br], true, br.reason)
    end

    # Symbolic parameter coefficient a
    if assumption == :nonzero
        br = ConditionalBranch("$(a) != 0 (assumed)",
            :UNIQUE_SOLUTION, "$(unknown.display_name) = ($(b)) / ($(a))",
            "Under explicit assumption $(a) != 0, division is valid.")
        return ConditionalLinearResult(:CONDITIONAL_SOLUTION, [br], false,
            "Solved only on branch $(a) != 0 (not exhaustive over parameter space).")
    end

    branches = ConditionalBranch[
        ConditionalBranch("$(a) != 0", :UNIQUE_SOLUTION,
            "$(unknown.display_name) = ($(b)) / ($(a))",
            "Generic branch where $(a) is invertible."),
        ConditionalBranch("$(a) == 0 and $(b) == 0", :PARAMETRIZED_ALL_SOLUTIONS,
            "arbitrary $(unknown.display_name)",
            "Degenerate consistent branch."),
        ConditionalBranch("$(a) == 0 and $(b) != 0", :NO_SOLUTION,
            "none",
            "Degenerate inconsistent branch."),
    ]
    return ConditionalLinearResult(:CONDITIONAL_SOLUTION, branches, true,
        "Exhaustive 3-branch conditional classification for ($(a))*$(unknown.display_name) = $(b).")
end
