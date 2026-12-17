# Algebra Phase 5A — Tensor Computation Budget, Evidence Binding & Kronecker Helpers
#
# Mathematical contracts:
# - Explicit, overflow-safe resource budgets checked BEFORE allocating tensor matrices.
# - Explicit coordinate ordering convention:
#     :row_major_left_outer — index(i, j) = (i - 1) * n + j
#   for left index i ∈ 1:m and right index j ∈ 1:n.
# - Explicit Kronecker product implementations over CoefficientDomain and
#   EffectiveEuclideanDomain that never rely on implicit Julia array layouts.
# - Defensive copying and identity binding for all tensor evidence records.

const TENSOR_COORD_ORDER_DEFAULT = :row_major_left_outer

"""
    TensorComputationBudget

Explicit resource budget checked prior to constructing tensor spaces, relation
matrices, or multilinear enumerations.
"""
struct TensorComputationBudget
    max_factors::Int
    max_generators::Int
    max_relations::Int
    max_matrix_entries::Int
    max_finite_enumeration::Int
    max_steps::Int
end

function default_tensor_budget(;
        max_factors::Int = 8,
        max_generators::Int = 512,
        max_relations::Int = 2048,
        max_matrix_entries::Int = 262_144,
        max_finite_enumeration::Int = 4096,
        max_steps::Int = 100_000)::TensorComputationBudget
    return TensorComputationBudget(
        max_factors, max_generators, max_relations,
        max_matrix_entries, max_finite_enumeration, max_steps
    )
end

struct TensorBudgetExceededError <: Exception
    status::Symbol
    task::String
    reason::String
end

Base.showerror(io::IO, e::TensorBudgetExceededError) =
    print(io, "TensorBudgetExceededError($(e.status), task=$(e.task)): $(e.reason)")

"""
    _checked_mul_int(a::Int, b::Int, task::String) -> Int

Overflow-safe nonnegative integer multiplication.
"""
function _checked_mul_int(a::Int, b::Int, task::String)::Int
    (a >= 0 && b >= 0) || throw(ArgumentError("Expected non-negative dimensions in $(task), got ($(a), $(b))."))
    (a == 0 || b == 0) && return 0
    if a > div(typemax(Int), b)
        throw(TensorBudgetExceededError(:RESOURCE_LIMIT, task,
            "Integer overflow computing dimension product $(a) * $(b)."))
    end
    return a * b
end

"""
    _checked_tensor_budget(budget, m, n, a, b; task)

Checks generator count `m*n`, relation count `a*n + m*b`, and matrix entries
`m*n * (a*n + m*b)` BEFORE allocating any matrix.
"""
function _checked_tensor_budget(
        budget::TensorComputationBudget,
        m::Int, n::Int, a::Int, b::Int;
        task::String = "tensor_product")
    mn = _checked_mul_int(m, n, task)
    if mn > budget.max_generators
        throw(TensorBudgetExceededError(:RESOURCE_LIMIT, task,
            "Tensor generator count $(mn) = $(m)*$(n) exceeds max_generators=$(budget.max_generators)."))
    end
    an = _checked_mul_int(a, n, task)
    mb = _checked_mul_int(m, b, task)
    if an > typemax(Int) - mb
        throw(TensorBudgetExceededError(:RESOURCE_LIMIT, task,
            "Integer overflow computing relation count $(an) + $(mb)."))
    end
    rel_count = an + mb
    if rel_count > budget.max_relations
        throw(TensorBudgetExceededError(:RESOURCE_LIMIT, task,
            "Tensor relation count $(rel_count) = $(a)*$(n) + $(m)*$(b) exceeds max_relations=$(budget.max_relations)."))
    end
    entries = _checked_mul_int(mn, rel_count, task)
    if entries > budget.max_matrix_entries
        throw(TensorBudgetExceededError(:RESOURCE_LIMIT, task,
            "Tensor relation matrix entries $(entries) = $(mn)*$(rel_count) exceeds max_matrix_entries=$(budget.max_matrix_entries)."))
    end
    return (num_generators = mn, num_relations = rel_count, num_entries = entries)
end

"""
    tensor_pair_index(i::Int, j::Int, n::Int) -> Int

Canonical tensor index for `(i, j) ∈ (1:m) × (1:n)`:
    `index(i, j) = (i - 1) * n + j`
(left factor `i` outer, right factor `j` inner).
"""
@inline function tensor_pair_index(i::Int, j::Int, n::Int)::Int
    return (i - 1) * n + j
end

"""
    tensor_index_to_pair(k::Int, n::Int) -> Tuple{Int, Int}

Inverse of `tensor_pair_index`: returns `(i, j)` with `(i - 1) * n + j == k`.
"""
@inline function tensor_index_to_pair(k::Int, n::Int)::Tuple{Int, Int}
    i = div(k - 1, n) + 1
    j = mod(k - 1, n) + 1
    return (i, j)
end

"""
    _coeff_kron_vec(d::CoefficientDomain, x::AbstractVector, y::AbstractVector) -> Vector{Any}

Exact Kronecker product of coordinate vectors `x ∈ K^m`, `y ∈ K^n` in
`index(i, j) = (i - 1) * n + j` order.
"""
function _coeff_kron_vec(d::CoefficientDomain, x::AbstractVector, y::AbstractVector)::Vector{Any}
    m = length(x)
    n = length(y)
    out = Vector{Any}(undef, m * n)
    for i in 1:m
        xi = coeff_coerce(d, x[i])
        for j in 1:n
            out[tensor_pair_index(i, j, n)] = coeff_mul(d, xi, coeff_coerce(d, y[j]))
        end
    end
    return out
end

"""
    _coeff_kron_mat(d::CoefficientDomain, A::AbstractMatrix, B::AbstractMatrix) -> Matrix{Any}

Exact Kronecker product `A ⊗ B` of `(p × m)` matrix `A` and `(q × n)` matrix `B`
over `CoefficientDomain` `d`, returning a `(pq × mn)` matrix in
`index(i, j) = (i - 1) * n + j` order.
"""
function _coeff_kron_mat(d::CoefficientDomain, A::AbstractMatrix, B::AbstractMatrix)::Matrix{Any}
    p, m = size(A)
    q, n = size(B)
    out = Matrix{Any}(undef, p * q, m * n)
    for r1 in 1:p, c1 in 1:m
        a = coeff_coerce(d, A[r1, c1])
        for r2 in 1:q, c2 in 1:n
            out[tensor_pair_index(r1, r2, q), tensor_pair_index(c1, c2, n)] =
                coeff_mul(d, a, coeff_coerce(d, B[r2, c2]))
        end
    end
    return out
end

"""
    _pid_kron_vec(R::EffectiveEuclideanDomain{E}, x::AbstractVector, y::AbstractVector) -> Vector{E}

Exact Kronecker product of coordinate vectors `x ∈ R^m`, `y ∈ R^n` over an
`EffectiveEuclideanDomain{E}` in `index(i, j) = (i - 1) * n + j` order.
"""
function _pid_kron_vec(R::EffectiveEuclideanDomain{E}, x::AbstractVector, y::AbstractVector)::Vector{E} where {E}
    m = length(x)
    n = length(y)
    out = Vector{E}(undef, m * n)
    for i in 1:m
        xi = pid_coerce(R, x[i])
        for j in 1:n
            out[tensor_pair_index(i, j, n)] = pid_mul(R, xi, pid_coerce(R, y[j]))
        end
    end
    return out
end

"""
    _pid_kron_mat(A::RingMatrix{E}, B::RingMatrix{E}) -> RingMatrix{E}

Exact Kronecker product `A ⊗ B` of `(p × m)` matrix `A` and `(q × n)` matrix `B`
over a shared `EffectiveEuclideanDomain{E}`.
"""
function _pid_kron_mat(A::RingMatrix{E}, B::RingMatrix{E})::RingMatrix{E} where {E}
    A.ring === B.ring || A.ring.contract.name == B.ring.contract.name ||
        throw(ArgumentError("Cannot form Kronecker product over different PIDs: $(A.ring.contract.name) vs $(B.ring.contract.name)."))
    R = A.ring
    p, m = A.nrows, A.ncols
    q, n = B.nrows, B.ncols
    entries = Matrix{E}(undef, p * q, m * n)
    for r1 in 1:p, c1 in 1:m
        a = A.entries[r1, c1]
        for r2 in 1:q, c2 in 1:n
            entries[tensor_pair_index(r1, r2, q), tensor_pair_index(c1, c2, n)] =
                pid_mul(R, a, B.entries[r2, c2])
        end
    end
    return ring_matrix(R, entries)
end

"""
    _pid_hcat(A::RingMatrix{E}, B::RingMatrix{E}) -> RingMatrix{E}

Horizontal concatenation `[A  B]` of two `RingMatrix{E}` with the same number of rows.
"""
function _pid_hcat(A::RingMatrix{E}, B::RingMatrix{E})::RingMatrix{E} where {E}
    A.nrows == B.nrows || throw(DimensionMismatch("Cannot hcat $(A.nrows)×$(A.ncols) and $(B.nrows)×$(B.ncols)."))
    entries = Matrix{E}(undef, A.nrows, A.ncols + B.ncols)
    for i in 1:A.nrows
        for j in 1:A.ncols
            entries[i, j] = A.entries[i, j]
        end
        for j in 1:B.ncols
            entries[i, A.ncols + j] = B.entries[i, j]
        end
    end
    return ring_matrix(A.ring, entries)
end

"""
    _pid_block_diag(A::RingMatrix{E}, B::RingMatrix{E}) -> RingMatrix{E}

Block diagonal matrix `diag(A, B)` of size `(r1 + r2) × (c1 + c2)`.
"""
function _pid_block_diag(A::RingMatrix{E}, B::RingMatrix{E})::RingMatrix{E} where {E}
    R = A.ring
    z = pid_zero(R)
    entries = fill(z, A.nrows + B.nrows, A.ncols + B.ncols)
    for i in 1:A.nrows, j in 1:A.ncols
        entries[i, j] = A.entries[i, j]
    end
    for i in 1:B.nrows, j in 1:B.ncols
        entries[A.nrows + i, A.ncols + j] = B.entries[i, j]
    end
    return ring_matrix(R, entries)
end

"""
    TensorVerificationResult

Structured result returned by independent Phase 5A verifiers.
"""
struct TensorVerificationResult
    verified::Bool
    status::Symbol       # :VERIFIED, :FAILED, :MISSING_EVIDENCE, :UNSUPPORTED, :RESOURCE_LIMIT
    evidence_tier::Symbol
    checks::Dict{Symbol, Bool}
    reason::String
    witness::Any
end

Base.show(io::IO, r::TensorVerificationResult) =
    print(io, "TensorVerificationResult(verified=$(r.verified), status=$(r.status), reason=$(repr(r.reason)))")

"""
    TensorProductEvidence

Immutable evidence record bound to the exact mathematical identities of the
factors, base ring, coordinate ordering, and construction witnesses.
"""
struct TensorProductEvidence
    evidence_id::UInt64
    kind::Symbol                      # :vector_space_tensor, :presented_pid_tensor, :symbolic_presentation
    evidence_tier::Symbol             # :EXACT_COMPUTATIONAL, :SYMBOLIC_ONLY, :UNVERIFIED
    left_id::UInt64
    right_id::UInt64
    ring_id::UInt64
    coord_order::Symbol
    num_generators::Int
    num_relations::Int
    relation_matrix_hash::UInt64
    snf_verified::Bool
    description::String
end

"""
    _p5a_pid_ring_id(R::EffectiveEuclideanDomain) -> UInt64

Stable identity hash for an `EffectiveEuclideanDomain`.
"""
function _p5a_pid_ring_id(R::EffectiveEuclideanDomain)::UInt64
    return hash((:EffectiveEuclideanDomain, R.contract.name, typeof(R)))
end

"""
    _p5a_presented_module_id(M::FinitelyPresentedModule) -> UInt64

Stable identity hash for a `FinitelyPresentedModule`, bound to its ring,
name, generator count, and relation matrix entries.
"""
function _p5a_presented_module_id(M::FinitelyPresentedModule)::UInt64
    return hash((:FinitelyPresentedModule, _p5a_pid_ring_id(M.ring), M.name, M.num_generators, M.relation_matrix.entries))
end

@inline _p5a_vec_eq(V::EffectiveVectorSpace, u, v)::Bool = (vector_eq(V, u, v) == :EQUAL)
@inline _p5a_dim(V::EffectiveVectorSpace)::Int = length(_p4d_default_basis(V))
@inline _p5a_lm_eq(f::EffectiveLinearMap, g::EffectiveLinearMap)::Bool = linear_maps_equal(f, g)
