# Algebra Phase 4C — Matrices over Effective PIDs & Unimodular Matrix Operations
#
# Mathematical contracts:
# - Column convention on commutative PIDs: A ∈ M_{m×n}(R) represents R^n → R^m.
# - Every elementary operation (row/col swap, row/col add, row/col unit scale,
#   and 2×2 unimodular Bézout transform) is strictly over R and carries an exact
#   inverse over R.
# - Scaling by a non-unit or silent lifting to Frac(R) is strictly forbidden.

"""
    RingMatrix{E}

An `m × n` matrix over an `EffectiveEuclideanDomain{E}` using column convention
`A : R^n → R^m`.
"""
struct RingMatrix{E}
    ring::EffectiveEuclideanDomain{E}
    nrows::Int
    ncols::Int
    entries::Matrix{E}
end

Base.size(A::RingMatrix) = (A.nrows, A.ncols)
Base.size(A::RingMatrix, d::Int) = d == 1 ? A.nrows : (d == 2 ? A.ncols : 1)
Base.getindex(A::RingMatrix, i::Int, j::Int) = A.entries[i, j]
Base.copy(A::RingMatrix{E}) where {E} = RingMatrix{E}(A.ring, A.nrows, A.ncols, copy(A.entries))
Base.show(io::IO, A::RingMatrix) =
    print(io, "RingMatrix($(A.nrows)×$(A.ncols) over $(A.ring.contract.name))")

function ring_matrix(R::EffectiveEuclideanDomain{E}, M::AbstractMatrix)::RingMatrix{E} where {E}
    m, n = size(M)
    entries = Matrix{E}(undef, m, n)
    for j in 1:n, i in 1:m
        entries[i, j] = pid_coerce(R, M[i, j])
    end
    return RingMatrix{E}(R, m, n, entries)
end

function ring_zero_matrix(R::EffectiveEuclideanDomain{E}, m::Int, n::Int)::RingMatrix{E} where {E}
    (m >= 0 && n >= 0) || throw(ArgumentError("Matrix dimensions must be non-negative, got ($m, $n)."))
    z = pid_zero(R)
    entries = Matrix{E}(undef, m, n)
    fill!(entries, z)
    return RingMatrix{E}(R, m, n, entries)
end

function ring_identity_matrix(R::EffectiveEuclideanDomain{E}, n::Int)::RingMatrix{E} where {E}
    n >= 0 || throw(ArgumentError("Matrix dimension must be non-negative, got $n."))
    A = ring_zero_matrix(R, n, n)
    o = pid_one(R)
    for i in 1:n
        A.entries[i, i] = o
    end
    return A
end

function ring_diag_matrix(R::EffectiveEuclideanDomain{E}, diag_elems::AbstractVector, m::Int = length(diag_elems), n::Int = length(diag_elems))::RingMatrix{E} where {E}
    A = ring_zero_matrix(R, m, n)
    k = min(length(diag_elems), m, n)
    for i in 1:k
        A.entries[i, i] = pid_coerce(R, diag_elems[i])
    end
    return A
end

function ring_mat_eq(A::RingMatrix{E}, B::RingMatrix{E})::Bool where {E}
    _assert_same_pid(A.ring, B.ring, "ring_mat_eq")
    (A.nrows == B.nrows && A.ncols == B.ncols) || return false
    R = A.ring
    for j in 1:A.ncols, i in 1:A.nrows
        pid_equal(R, A.entries[i, j], B.entries[i, j]) || return false
    end
    return true
end

function ring_mat_is_zero(A::RingMatrix{E})::Bool where {E}
    R = A.ring
    for j in 1:A.ncols, i in 1:A.nrows
        pid_iszero(R, A.entries[i, j]) || return false
    end
    return true
end

function ring_mat_is_identity(A::RingMatrix{E})::Bool where {E}
    A.nrows == A.ncols || return false
    R = A.ring
    o = pid_one(R)
    for j in 1:A.ncols, i in 1:A.nrows
        if i == j
            pid_equal(R, A.entries[i, j], o) || return false
        else
            pid_iszero(R, A.entries[i, j]) || return false
        end
    end
    return true
end

function ring_mat_is_diagonal(A::RingMatrix{E})::Bool where {E}
    R = A.ring
    for j in 1:A.ncols, i in 1:A.nrows
        if i != j && !pid_iszero(R, A.entries[i, j])
            return false
        end
    end
    return true
end

function ring_mat_mul_pid(A::RingMatrix{E}, B::RingMatrix{E})::RingMatrix{E} where {E}
    _assert_same_pid(A.ring, B.ring, "ring_mat_mul_pid")
    A.ncols == B.nrows ||
        throw(DimensionMismatch("Cannot multiply $(A.nrows)×$(A.ncols) by $(B.nrows)×$(B.ncols)."))
    R = A.ring
    C = ring_zero_matrix(R, A.nrows, B.ncols)
    for j in 1:B.ncols, i in 1:A.nrows
        s = pid_zero(R)
        for k in 1:A.ncols
            s = pid_add(R, s, pid_mul(R, A.entries[i, k], B.entries[k, j]))
        end
        C.entries[i, j] = s
    end
    return C
end

function ring_mat_vec_mul(A::RingMatrix{E}, v::AbstractVector)::Vector{E} where {E}
    length(v) == A.ncols ||
        throw(DimensionMismatch("Matrix $(A.nrows)×$(A.ncols) cannot act on vector of length $(length(v))."))
    R = A.ring
    vc = E[pid_coerce(R, x) for x in v]
    out = Vector{E}(undef, A.nrows)
    for i in 1:A.nrows
        s = pid_zero(R)
        for j in 1:A.ncols
            s = pid_add(R, s, pid_mul(R, A.entries[i, j], vc[j]))
        end
        out[i] = s
    end
    return out
end

function ring_mat_add(A::RingMatrix{E}, B::RingMatrix{E})::RingMatrix{E} where {E}
    _assert_same_pid(A.ring, B.ring, "ring_mat_add")
    (A.nrows == B.nrows && A.ncols == B.ncols) || throw(DimensionMismatch("Matrix sizes must match."))
    R = A.ring
    C = ring_zero_matrix(R, A.nrows, A.ncols)
    for j in 1:A.ncols, i in 1:A.nrows
        C.entries[i, j] = pid_add(R, A.entries[i, j], B.entries[i, j])
    end
    return C
end

function ring_mat_sub(A::RingMatrix{E}, B::RingMatrix{E})::RingMatrix{E} where {E}
    _assert_same_pid(A.ring, B.ring, "ring_mat_sub")
    (A.nrows == B.nrows && A.ncols == B.ncols) || throw(DimensionMismatch("Matrix sizes must match."))
    R = A.ring
    C = ring_zero_matrix(R, A.nrows, A.ncols)
    for j in 1:A.ncols, i in 1:A.nrows
        C.entries[i, j] = pid_sub(R, A.entries[i, j], B.entries[i, j])
    end
    return C
end

# ---------------------------------------------------------------------------
# Elementary & 2×2 Unimodular Bézout Operations
# ---------------------------------------------------------------------------

const VALID_ELEM_OP_KINDS = (
    :row_swap, :col_swap,
    :row_add, :col_add,
    :row_scale, :col_scale,
    :row_bezout, :col_bezout,
)

"""
    ElementaryMatrixOperation{E}

A single unimodular row or column operation over `R`:
- `:row_swap` / `:col_swap`: swap index `i` and `j`
- `:row_add` / `:col_add`: `row[i] += c1 * row[j]` (or `col[i] += c1 * col[j]`)
- `:row_scale` / `:col_scale`: `row[i] *= c1` where `c1` is a unit with inverse `c2`
- `:row_bezout` / `:col_bezout`: 2×2 unimodular Bézout block on `(i, j)` with
  matrix `[c1 c2; -c4 c3]` where `c1*c3 + c2*c4 == 1` (det = 1).
"""
struct ElementaryMatrixOperation{E}
    kind::Symbol
    i::Int
    j::Int
    c1::E
    c2::E
    c3::E
    c4::E
end

function elem_row_swap(R::EffectiveEuclideanDomain{E}, i::Int, j::Int) where {E}
    z = pid_zero(R)
    return ElementaryMatrixOperation{E}(:row_swap, i, j, z, z, z, z)
end

function elem_col_swap(R::EffectiveEuclideanDomain{E}, i::Int, j::Int) where {E}
    z = pid_zero(R)
    return ElementaryMatrixOperation{E}(:col_swap, i, j, z, z, z, z)
end

function elem_row_add(R::EffectiveEuclideanDomain{E}, target::Int, source::Int, coeff::E) where {E}
    target != source || throw(ArgumentError("row_add requires target != source."))
    z = pid_zero(R)
    return ElementaryMatrixOperation{E}(:row_add, target, source, coeff, z, z, z)
end

function elem_col_add(R::EffectiveEuclideanDomain{E}, target::Int, source::Int, coeff::E) where {E}
    target != source || throw(ArgumentError("col_add requires target != source."))
    z = pid_zero(R)
    return ElementaryMatrixOperation{E}(:col_add, target, source, coeff, z, z, z)
end

function elem_row_scale(R::EffectiveEuclideanDomain{E}, i::Int, unit::E) where {E}
    u_inv = pid_unit_inv(R, unit) # enforces unit!
    z = pid_zero(R)
    return ElementaryMatrixOperation{E}(:row_scale, i, i, unit, u_inv, z, z)
end

function elem_col_scale(R::EffectiveEuclideanDomain{E}, i::Int, unit::E) where {E}
    u_inv = pid_unit_inv(R, unit) # enforces unit!
    z = pid_zero(R)
    return ElementaryMatrixOperation{E}(:col_scale, i, i, unit, u_inv, z, z)
end

"""
    elem_row_bezout(R, i, j, u, v, a_cof, b_cof) -> ElementaryMatrixOperation{E}

Left-multiplication by 2×2 unimodular matrix `E = [u v; -b_cof a_cof]` on rows `(i, j)`.
Requires `u * a_cof + v * b_cof == 1` (so `det(E) = 1` and `E⁻¹ = [a_cof -v; b_cof u]`).
"""
function elem_row_bezout(R::EffectiveEuclideanDomain{E}, i::Int, j::Int, u::E, v::E, a_cof::E, b_cof::E) where {E}
    i != j || throw(ArgumentError("row_bezout requires i != j."))
    det = pid_add(R, pid_mul(R, u, a_cof), pid_mul(R, v, b_cof))
    pid_equal(R, det, pid_one(R)) ||
        throw(ArgumentError("row_bezout matrix is not unimodular: det = $(R.format_fn(det)) != 1."))
    return ElementaryMatrixOperation{E}(:row_bezout, i, j, u, v, a_cof, b_cof)
end

"""
    elem_col_bezout(R, i, j, u, v, a_cof, b_cof) -> ElementaryMatrixOperation{E}

Right-multiplication by 2×2 unimodular matrix `E = [u -b_cof; v a_cof]` on columns `(i, j)`.
Maps `[a, b] * E = [u*a + v*b, -b_cof*a + a_cof*b] = [d, 0]`.
Requires `u * a_cof + v * b_cof == 1`.
"""
function elem_col_bezout(R::EffectiveEuclideanDomain{E}, i::Int, j::Int, u::E, v::E, a_cof::E, b_cof::E) where {E}
    i != j || throw(ArgumentError("col_bezout requires i != j."))
    det = pid_add(R, pid_mul(R, u, a_cof), pid_mul(R, v, b_cof))
    pid_equal(R, det, pid_one(R)) ||
        throw(ArgumentError("col_bezout matrix is not unimodular: det = $(R.format_fn(det)) != 1."))
    return ElementaryMatrixOperation{E}(:col_bezout, i, j, u, v, a_cof, b_cof)
end

"""
    apply_elementary_op!(A::RingMatrix{E}, op::ElementaryMatrixOperation{E}) -> RingMatrix{E}

Applies a row or column unimodular operation in-place to `A`.
"""
function apply_elementary_op!(A::RingMatrix{E}, op::ElementaryMatrixOperation{E})::RingMatrix{E} where {E}
    R = A.ring
    M = A.entries
    m, n = A.nrows, A.ncols
    if op.kind == :row_swap
        op.i == op.j && return A
        for col in 1:n
            M[op.i, col], M[op.j, col] = M[op.j, col], M[op.i, col]
        end
    elseif op.kind == :col_swap
        op.i == op.j && return A
        for row in 1:m
            M[row, op.i], M[row, op.j] = M[row, op.j], M[row, op.i]
        end
    elseif op.kind == :row_add
        for col in 1:n
            M[op.i, col] = pid_add(R, M[op.i, col], pid_mul(R, op.c1, M[op.j, col]))
        end
    elseif op.kind == :col_add
        for row in 1:m
            M[row, op.i] = pid_add(R, M[row, op.i], pid_mul(R, op.c1, M[row, op.j]))
        end
    elseif op.kind == :row_scale
        for col in 1:n
            M[op.i, col] = pid_mul(R, op.c1, M[op.i, col])
        end
    elseif op.kind == :col_scale
        for row in 1:m
            M[row, op.i] = pid_mul(R, op.c1, M[row, op.i])
        end
    elseif op.kind == :row_bezout
        u, v, a_cof, b_cof = op.c1, op.c2, op.c3, op.c4
        neg_b = pid_neg(R, b_cof)
        for col in 1:n
            x = M[op.i, col]
            y = M[op.j, col]
            M[op.i, col] = pid_add(R, pid_mul(R, u, x), pid_mul(R, v, y))
            M[op.j, col] = pid_add(R, pid_mul(R, neg_b, x), pid_mul(R, a_cof, y))
        end
    elseif op.kind == :col_bezout
        u, v, a_cof, b_cof = op.c1, op.c2, op.c3, op.c4
        neg_b = pid_neg(R, b_cof)
        for row in 1:m
            x = M[row, op.i]
            y = M[row, op.j]
            M[row, op.i] = pid_add(R, pid_mul(R, u, x), pid_mul(R, v, y))
            M[row, op.j] = pid_add(R, pid_mul(R, neg_b, x), pid_mul(R, a_cof, y))
        end
    else
        throw(ArgumentError("Unknown elementary operation kind: $(op.kind)"))
    end
    return A
end

"""
    apply_inverse_right_to_Uinv!(Uinv::RingMatrix{E}, row_op::ElementaryMatrixOperation{E})

If `U_new = E * U_old`, then `U_new⁻¹ = U_old⁻¹ * E⁻¹`.
Applies `E⁻¹` on the RIGHT of `Uinv` in-place.
"""
function apply_inverse_right_to_Uinv!(Uinv::RingMatrix{E}, op::ElementaryMatrixOperation{E})::RingMatrix{E} where {E}
    R = Uinv.ring
    if op.kind == :row_swap
        return apply_elementary_op!(Uinv, elem_col_swap(R, op.i, op.j))
    elseif op.kind == :row_add
        # E adds c*row[j] to row[i]; E⁻¹ adds (-c)*row[j] to row[i].
        # Right-mult by E⁻¹ adds (-c)*col[i] to col[j]!
        return apply_elementary_op!(Uinv, elem_col_add(R, op.j, op.i, pid_neg(R, op.c1)))
    elseif op.kind == :row_scale
        return apply_elementary_op!(Uinv, elem_col_scale(R, op.i, op.c2))
    elseif op.kind == :row_bezout
        # E = [u v; -b' a'], E⁻¹ = [a' -v; b' u].
        # Right-mult on cols (i, j) by [a' -v; b' u]:
        #   new_col_i = a'*col_i + b'*col_j
        #   new_col_j = -v*col_i + u*col_j
        # In col_bezout(i, j, u', v', a'', b''):
        #   new_col_i = u'*col_i + v'*col_j, new_col_j = -b''*col_i + a''*col_j
        # So u' = a_cof, v' = b_cof, a'' = u, b'' = v!
        return apply_elementary_op!(Uinv, elem_col_bezout(R, op.i, op.j, op.c3, op.c4, op.c1, op.c2))
    else
        throw(ArgumentError("Expected row operation for Uinv update, got $(op.kind)."))
    end
end

"""
    apply_inverse_left_to_Vinv!(Vinv::RingMatrix{E}, col_op::ElementaryMatrixOperation{E})

If `V_new = V_old * E`, then `V_new⁻¹ = E⁻¹ * V_old⁻¹`.
Applies `E⁻¹` on the LEFT of `Vinv` in-place.
"""
function apply_inverse_left_to_Vinv!(Vinv::RingMatrix{E}, op::ElementaryMatrixOperation{E})::RingMatrix{E} where {E}
    R = Vinv.ring
    if op.kind == :col_swap
        return apply_elementary_op!(Vinv, elem_row_swap(R, op.i, op.j))
    elseif op.kind == :col_add
        # Right-mult by E adds c*col[j] to col[i]; E⁻¹ has -c at (j, i).
        # Left-mult by E⁻¹ adds (-c)*row[i] to row[j]!
        return apply_elementary_op!(Vinv, elem_row_add(R, op.j, op.i, pid_neg(R, op.c1)))
    elseif op.kind == :col_scale
        return apply_elementary_op!(Vinv, elem_row_scale(R, op.i, op.c2))
    elseif op.kind == :col_bezout
        # Right-mult by E = [u -b'; v a'] => E⁻¹ = [a' b'; -v u].
        # Left-mult by E⁻¹ on rows (i, j):
        #   new_row_i = a'*row_i + b'*row_j
        #   new_row_j = -v*row_i + u*row_j
        # In row_bezout(i, j, u', v', a'', b''): u' = a_cof, v' = b_cof, a'' = u, b'' = v!
        return apply_elementary_op!(Vinv, elem_row_bezout(R, op.i, op.j, op.c3, op.c4, op.c1, op.c2))
    else
        throw(ArgumentError("Expected col operation for Vinv update, got $(op.kind)."))
    end
end

"""
    replay_elementary_ops(A::RingMatrix{E}, ops::Vector{ElementaryMatrixOperation{E}}) -> RingMatrix{E}

Independently replays a sequence of elementary operations on a fresh copy of `A`.
"""
function replay_elementary_ops(A::RingMatrix{E}, ops::Vector{ElementaryMatrixOperation{E}})::RingMatrix{E} where {E}
    B = copy(A)
    for op in ops
        apply_elementary_op!(B, op)
    end
    return B
end

"""
    verify_unimodular_matrix(U::RingMatrix{E}, Uinv::RingMatrix{E}) -> Bool

Independently verifies `U * Uinv == I` and `Uinv * U == I` over `R`.
"""
function verify_unimodular_matrix(U::RingMatrix{E}, Uinv::RingMatrix{E})::Bool where {E}
    (U.nrows == U.ncols && Uinv.nrows == Uinv.ncols && U.nrows == Uinv.nrows) || return false
    return ring_mat_is_identity(ring_mat_mul_pid(U, Uinv)) &&
           ring_mat_is_identity(ring_mat_mul_pid(Uinv, U))
end
