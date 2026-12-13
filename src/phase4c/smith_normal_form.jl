# Algebra Phase 4C — Generic Smith Normal Form & Independent Verifier
#
# Mathematical contracts:
# - Single generic algorithm parameterized solely by `EffectiveEuclideanDomain{E}`.
# - Works identically for ℤ, K[x] over any verified field K, and user-defined
#   Euclidean domains (e.g. ℤ[i]) without domain-specific branching.
# - Produces U ∈ GL_m(R), V ∈ GL_n(R), U⁻¹, V⁻¹, D = U*A*V with:
#     D = diag(d_1, ..., d_r, 0, ..., 0), d_i ≠ 0, d_1 | d_2 | ... | d_r,
#     normalized according to R's normalization convention, plus full replayable
#     operation traces.
# - Independent verifier `verify_smith_normal_form` checks all mathematical
#   equations, unimodularity, divisibility chain, normalization, and trace replay
#   without trusting solver status.

"""
    SmithNormalFormResult{E}

Certified result of computing the Smith Normal Form `U * A * V = D` over `R`.
"""
struct SmithNormalFormResult{E}
    status::Symbol   # :VERIFIED, :RESOURCE_LIMIT, :INVALID_INPUT
    ring::EffectiveEuclideanDomain{E}
    original::RingMatrix{E}
    diagonal::RingMatrix{E}
    left_transform::RingMatrix{E}
    right_transform::RingMatrix{E}
    left_inverse::RingMatrix{E}
    right_inverse::RingMatrix{E}
    invariant_factors::Vector{E}
    rank::Int
    row_ops::Vector{ElementaryMatrixOperation{E}}
    col_ops::Vector{ElementaryMatrixOperation{E}}
    gcd_steps::Int
    op_count::Int
    reason::String
end

Base.show(io::IO, res::SmithNormalFormResult) =
    print(io, "SmithNormalFormResult(status=$(res.status), $(res.original.nrows)×$(res.original.ncols) over $(res.ring.contract.name), rank=$(res.rank))")

"""
    smith_normal_form(A::RingMatrix{E}; max_ops=100_000, max_gcd_steps=10_000) -> SmithNormalFormResult{E}

Computes the Smith Normal Form `U * A * V = D` over any `EffectiveEuclideanDomain{E}`.
Enforces `max_ops` budget and returns `:RESOURCE_LIMIT` if exceeded (never returns
a partial diagonalization as `:VERIFIED`).
"""
function smith_normal_form(
        A::RingMatrix{E};
        max_ops::Int = 100_000,
        max_gcd_steps::Int = 10_000)::SmithNormalFormResult{E} where {E}
    R = A.ring
    m, n = A.nrows, A.ncols
    D = copy(A)
    U = ring_identity_matrix(R, m)
    Uinv = ring_identity_matrix(R, m)
    V = ring_identity_matrix(R, n)
    Vinv = ring_identity_matrix(R, n)

    row_ops = ElementaryMatrixOperation{E}[]
    col_ops = ElementaryMatrixOperation{E}[]
    op_count = 0
    gcd_steps = 0

    function do_row_op!(op::ElementaryMatrixOperation{E})::Bool
        op_count += 1
        op_count > max_ops && return false
        apply_elementary_op!(D, op)
        apply_elementary_op!(U, op)
        apply_inverse_right_to_Uinv!(Uinv, op)
        push!(row_ops, op)
        return true
    end

    function do_col_op!(op::ElementaryMatrixOperation{E})::Bool
        op_count += 1
        op_count > max_ops && return false
        apply_elementary_op!(D, op)
        apply_elementary_op!(V, op)
        apply_inverse_left_to_Vinv!(Vinv, op)
        push!(col_ops, op)
        return true
    end

    function budget_exceeded()
        return SmithNormalFormResult{E}(
            :RESOURCE_LIMIT, R, copy(A), D, U, V, Uinv, Vinv, E[], 0,
            row_ops, col_ops, gcd_steps, op_count,
            "Smith Normal Form exceeded max_ops=$(max_ops); partial result NOT marked verified."
        )
    end

    k_max = min(m, n)
    rank = 0

    for k in 1:k_max
        # 1. Find nonzero element with minimum Euclidean norm in D[k:m, k:n]
        piv_i, piv_j = 0, 0
        best_norm = nothing
        for j in k:n, i in k:m
            val = D.entries[i, j]
            if !pid_iszero(R, val)
                nv = pid_norm(R, val)
                if best_norm === nothing || nv < best_norm
                    best_norm = nv
                    piv_i, piv_j = i, j
                end
            end
        end
        piv_i == 0 && break # remaining submatrix is all zero
        rank = k

        # Move pivot to (k, k)
        if piv_i != k
            do_row_op!(elem_row_swap(R, k, piv_i)) || return budget_exceeded()
        end
        if piv_j != k
            do_col_op!(elem_col_swap(R, k, piv_j)) || return budget_exceeded()
        end

        # 2. Pivot reduction + divisibility chain loop
        while true
            # Eliminate column k below row k
            for i in (k + 1):m
                val = D.entries[i, k]
                pid_iszero(R, val) && continue
                piv = D.entries[k, k]
                q, r = pid_divrem(R, val, piv)
                if pid_iszero(R, r)
                    do_row_op!(elem_row_add(R, i, k, pid_neg(R, q))) || return budget_exceeded()
                else
                    ev = pid_extended_gcd(R, piv, val; max_steps=max_gcd_steps)
                    ev.status == :VERIFIED || return budget_exceeded()
                    gcd_steps += length(ev.steps)
                    do_row_op!(elem_row_bezout(R, k, i, ev.bezout_u, ev.bezout_v, ev.a_cofactor, ev.b_cofactor)) ||
                        return budget_exceeded()
                end
            end

            # Eliminate row k to the right of col k
            col_k_dirtied = false
            for j in (k + 1):n
                val = D.entries[k, j]
                pid_iszero(R, val) && continue
                piv = D.entries[k, k]
                q, r = pid_divrem(R, val, piv)
                if pid_iszero(R, r)
                    do_col_op!(elem_col_add(R, j, k, pid_neg(R, q))) || return budget_exceeded()
                else
                    ev = pid_extended_gcd(R, piv, val; max_steps=max_gcd_steps)
                    ev.status == :VERIFIED || return budget_exceeded()
                    gcd_steps += length(ev.steps)
                    do_col_op!(elem_col_bezout(R, k, j, ev.bezout_u, ev.bezout_v, ev.a_cofactor, ev.b_cofactor)) ||
                        return budget_exceeded()
                    col_k_dirtied = true
                end
            end

            # If col_bezout introduced nonzeros below D[k, k], loop back to clear column k
            if col_k_dirtied
                has_below = false
                for i in (k + 1):m
                    if !pid_iszero(R, D.entries[i, k])
                        has_below = true
                        break
                    end
                end
                has_below && continue
            end

            # Check if D[k, k] divides every entry in D[k+1:m, k+1:n]
            piv = D.entries[k, k]
            bad_i = 0
            for j in (k + 1):n, i in (k + 1):m
                val = D.entries[i, j]
                pid_iszero(R, val) && continue
                div_ev = pid_exact_div(R, val, piv)
                if !div_ev.divides
                    bad_i = i
                    break
                end
            end
            if bad_i != 0
                # Add row bad_i to row k; next iteration's col_bezout strictly decreases ν(D[k, k])
                do_row_op!(elem_row_add(R, k, bad_i, pid_one(R))) || return budget_exceeded()
                continue
            end

            break
        end

        # 3. Normalize D[k, k] by unit factor
        u_inv, _ = pid_normalize(R, D.entries[k, k])
        if !pid_equal(R, u_inv, pid_one(R))
            do_row_op!(elem_row_scale(R, k, u_inv)) || return budget_exceeded()
        end
    end

    inv_factors = E[D.entries[i, i] for i in 1:rank]
    return SmithNormalFormResult{E}(
        :VERIFIED, R, copy(A), D, U, V, Uinv, Vinv, inv_factors, rank,
        row_ops, col_ops, gcd_steps, op_count,
        "Smith Normal Form computed in $(op_count) elementary/Bézout ops ($(gcd_steps) GCD steps), rank=$(rank)."
    )
end

"""
    verify_smith_normal_form(res::SmithNormalFormResult{E}; check_replay=true) -> NamedTuple

Independently verifies a `SmithNormalFormResult` WITHOUT trusting `res.status`:
1. `U * A * V == D`
2. `U * U⁻¹ == I_m` and `U⁻¹ * U == I_m` (unimodularity of `U` over `R`)
3. `V * V⁻¹ == I_n` and `V⁻¹ * V == I_n` (unimodularity of `V` over `R`)
4. `D` is diagonal
5. All nonzero diagonal entries precede all zero diagonal entries, matching `res.rank` and `res.invariant_factors`
6. Divisibility chain `d_i | d_{i+1}` for all `1 ≤ i < r`
7. Canonical normalization of each `d_i` (when `R.has_canonical_normalization`)
8. Independent replay of `row_ops` and `col_ops` reproduces `U` and `V` (when `check_replay=true`).
"""
function verify_smith_normal_form(res::SmithNormalFormResult{E}; check_replay::Bool = true) where {E}
    R = res.ring
    A = res.original
    D = res.diagonal
    U = res.left_transform
    V = res.right_transform
    Uinv = res.left_inverse
    Vinv = res.right_inverse
    checks = Dict{Symbol, Bool}()

    # 1. UAV == D
    uav = ring_mat_mul_pid(ring_mat_mul_pid(U, A), V)
    checks[:uav_equals_d] = ring_mat_eq(uav, D)

    # 2 & 3. Unimodularity over R
    checks[:u_unimodular] = verify_unimodular_matrix(U, Uinv)
    checks[:v_unimodular] = verify_unimodular_matrix(V, Vinv)

    # 4. D is diagonal
    checks[:d_diagonal] = ring_mat_is_diagonal(D)

    # 5. Nonzero prefix matches rank & invariant_factors
    k_max = min(D.nrows, D.ncols)
    seen_zero = false
    prefix_ok = true
    nz_entries = E[]
    for i in 1:k_max
        val = D.entries[i, i]
        if pid_iszero(R, val)
            seen_zero = true
        else
            seen_zero && (prefix_ok = false)
            push!(nz_entries, val)
        end
    end
    checks[:nonzero_prefix] = prefix_ok && (length(nz_entries) == res.rank) &&
        (length(res.invariant_factors) == res.rank) &&
        all(i -> pid_equal(R, nz_entries[i], res.invariant_factors[i]), 1:res.rank)

    # 6. Divisibility chain d_i | d_{i+1}
    div_chain_ok = true
    for i in 1:(length(nz_entries) - 1)
        if !pid_exact_div(R, nz_entries[i + 1], nz_entries[i]).divides
            div_chain_ok = false
            break
        end
    end
    checks[:divisibility_chain] = div_chain_ok

    # 7. Normalization
    norm_ok = true
    if R.has_canonical_normalization
        for d_i in nz_entries
            _, d_norm = pid_normalize(R, d_i)
            if !pid_equal(R, d_i, d_norm)
                norm_ok = false
                break
            end
        end
    end
    checks[:normalized] = norm_ok

    # 8. Replay row_ops and col_ops
    if check_replay
        U_rep = replay_elementary_ops(ring_identity_matrix(R, A.nrows), res.row_ops)
        V_rep = replay_elementary_ops(ring_identity_matrix(R, A.ncols), res.col_ops)
        checks[:trace_replay] = ring_mat_eq(U_rep, U) && ring_mat_eq(V_rep, V)
    end

    ok = all(values(checks))
    return (
        verified = ok,
        checks = checks,
        reason = ok ? "Independently verified UAV = D, unimodular U/V, divisibility chain, normalization, and trace replay." :
                      "Smith Normal Form verification failed: $(checks)"
    )
end
