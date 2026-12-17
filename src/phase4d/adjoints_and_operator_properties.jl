# Algebra Phase 4D — Adjoint Maps, Degenerate Adjoint Solving, Operator Properties
# (Self-Adjoint, Skew-Adjoint, Normal, Isometry, Unitary, Orthogonal, Projection)
# & GEN4D Spectral Integration
#
# Mathematical contracts:
# - For T : V -> W with sesquilinear forms h_V on V (Gram G_V) and h_W on W (Gram G_W)
#   sharing the same verified involution σ:
#     h_W(T v, w) = h_V(v, T† w)   <=>   A† G_W = G_V A_adj.
#   When G_V is invertible: A_adj = G_V^{-1} A† G_W (unique adjoint).
#   When G_V is singular: solves G_V X = A† G_W column-by-column via GEN4C exact
#   solver, distinguishing :NO_ADJOINT, :NON_UNIQUE_ADJOINT, and :UNIQUE_ADJOINT.
# - Strictly distinguishes involution-transpose A† from the form-dependent adjoint
#   matrix A_adj = G_V^{-1} A† G_W.
# - Distinguishes isometric embedding (T† T = I_V, rectangular allowed) from unitary
#   isomorphism (T† T = I_V AND T T† = I_W).
# - Spectral integration with GEN4D `compute_spectrum`: ONLY passes a positive-definite
#   `InnerProductRealization` when the form is a verified positive-definite inner product.
#   For indefinite G-self-adjoint operators (e.g. A = [0 1; -1 0], G = diag(1, -1)),
#   refuses Hermitian real-spectrum strategy and uses GeneralMatrixSpectrum (yielding ±i).

# ---------------------------------------------------------------------------
# 1. Adjoint Map Construction (Nondegenerate & Degenerate)
# ---------------------------------------------------------------------------

"""
    AdjointMapResult

Result of computing the adjoint `T† : W → V` of `T : V → W` with respect to
`form_V` and `form_W`.
"""
struct AdjointMapResult
    status::Symbol                    # :UNIQUE_ADJOINT, :NON_UNIQUE_ADJOINT, :NO_ADJOINT, :INVALID_INPUT
    primal_map::EffectiveLinearMap
    adjoint_map::Union{Nothing, EffectiveLinearMap}
    primal_matrix::Matrix{Any}
    adjoint_matrix::Union{Nothing, Matrix{Any}}
    form_V::SesquilinearForm
    form_W::SesquilinearForm
    nullspace_witness::Union{Nothing, Vector{Vector{Any}}}
    verified::Bool
    reason::String
end

Base.show(io::IO, r::AdjointMapResult) =
    print(io, "AdjointMapResult($(r.primal_map.name)†, status=$(r.status), verified=$(r.verified))")

"""
    compute_adjoint(T::EffectiveLinearMap, form_V::SesquilinearForm, form_W::SesquilinearForm; name=nothing) -> AdjointMapResult

Computes the adjoint `T† : W → V` satisfying `h_W(T v, w) = h_V(v, T† w)`.
- Nondegenerate `form_V`: computes `A_adj = G_V^{-1} A† G_W` and independently verifies
  both `A† G_W = G_V A_adj` and `h_W(T e_i, f_j) = h_V(e_i, T† f_j)` on all basis pairs.
- Degenerate `form_V`: solves `G_V X = A† G_W` column-by-column via GEN4C exact solver,
  distinguishing `:NO_ADJOINT` from `:NON_UNIQUE_ADJOINT` (never falsely claiming uniqueness).
"""
function compute_adjoint(
        T::EffectiveLinearMap,
        form_V::SesquilinearForm,
        form_W::SesquilinearForm;
        name::Union{Nothing, String} = nothing)::AdjointMapResult
    _assert_certified_linear_map(T, "compute_adjoint")
    (form_V.is_same_space && form_W.is_same_space) ||
        throw(ArgumentError("compute_adjoint requires same-space forms on V and W."))
    T.domain.space_id == form_V.left_space.space_id ||
        throw(ArgumentError("Domain of T does not match form_V space."))
    T.codomain.space_id == form_W.left_space.space_id ||
        throw(ArgumentError("Codomain of T does not match form_W space."))
    form_V.involution.involution_id == form_W.involution.involution_id ||
        throw(ArgumentError("form_V and form_W must share the same verified involution."))

    d = form_V.field
    σ = form_V.involution
    BV = form_V.left_basis
    BW = form_W.left_basis
    A = linear_map_matrix(T; domain_basis=BV, codomain_basis=BW).matrix          # dim(W) × dim(V)
    Ad = involution_transpose(σ, A)              # dim(V) × dim(W)
    RHS = _p4d_mat_mul(d, Ad, form_W.gram)       # dim(V) × dim(W)
    GV = form_V.gram                             # dim(V) × dim(V)
    nm = name === nothing ? "$(T.name)†" : name

    inv_GV = _p4d_mat_inv(d, GV)
    if inv_GV.invertible
        A_adj = _p4d_mat_mul(d, inv_GV.inverse, RHS)
        apply_fn = w -> begin
            wc = _p4d_coords_in_basis(BW, w)
            _p4d_reconstruct_in_basis(BV, _p4d_mat_vec_mul(d, A_adj, wc))
        end
        lmap = effective_linear_map(T.codomain, T.domain, apply_fn;
            name=nm, qualification=:algebraic_derivation)

        # Independent verification: A† G_W == G_V A_adj AND h_W(T e_i, f_j) == h_V(e_i, T† f_j)
        mat_ok = _p4d_mat_equal(d, RHS, _p4d_mat_mul(d, GV, A_adj))
        form_ok = true
        for ei in BV.vectors, fj in BW.vectors
            lhs = evaluate_sesquilinear(form_W, T(ei), fj)
            rhs = evaluate_sesquilinear(form_V, ei, lmap(fj))
            if !coeff_equal(d, lhs, rhs)
                form_ok = false; break
            end
        end
        ok = mat_ok && form_ok
        return AdjointMapResult(
            :UNIQUE_ADJOINT, T, lmap, A, A_adj, form_V, form_W, nothing, ok,
            ok ? "Verified unique adjoint T†: A† G_W = G_V A_adj and h_W(Tv, w) = h_V(v, T†w)." :
                 "Adjoint verification failed."
        )
    end

    # Degenerate G_V: solve G_V X = RHS column-by-column
    m = length(BV)
    n = length(BW)
    GV_typed = [coeff_coerce(d, GV[i, j]) for i in 1:m, j in 1:m]
    X_part = Matrix{Any}(undef, m, n)
    ns_basis = nothing
    for j in 1:n
        b_col = [coeff_coerce(d, RHS[i, j]) for i in 1:m]
        sol = solve_exact_linear_system(_p4d_exact_linear_system(d, GV_typed, b_col))
        if sol.status == :NO_SOLUTION
            return AdjointMapResult(
                :NO_ADJOINT, T, nothing, A, nothing, form_V, form_W, nothing, true,
                "No adjoint exists: G_V X = A† G_W is inconsistent at column $(j)."
            )
        elseif !(sol.status in (:UNIQUE_SOLUTION, :INFINITELY_MANY_SOLUTIONS, :PARAMETRIZED_ALL_SOLUTIONS))
            return AdjointMapResult(
                :INVALID_INPUT, T, nothing, A, nothing, form_V, form_W, nothing, false,
                "Linear solve for degenerate adjoint returned status $(sol.status)."
            )
        end
        for i in 1:m
            X_part[i, j] = sol.solution_space.particular[i]
        end
        if ns_basis === nothing
            ns_basis = [Any[v[r] for r in 1:m] for v in sol.solution_space.nullspace_basis]
        end
    end
    # Since G_V is singular, ker(G_V) != 0, so solutions are non-unique (unless n == 0)
    if n == 0
        apply_fn = w -> T.domain.underlying_module.zero
        lmap = effective_linear_map(T.codomain, T.domain, apply_fn; name=nm, qualification=:algebraic_derivation)
        return AdjointMapResult(:UNIQUE_ADJOINT, T, lmap, A, X_part, form_V, form_W, nothing, true,
            "Trivial codomain dim 0: unique zero adjoint.")
    end
    return AdjointMapResult(
        :NON_UNIQUE_ADJOINT, T, nothing, A, X_part, form_V, form_W, ns_basis, true,
        "Adjoint exists (particular solution found) but is NOT unique because dim ker(G_V) = $(length(ns_basis)) > 0."
    )
end

compute_adjoint(T::EffectiveLinearMap, form_V::SesquilinearForm; name=nothing) =
    compute_adjoint(T, form_V, form_V; name=name)

compute_adjoint(T::EffectiveLinearMap, B_V::BilinearPairing, B_W::BilinearPairing; name=nothing) =
    compute_adjoint(T, as_sesquilinear(B_V), as_sesquilinear(B_W); name=name)

compute_adjoint(T::EffectiveLinearMap, B_V::BilinearPairing; name=nothing) =
    compute_adjoint(T, as_sesquilinear(B_V), as_sesquilinear(B_V); name=name)

# ---------------------------------------------------------------------------
# 2. Operator Property Classification
# ---------------------------------------------------------------------------

"""
    inspect_operator_adjoint_properties(T::EffectiveLinearMap, form_V::SesquilinearForm,
        form_W::SesquilinearForm = form_V) -> NamedTuple

Definition-driven classification of `T : V → W` with respect to `form_V, form_W`:
- `is_isometry`: `T† T = I_V` (equivalently `A† G_W A = G_V`, supports rectangular embeddings!)
- `is_unitary`: `is_isometry` AND `T T† = I_W` (requires `dim V == dim W`)
- `is_orthogonal_operator`: `is_unitary` with identity involution
- For endomorphisms (`V == W`, `form_V == form_W`):
  - `is_self_adjoint`: `T† = T`
  - `is_skew_adjoint`: `T† = -T`
  - `is_normal`: `T† T = T T†`
  - `is_projection`: `T² = T`
  - `is_orthogonal_projection`: `T² = T` AND `T† = T`
"""
function inspect_operator_adjoint_properties(
        T::EffectiveLinearMap,
        form_V::SesquilinearForm,
        form_W::SesquilinearForm = form_V)
    adj = compute_adjoint(T, form_V, form_W)
    adj.status == :UNIQUE_ADJOINT ||
        return (status=adj.status, adjoint_result=adj,
            is_self_adjoint=false, is_skew_adjoint=false, is_normal=false,
            is_isometry=false, is_unitary=false, is_orthogonal_operator=false,
            is_projection=false, is_orthogonal_projection=false,
            reason=adj.reason)

    d = form_V.field
    A = adj.primal_matrix
    A_adj = adj.adjoint_matrix
    nV = length(form_V.left_basis)
    nW = length(form_W.left_basis)
    o = coeff_one(d)
    z = coeff_zero(d)
    I_V = Matrix{Any}([i == j ? o : z for i in 1:nV, j in 1:nV])
    I_W = Matrix{Any}([i == j ? o : z for i in 1:nW, j in 1:nW])

    Aadj_A = _p4d_mat_mul(d, A_adj, A)
    A_Aadj = _p4d_mat_mul(d, A, A_adj)

    is_iso = _p4d_mat_equal(d, Aadj_A, I_V)
    is_uni = is_iso && (nV == nW) && _p4d_mat_equal(d, A_Aadj, I_W)
    is_orth = is_uni && form_V.involution.is_identity

    is_endo = (T.domain.space_id == T.codomain.space_id) && (form_V.form_id == form_W.form_id)
    is_sa = false
    is_skew = false
    is_norm = false
    is_proj = false
    is_oproj = false
    if is_endo
        is_sa = _p4d_mat_equal(d, A_adj, A)
        negA = Matrix{Any}([coeff_neg(d, A[i, j]) for i in 1:nV, j in 1:nV])
        is_skew = _p4d_mat_equal(d, A_adj, negA)
        is_norm = _p4d_mat_equal(d, Aadj_A, A_Aadj)
        is_proj = _p4d_mat_equal(d, _p4d_mat_mul(d, A, A), A)
        is_oproj = is_proj && is_sa
    end

    return (
        status = :VERIFIED,
        adjoint_result = adj,
        is_endomorphism = is_endo,
        is_self_adjoint = is_sa,
        is_skew_adjoint = is_skew,
        is_normal = is_norm,
        is_isometry = is_iso,
        is_unitary = is_uni,
        is_orthogonal_operator = is_orth,
        is_projection = is_proj,
        is_orthogonal_projection = is_oproj,
        reason = "Operator properties classified from verified adjoint T†."
    )
end

inspect_operator_adjoint_properties(T::EffectiveLinearMap, B_V::BilinearPairing, B_W::BilinearPairing = B_V) =
    inspect_operator_adjoint_properties(T, as_sesquilinear(B_V), as_sesquilinear(B_W))

# ---------------------------------------------------------------------------
# 3. GEN4D Spectral Integration (Positive-Definite Guarded!)
# ---------------------------------------------------------------------------

"""
    compute_form_operator_spectrum(T::EffectiveLinearMap, form_V::SesquilinearForm; exact_info=true, tol=1e-9) -> NamedTuple

Integrates Phase 4D form/adjoint evidence with GEN4D `compute_spectrum`:
- Qualifies `form_V` via `qualify_inner_product_space`.
- ONLY passes `gram = ips.gen4d_realization` to `compute_spectrum` when `form_V` is a
  verified positive-definite inner product.
- For indefinite G-self-adjoint operators (e.g. `A = [0 1; -1 0]`, `G = diag(1, -1)`),
  explicitly withholds the Hermitian real-spectrum strategy and runs general spectrum
  (correctly finding complex eigenvalues `±i`).
"""
function compute_form_operator_spectrum(
        T::EffectiveLinearMap,
        form_V::SesquilinearForm;
        exact_info::Bool = true,
        tol::Float64 = 1e-9)
    T.domain.space_id == T.codomain.space_id ||
        throw(ArgumentError("Spectrum requires an endomorphism T : V → V."))
    props = inspect_operator_adjoint_properties(T, form_V, form_V)
    ips_res = qualify_inner_product_space(form_V; tol=tol)
    d = form_V.field
    n = length(form_V.left_basis)

    A_any = linear_map_matrix(T; domain_basis=form_V.left_basis, codomain_basis=form_V.left_basis).matrix
    A_typed = d isa RationalDomain ?
        Matrix{Rational{BigInt}}([coeff_coerce(d, A_any[i, j]) for i in 1:n, j in 1:n]) :
        [coeff_coerce(d, A_any[i, j]) for i in 1:n, j in 1:n]

    gram_for_gen4d = (ips_res.status == :VERIFIED_INNER_PRODUCT) ?
        ips_res.inner_product_space.gen4d_realization : nothing

    spec = compute_spectrum(A_typed; domain=d, gram=gram_for_gen4d, exact_info=exact_info, tol=tol)
    return (
        spectrum = spec,
        operator_properties = props,
        inner_product_qualification = ips_res.status,
        used_positive_definite_gram = gram_for_gen4d !== nothing,
        reason = gram_for_gen4d !== nothing ?
            "Passed verified positive-definite InnerProductRealization to GEN4D compute_spectrum." :
            "Form is not a verified positive-definite inner product ($(ips_res.status)); withheld Hermitian real-spectrum strategy."
    )
end

compute_form_operator_spectrum(T::EffectiveLinearMap, B_V::BilinearPairing; exact_info::Bool = true, tol::Float64 = 1e-9) =
    compute_form_operator_spectrum(T, as_sesquilinear(B_V); exact_info=exact_info, tol=tol)
