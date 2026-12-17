# Algebra Phase 4D — Dual Spaces, Dual Bases, Dual Maps & Double Duals
#
# Mathematical contracts:
# - For a finite-dimensional vector space V over a field K with verified basis
#   B = (e_1, ..., e_n), the algebraic dual space V* = Hom_K(V, K) is a distinct
#   EffectiveVectorSpace with its own space_id (NEVER conflated with V even though
#   dim V* = dim V).
# - Dual basis B* = (e^1, ..., e^n) satisfies e^i(e_j) = delta^i_j, verified by
#   independent evaluation.
# - For T : V -> W, the algebraic dual map T* : W* -> V* is defined by
#   T*(phi) = phi ∘ T. In column coordinates its matrix is A^T (ordinary transpose),
#   NEVER conjugate transpose (which belongs to adjoints over sesquilinear forms).
# - Composition reverses direction: (S ∘ T)* = T* ∘ S*.
# - Double dual natural map J_V : V -> V**, J_V(v)(phi) = phi(v), is an isomorphism
#   ONLY when V is verified finite-dimensional; infinite-dimensional spaces are
#   never automatically declared reflexive.

# ---------------------------------------------------------------------------
# 1. Core Types
# ---------------------------------------------------------------------------

"""
    EffectiveLinearFunctional

An element `φ ∈ V* = Hom_K(V, K)` of the algebraic dual space of `V`, represented
either by exact coordinates with respect to a verified dual basis `B*` or by a
certified evaluation function.
"""
struct EffectiveLinearFunctional
    functional_id::UInt64
    name::String
    primal_space_id::UInt64
    dual_space_id::UInt64
    field::CoefficientDomain
    basis_id::UInt64
    coords::Vector{Any}               # coordinates in dual basis B* (length = dim V)
    eval_fn::Function                 # v ∈ V -> K
    qualification::Symbol             # :dual_basis_coords, :composed_dual, :verified_finite, :unverified_callback
    verified::Bool
end

Base.show(io::IO, φ::EffectiveLinearFunctional) =
    print(io, "EffectiveLinearFunctional($(φ.name), dim=$(length(φ.coords)), qual=$(φ.qualification))")

"""
    EffectiveDualSpace

The algebraic dual space `V* = Hom_K(V, K)` of a finite-dimensional
`EffectiveVectorSpace` `V` with respect to a verified basis `B` of `V`.
Carries an independent `EffectiveVectorSpace` (`space`) with its own `space_id`.
"""
struct EffectiveDualSpace
    dual_id::UInt64
    name::String
    primal::EffectiveVectorSpace
    primal_basis::VectorSpaceBasis
    space::EffectiveVectorSpace       # V* as a first-class EffectiveVectorSpace
    dual_basis::VectorSpaceBasis      # B* = (e^1, ..., e^n) in V*
    field::CoefficientDomain
    verified::Bool
end

Base.show(io::IO, Vstar::EffectiveDualSpace) =
    print(io, "EffectiveDualSpace($(Vstar.name) = ($(Vstar.primal.name))*, dim=$(length(Vstar.dual_basis)))")

# ---------------------------------------------------------------------------
# 2. Internal Helpers for Exact Matrix & Vector Arithmetic over CoefficientDomain
# ---------------------------------------------------------------------------

function _p4d_assert_fd_space(V::EffectiveVectorSpace, ctx::String)
    V.representation.is_global_finite ||
        throw(ArgumentError("$(ctx): '$(V.name)' is not verified finite-dimensional (rep kind=$(V.representation.kind))."))
    V.representation.global_dim !== nothing ||
        throw(ArgumentError("$(ctx): '$(V.name)' has no verified global dimension."))
    return V.representation.global_dim::Int
end

function _p4d_default_basis(V::EffectiveVectorSpace)::VectorSpaceBasis
    _p4d_assert_fd_space(V, "default_basis")
    return canonical_basis(V)
end

function _p4d_coords_in_basis(B::VectorSpaceBasis, v)::Vector{Any}
    cr = basis_coordinates(B, v)
    cr.status == :UNIQUE_COORDINATES ||
        throw(ArgumentError("Vector does not have unique coordinates in basis $(B.basis_id): $(cr.reason)"))
    return Any[c for c in cr.coordinates]
end

function _p4d_reconstruct_in_basis(B::VectorSpaceBasis, coords::AbstractVector)
    length(coords) == length(B) ||
        throw(DimensionMismatch("Coordinate length $(length(coords)) != basis length $(length(B))."))
    return linear_combination(B.space, coords, B.vectors)
end

function _p4d_mat_mul(d::CoefficientDomain, A::AbstractMatrix, B::AbstractMatrix)::Matrix{Any}
    m, k1 = size(A)
    k2, n = size(B)
    k1 == k2 || throw(DimensionMismatch("Matrix multiply mismatch: ($(m)×$(k1)) * ($(k2)×$(n))"))
    C = Matrix{Any}(undef, m, n)
    z = coeff_zero(d)
    for i in 1:m, j in 1:n
        acc = z
        for k in 1:k1
            acc = coeff_add(d, acc, coeff_mul(d, A[i, k], B[k, j]))
        end
        C[i, j] = acc
    end
    return C
end

function _p4d_mat_vec_mul(d::CoefficientDomain, A::AbstractMatrix, x::AbstractVector)::Vector{Any}
    m, n = size(A)
    length(x) == n || throw(DimensionMismatch("Matrix-vector multiply mismatch: ($(m)×$(n)) * $(length(x))"))
    y = Vector{Any}(undef, m)
    z = coeff_zero(d)
    for i in 1:m
        acc = z
        for j in 1:n
            acc = coeff_add(d, acc, coeff_mul(d, A[i, j], x[j]))
        end
        y[i] = acc
    end
    return y
end

function _p4d_mat_transpose(A::AbstractMatrix)::Matrix{Any}
    m, n = size(A)
    At = Matrix{Any}(undef, n, m)
    for i in 1:m, j in 1:n
        At[j, i] = A[i, j]
    end
    return At
end

function _p4d_mat_equal(d::CoefficientDomain, A::AbstractMatrix, B::AbstractMatrix)::Bool
    size(A) == size(B) || return false
    for i in axes(A, 1), j in axes(A, 2)
        coeff_equal(d, A[i, j], B[i, j]) || return false
    end
    return true
end

function _p4d_mat_inv(d::CoefficientDomain, A::AbstractMatrix)
    n, m = size(A)
    n == m || return (invertible=false, inverse=nothing, reason="Matrix is not square ($(n)×$(m)).")
    coeff_is_field(d) || return (invertible=false, inverse=nothing, reason="Domain $(coeff_domain_name(d)) is not a field.")
    if n == 0
        return (invertible=true, inverse=Matrix{Any}(undef, 0, 0), reason="0×0 matrix is trivially invertible.")
    end
    M = Matrix{Any}(undef, n, 2n)
    z = coeff_zero(d)
    o = coeff_one(d)
    for i in 1:n, j in 1:n
        M[i, j] = coeff_coerce(d, A[i, j])
        M[i, n + j] = (i == j) ? o : z
    end
    for col in 1:n
        piv = 0
        for row in col:n
            if !coeff_iszero(d, M[row, col])
                piv = row
                break
            end
        end
        if piv == 0
            return (invertible=false, inverse=nothing, reason="Matrix is singular (zero pivot at column $(col)).")
        end
        if piv != col
            for j in 1:(2n)
                M[col, j], M[piv, j] = M[piv, j], M[col, j]
            end
        end
        inv_pv = coeff_inv(d, M[col, col])
        for j in 1:(2n)
            M[col, j] = coeff_mul(d, M[col, j], inv_pv)
        end
        for row in 1:n
            row == col && continue
            if !coeff_iszero(d, M[row, col])
                factor = M[row, col]
                for j in 1:(2n)
                    M[row, j] = coeff_sub(d, M[row, j], coeff_mul(d, factor, M[col, j]))
                end
            end
        end
    end
    invA = Matrix{Any}(undef, n, n)
    for i in 1:n, j in 1:n
        invA[i, j] = M[i, n + j]
    end
    return (invertible=true, inverse=invA, reason="Exact Gauss-Jordan inverse computed.")
end

function _p4d_exact_linear_system(d::CoefficientDomain, A::AbstractMatrix, b::AbstractVector)
    m, n = size(A)
    A_typed = [coeff_coerce(d, A[i, j]) for i in 1:m, j in 1:n]
    b_typed = [coeff_coerce(d, b[i]) for i in 1:m]
    unknowns = ScalarUnknown[ScalarUnknown("x_$(j)", d) for j in 1:n]
    return ExactLinearSystem(d, A_typed, b_typed, unknowns, ScalarConstraint[], Dict{Symbol, Any}())
end

function _p4d_nullspace_basis(d::CoefficientDomain, A::AbstractMatrix)::Vector{Vector{Any}}
    m, n = size(A)
    n == 0 && return Vector{Vector{Any}}()
    z = coeff_zero(d)
    if m == 0
        o = coeff_one(d)
        return [Any[j == i ? o : z for j in 1:n] for i in 1:n]
    end
    b_zero = [z for _ in 1:m]
    sol = solve_exact_linear_system(_p4d_exact_linear_system(d, A, b_zero))
    sol.status in (:UNIQUE_SOLUTION, :INFINITELY_MANY_SOLUTIONS, :PARAMETRIZED_ALL_SOLUTIONS) ||
        throw(ErrorException("Exact nullspace solve failed: $(sol.status)"))
    return [Any[v[j] for j in 1:n] for v in sol.solution_space.nullspace_basis]
end

function _p4d_matrix_rank(d::CoefficientDomain, A::AbstractMatrix)::Int
    m, n = size(A)
    (m == 0 || n == 0) && return 0
    ns = _p4d_nullspace_basis(d, A)
    return n - length(ns)
end

# ---------------------------------------------------------------------------
# 3. Dual Space & Dual Basis Construction
# ---------------------------------------------------------------------------

function _make_functional(
        primal::EffectiveVectorSpace,
        primal_basis::VectorSpaceBasis,
        dual_space_id::UInt64,
        coords::Vector{Any};
        name::String = "φ",
        qualification::Symbol = :dual_basis_coords,
        verified::Bool = true)::EffectiveLinearFunctional
    d = primal.scalar_field.coeff_domain
    n = length(primal_basis)
    length(coords) == n || throw(DimensionMismatch("Functional coords length $(length(coords)) != dim $(n)."))
    coerced = Any[coeff_coerce(d, c) for c in coords]
    eval_fn = function (v)
        _assert_vector_in_space(primal, v, "evaluate $(name)")
        vc = _p4d_coords_in_basis(primal_basis, v)
        acc = coeff_zero(d)
        for i in 1:n
            acc = coeff_add(d, acc, coeff_mul(d, coerced[i], vc[i]))
        end
        return acc
    end
    fid = hash((:EffectiveLinearFunctional, primal.space_id, dual_space_id, primal_basis.basis_id, coerced))
    return EffectiveLinearFunctional(
        fid, name, primal.space_id, dual_space_id, d, primal_basis.basis_id,
        coerced, eval_fn, qualification, verified
    )
end

"""
    construct_dual_space(V::EffectiveVectorSpace; basis=nothing, name=nothing) -> EffectiveDualSpace

Constructs the algebraic dual space `V* = Hom_K(V, K)` of a finite-dimensional
`EffectiveVectorSpace` `V` with respect to a verified basis `basis` of `V`.
"""
function construct_dual_space(
        V::EffectiveVectorSpace;
        basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::Union{Nothing, String} = nothing)::EffectiveDualSpace
    _p4d_assert_fd_space(V, "construct_dual_space")
    B = basis === nothing ? _p4d_default_basis(V) : basis
    B.space.space_id == V.space_id ||
        throw(ArgumentError("Basis $(B.basis_id) does not belong to space '$(V.name)'."))
    B.scope == :full_space ||
        throw(ArgumentError("construct_dual_space requires a full-space basis (got scope=$(B.scope))."))

    d = V.scalar_field.coeff_domain
    n = length(B)
    nm = name === nothing ? "$(V.name)*" : name
    dual_id = hash((:EffectiveDualSpace, V.space_id, B.basis_id, nm))

    z = coeff_zero(d)
    o = coeff_one(d)
    zero_coords = Any[z for _ in 1:n]
    zero_func = _make_functional(V, B, dual_id, zero_coords; name="0_$(nm)")

    add_fn = (φ, ψ) -> begin
        (φ isa EffectiveLinearFunctional && ψ isa EffectiveLinearFunctional) ||
            throw(ArgumentError("Dual space addition requires EffectiveLinearFunctional arguments."))
        (φ.dual_space_id == dual_id && ψ.dual_space_id == dual_id) ||
            throw(ArgumentError("Functionals belong to different dual spaces."))
        c = Any[coeff_add(d, φ.coords[i], ψ.coords[i]) for i in 1:n]
        _make_functional(V, B, dual_id, c; name="($(φ.name)+$(ψ.name))")
    end
    neg_fn = φ -> begin
        φ isa EffectiveLinearFunctional || throw(ArgumentError("Expected EffectiveLinearFunctional."))
        φ.dual_space_id == dual_id || throw(ArgumentError("Functional belongs to a different dual space."))
        c = Any[coeff_neg(d, φ.coords[i]) for i in 1:n]
        _make_functional(V, B, dual_id, c; name="(-$(φ.name))")
    end
    scale_fn = (a, φ) -> begin
        φ isa EffectiveLinearFunctional || throw(ArgumentError("Expected EffectiveLinearFunctional."))
        φ.dual_space_id == dual_id || throw(ArgumentError("Functional belongs to a different dual space."))
        ac = coeff_coerce(d, a)
        c = Any[coeff_mul(d, ac, φ.coords[i]) for i in 1:n]
        _make_functional(V, B, dual_id, c; name="($(ac)·$(φ.name))")
    end
    eq_fn = (φ, ψ) -> begin
        (φ isa EffectiveLinearFunctional && ψ isa EffectiveLinearFunctional) || return false
        (φ.dual_space_id == dual_id && ψ.dual_space_id == dual_id) || return false
        for i in 1:n
            coeff_equal(d, φ.coords[i], ψ.coords[i]) || return false
        end
        return true
    end
    mem_fn = φ -> (φ isa EffectiveLinearFunctional && φ.dual_space_id == dual_id && length(φ.coords) == n)

    dual_basis_vecs = Any[]
    dual_basis_labels = String[]
    for i in 1:n
        ci = Any[(j == i ? o : z) for j in 1:n]
        lbl = "$(B.labels[i])*"
        push!(dual_basis_vecs, _make_functional(V, B, dual_id, ci; name=lbl))
        push!(dual_basis_labels, lbl)
    end

    coord_fn = φ -> begin
        mem_fn(φ) || throw(ArgumentError("Element is not in dual space '$(nm)'."))
        copy(φ.coords)
    end
    recon_fn = c -> _make_functional(V, B, dual_id, Any[coeff_coerce(d, x) for x in c]; name="φ")

    mod_Vstar = effective_left_module(
        V.scalar_field, nm;
        zero=zero_func, add=add_fn, neg=neg_fn, action=scale_fn,
        eq_decider=(a, b) -> (eq_fn(a, b) ? :EQUAL : :NOT_EQUAL),
        is_valid=mem_fn, verify=false
    )
    rep = global_basis_representation(dual_basis_vecs, coord_fn, recon_fn;
        basis_labels=dual_basis_labels,
        description="Canonical dual basis of $(V.name)* relative to basis $(B.basis_id)")
    Vstar_vs = effective_vector_space(mod_Vstar; name=nm, representation=rep)
    Bstar = canonical_basis(Vstar_vs)

    Vstar = EffectiveDualSpace(dual_id, nm, V, B, Vstar_vs, Bstar, d, false)
    chk = verify_dual_basis(Vstar)
    return EffectiveDualSpace(dual_id, nm, V, B, Vstar_vs, Bstar, d, chk.passed)
end

dual_basis(Vstar::EffectiveDualSpace)::VectorSpaceBasis = Vstar.dual_basis

"""
    construct_linear_functional(Vstar::EffectiveDualSpace, coords::AbstractVector; name="φ") -> EffectiveLinearFunctional

Constructs a linear functional `φ ∈ V*` from its dual-basis coordinates.
"""
function construct_linear_functional(
        Vstar::EffectiveDualSpace,
        coords::AbstractVector;
        name::String = "φ")::EffectiveLinearFunctional
    return _make_functional(Vstar.primal, Vstar.primal_basis, Vstar.dual_id,
        Any[c for c in coords]; name=name, qualification=:dual_basis_coords, verified=true)
end

"""
    reconstruct_functional(Vstar::EffectiveDualSpace, coords::AbstractVector; name="φ") -> EffectiveLinearFunctional
"""
reconstruct_functional(Vstar::EffectiveDualSpace, coords::AbstractVector; name::String = "φ") =
    construct_linear_functional(Vstar, coords; name=name)

"""
    functional_coordinates(Vstar::EffectiveDualSpace, φ::EffectiveLinearFunctional) -> Vector{Any}

Extracts the coordinates of `φ ∈ V*` in the dual basis `B*` by evaluating `φ(e_j)`
on each primal basis vector `e_j ∈ B`.
"""
function functional_coordinates(Vstar::EffectiveDualSpace, φ::EffectiveLinearFunctional)::Vector{Any}
    φ.dual_space_id == Vstar.dual_id ||
        throw(ArgumentError("Functional '$(φ.name)' does not belong to dual space '$(Vstar.name)'."))
    return Any[evaluate_functional(φ, ej) for ej in Vstar.primal_basis.vectors]
end

"""
    evaluate_functional(φ::EffectiveLinearFunctional, v)

Evaluates the linear functional `φ` at `v ∈ V`.
"""
function evaluate_functional(φ::EffectiveLinearFunctional, v)
    return φ.eval_fn(v)
end

(φ::EffectiveLinearFunctional)(v) = evaluate_functional(φ, v)

"""
    verify_dual_basis(Vstar::EffectiveDualSpace) -> NamedTuple

Independently verifies `e^i(e_j) = δ^i_j` for all `i, j ∈ 1..dim(V)`.
"""
function verify_dual_basis(Vstar::EffectiveDualSpace)
    d = Vstar.field
    n = length(Vstar.primal_basis)
    length(Vstar.dual_basis) == n ||
        return (passed=false, mismatches=[("dim", n, length(Vstar.dual_basis))],
            reason="Dual basis length does not match primal basis length.")
    z = coeff_zero(d)
    o = coeff_one(d)
    mismatches = Any[]
    for i in 1:n
        ei_star = Vstar.dual_basis.vectors[i]
        for j in 1:n
            ej = Vstar.primal_basis.vectors[j]
            val = evaluate_functional(ei_star, ej)
            expected = (i == j) ? o : z
            if !coeff_equal(d, val, expected)
                push!(mismatches, ((i, j), val, expected))
            end
        end
    end
    ok = isempty(mismatches)
    return (passed=ok, mismatches=mismatches,
        reason=ok ? "Verified e^i(e_j) = δ^i_j for all $(n)×$(n) pairs." :
                    "Dual basis Kronecker delta failed at $(length(mismatches)) entries.")
end

"""
    verify_linear_functional(Vstar::EffectiveDualSpace, φ::EffectiveLinearFunctional) -> NamedTuple

Independently verifies that `φ` belongs to `Vstar`, evaluates consistently with
its dual-basis coordinates on all primal basis vectors and pairwise sums, and maps `0_V ↦ 0_K`.
"""
function verify_linear_functional(Vstar::EffectiveDualSpace, φ::EffectiveLinearFunctional)
    φ.dual_space_id == Vstar.dual_id ||
        return (passed=false, reason="Functional dual_space_id mismatch.")
    φ.primal_space_id == Vstar.primal.space_id ||
        return (passed=false, reason="Functional primal_space_id mismatch.")
    d = Vstar.field
    V = Vstar.primal
    if !coeff_iszero(d, evaluate_functional(φ, V.underlying_module.zero))
        return (passed=false, reason="Functional does not map 0_V to 0_K.")
    end
    B = Vstar.primal_basis
    n = length(B)
    for i in 1:n
        val = evaluate_functional(φ, B.vectors[i])
        if !coeff_equal(d, val, φ.coords[i])
            return (passed=false, reason="Coordinate mismatch at basis vector $(i): φ(e_$(i))=$(val) != $(φ.coords[i]).")
        end
    end
    for i in 1:n, j in i:n
        u = B.vectors[i]
        v = B.vectors[j]
        lhs = evaluate_functional(φ, V.underlying_module.add(u, v))
        rhs = coeff_add(d, evaluate_functional(φ, u), evaluate_functional(φ, v))
        if !coeff_equal(d, lhs, rhs)
            return (passed=false, reason="Additivity failed on e_$(i) + e_$(j).")
        end
    end
    return (passed=true, reason="Functional verified against primal space, zero, basis coordinates, and additivity.")
end

# ---------------------------------------------------------------------------
# 4. Dual Maps T* : W* -> V*
# ---------------------------------------------------------------------------

"""
    EffectiveDualMap

The algebraic dual map `T* : W* → V*` of `T : V → W`, defined by `T*(φ) = φ ∘ T`.
"""
struct EffectiveDualMap
    name::String
    primal_map::EffectiveLinearMap
    domain_dual::EffectiveDualSpace   # W*
    codomain_dual::EffectiveDualSpace # V*
    linear_map::EffectiveLinearMap    # T* as an EffectiveLinearMap W* -> V*
    matrix::Matrix{Any}               # A^T (ordinary transpose of T's matrix)
    verified::Bool
end

Base.show(io::IO, Ts::EffectiveDualMap) =
    print(io, "EffectiveDualMap($(Ts.name): $(Ts.domain_dual.name) → $(Ts.codomain_dual.name))")

(Ts::EffectiveDualMap)(φ::EffectiveLinearFunctional) = Ts.linear_map(φ)

"""
    construct_dual_map(T::EffectiveLinearMap, Vstar::EffectiveDualSpace, Wstar::EffectiveDualSpace; name=nothing) -> EffectiveDualMap

Constructs the algebraic dual map `T* : W* → V*` with `T*(φ)(v) = φ(T(v))`.
Uses ordinary transpose `A^T` in dual bases (NEVER conjugate transpose).
"""
function construct_dual_map(
        T::EffectiveLinearMap,
        Vstar::EffectiveDualSpace,
        Wstar::EffectiveDualSpace;
        name::Union{Nothing, String} = nothing)::EffectiveDualMap
    _assert_certified_linear_map(T, "construct_dual_map")
    T.domain.space_id == Vstar.primal.space_id ||
        throw(ArgumentError("Domain of T ('$(T.domain.name)') does not match primal of V* ('$(Vstar.primal.name)')."))
    T.codomain.space_id == Wstar.primal.space_id ||
        throw(ArgumentError("Codomain of T ('$(T.codomain.name)') does not match primal of W* ('$(Wstar.primal.name)')."))

    d = Vstar.field
    A = linear_map_matrix(T; domain_basis=Vstar.primal_basis, codomain_basis=Wstar.primal_basis).matrix
    At = _p4d_mat_transpose(A)
    nm = name === nothing ? "$(T.name)*" : name

    apply_fn = φ -> begin
        φ isa EffectiveLinearFunctional || throw(ArgumentError("$(nm) expects an EffectiveLinearFunctional in $(Wstar.name)."))
        φ.dual_space_id == Wstar.dual_id || throw(ArgumentError("Functional does not belong to $(Wstar.name)."))
        new_coords = _p4d_mat_vec_mul(d, At, φ.coords)
        _make_functional(Vstar.primal, Vstar.primal_basis, Vstar.dual_id, new_coords;
            name="$(nm)($(φ.name))", qualification=:composed_dual, verified=true)
    end

    lmap = effective_linear_map(Wstar.space, Vstar.space, apply_fn;
        name=nm, qualification=:algebraic_derivation)
    Ts = EffectiveDualMap(nm, T, Wstar, Vstar, lmap, At, false)
    chk = verify_dual_map(Ts)
    return EffectiveDualMap(nm, T, Wstar, Vstar, lmap, At, chk.passed)
end

"""
    verify_dual_map(Ts::EffectiveDualMap) -> NamedTuple

Independently verifies `(T*(φ_i))(e_j) = φ_i(T(e_j))` on all dual basis functionals
`φ_i ∈ W*` and primal basis vectors `e_j ∈ V`.
"""
function verify_dual_map(Ts::EffectiveDualMap)
    d = Ts.codomain_dual.field
    T = Ts.primal_map
    BV = Ts.codomain_dual.primal_basis
    BW_star = Ts.domain_dual.dual_basis
    for (i, φ) in enumerate(BW_star.vectors)
        Tstar_φ = Ts(φ)
        for (j, ej) in enumerate(BV.vectors)
            lhs = evaluate_functional(Tstar_φ, ej)
            rhs = evaluate_functional(φ, T(ej))
            if !coeff_equal(d, lhs, rhs)
                return (passed=false,
                    reason="Dual map identity (T*φ)(v) = φ(Tv) failed at (φ_$(i), e_$(j)): $(lhs) != $(rhs).")
            end
        end
    end
    return (passed=true, reason="Verified (T*φ)(v) = φ(Tv) on all $(length(BW_star))×$(length(BV)) basis pairs.")
end

"""
    verify_dual_composition_reversal(S::EffectiveLinearMap, T::EffectiveLinearMap,
        Ustar::EffectiveDualSpace, Vstar::EffectiveDualSpace, Wstar::EffectiveDualSpace) -> NamedTuple

For `T : U → V` and `S : V → W`, independently verifies `(S ∘ T)* = T* ∘ S*` on all
dual basis functionals of `W*` and primal basis vectors of `U`.
"""
function verify_dual_composition_reversal(
        S::EffectiveLinearMap,
        T::EffectiveLinearMap,
        Ustar::EffectiveDualSpace,
        Vstar::EffectiveDualSpace,
        Wstar::EffectiveDualSpace)
    ST = compose_linear_maps(S, T; name="($(S.name)∘$(T.name))")
    ST_star = construct_dual_map(ST, Ustar, Wstar)
    S_star = construct_dual_map(S, Vstar, Wstar)
    T_star = construct_dual_map(T, Ustar, Vstar)
    d = Ustar.field
    for (i, φ) in enumerate(Wstar.dual_basis.vectors)
        lhs_φ = ST_star(φ)
        rhs_φ = T_star(S_star(φ))
        for (j, ej) in enumerate(Ustar.primal_basis.vectors)
            lhs = evaluate_functional(lhs_φ, ej)
            rhs = evaluate_functional(rhs_φ, ej)
            if !coeff_equal(d, lhs, rhs)
                return (passed=false, reason="(S∘T)* != T*∘S* at (φ_$(i), e_$(j)).")
            end
        end
    end
    return (passed=true, ST_star=ST_star, S_star=S_star, T_star=T_star,
        reason="Verified (S ∘ T)* = T* ∘ S* on all basis pairs.")
end

# ---------------------------------------------------------------------------
# 5. Double Dual & Natural Evaluation Map J_V : V -> V**
# ---------------------------------------------------------------------------

"""
    DoubleDualNaturalMap

The canonical evaluation map `J_V : V → V**`, defined by `J_V(v)(φ) = φ(v)`.
Distinguishes `is_defined`, `is_injective`, `is_surjective`, and `is_isomorphism`
(only established when `V` is verified finite-dimensional).
"""
struct DoubleDualNaturalMap
    name::String
    primal::EffectiveVectorSpace
    dual::EffectiveDualSpace
    double_dual::EffectiveDualSpace
    linear_map::EffectiveLinearMap
    is_defined::Bool
    is_injective::Bool
    is_surjective::Bool
    is_isomorphism::Bool
    verified::Bool
end

Base.show(io::IO, J::DoubleDualNaturalMap) =
    print(io, "DoubleDualNaturalMap($(J.name): $(J.primal.name) → $(J.double_dual.name), iso=$(J.is_isomorphism))")

(J::DoubleDualNaturalMap)(v) = J.linear_map(v)

"""
    construct_double_dual_natural_map(V::EffectiveVectorSpace; Vstar=nothing) -> DoubleDualNaturalMap

Constructs `V*`, `V**`, and the canonical map `J_V : V → V**` with `J_V(v)(φ) = φ(v)`.
Verifies isomorphism for finite-dimensional `V`.
"""
function construct_double_dual_natural_map(
        V::EffectiveVectorSpace;
        Vstar::Union{Nothing, EffectiveDualSpace} = nothing)::DoubleDualNaturalMap
    _p4d_assert_fd_space(V, "construct_double_dual_natural_map")
    Vs = Vstar === nothing ? construct_dual_space(V) : Vstar
    Vs.primal.space_id == V.space_id ||
        throw(ArgumentError("Provided Vstar does not match V."))
    Vss = construct_dual_space(Vs.space; basis=Vs.dual_basis, name="$(V.name)**")
    d = Vs.field

    apply_fn = v -> begin
        _assert_vector_in_space(V, v, "J_V")
        coords = Any[evaluate_functional(φ, v) for φ in Vs.dual_basis.vectors]
        _make_functional(Vs.space, Vs.dual_basis, Vss.dual_id, coords;
            name="J($(V.name))(v)", qualification=:algebraic_derivation, verified=true)
    end
    lmap = effective_linear_map(V, Vss.space, apply_fn;
        name="J_$(V.name)", qualification=:algebraic_derivation)

    # Independent verification: J_V(e_j)(e^i) == e^i(e_j) and matrix is invertible
    ok = true
    for ej in Vs.primal_basis.vectors
        Jv = lmap(ej)
        for ei_star in Vs.dual_basis.vectors
            if !coeff_equal(d, evaluate_functional(Jv, ei_star), evaluate_functional(ei_star, ej))
                ok = false
                break
            end
        end
        ok || break
    end
    A_J = linear_map_matrix(lmap; domain_basis=Vs.primal_basis, codomain_basis=Vss.dual_basis).matrix
    inv_res = _p4d_mat_inv(d, A_J)
    is_iso = ok && inv_res.invertible && V.representation.is_global_finite
    return DoubleDualNaturalMap("J_$(V.name)", V, Vs, Vss, lmap, true, is_iso, is_iso, is_iso, ok)
end

"""
    verify_double_dual_naturality(T::EffectiveLinearMap, J_V::DoubleDualNaturalMap, J_W::DoubleDualNaturalMap) -> NamedTuple

Independently verifies the naturality square `T** ∘ J_V = J_W ∘ T` on all primal basis vectors of `V`
and dual basis functionals of `W*`.
"""
function verify_double_dual_naturality(
        T::EffectiveLinearMap,
        J_V::DoubleDualNaturalMap,
        J_W::DoubleDualNaturalMap)
    T_star = construct_dual_map(T, J_V.dual, J_W.dual)
    T_star_star = construct_dual_map(T_star.linear_map, J_W.double_dual, J_V.double_dual;
        name="$(T.name)**")
    d = J_V.dual.field
    for (j, ej) in enumerate(J_V.dual.primal_basis.vectors)
        lhs_elt = T_star_star(J_V(ej))
        rhs_elt = J_W(T(ej))
        for (i, ψ) in enumerate(J_W.dual.dual_basis.vectors)
            lhs = evaluate_functional(lhs_elt, ψ)
            rhs = evaluate_functional(rhs_elt, ψ)
            if !coeff_equal(d, lhs, rhs)
                return (passed=false,
                    reason="Naturality T** ∘ J_V = J_W ∘ T failed at (e_$(j), ψ_$(i)): $(lhs) != $(rhs).")
            end
        end
    end
    return (passed=true, T_star=T_star, T_star_star=T_star_star,
        reason="Verified naturality T** ∘ J_V = J_W ∘ T on all basis pairs.")
end
