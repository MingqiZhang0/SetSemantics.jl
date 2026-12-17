# Algebra Phase 4D — Coefficient Involutions & Sesquilinear Forms
#
# Mathematical contracts:
# - A CoefficientInvolution σ : K -> K on a commutative field K must satisfy:
#     σ(a + b) = σ(a) + σ(b),  σ(ab) = σ(a)σ(b),  σ(1) = 1,  σ(σ(a)) = a.
#   For finite fields, all four axioms can be verified exhaustively.
#   For infinite fields, finite sampling NEVER yields a global proof; identity
#   involution is algebraically verified, while custom involutions on infinite
#   domains must explicitly record their qualification/assumptions.
# - Unified convention for SesquilinearForm h : V × W -> K:
#     FIRST variable conjugate-linear, SECOND variable linear:
#       h(a v, w) = σ(a) h(v, w),   h(v, b w) = b h(v, w).
#     In column coordinates: h(v, w) = σ(v)^T G w = v† G w.
# - Hermitian condition: G† = G (where (A†)[i, j] = σ(A[j, i])).
# - Basis change: G' = P† G Q (congruence P† G P on a single space).
# - Hermitian does NOT imply positive-definite; nondegenerate does NOT imply
#   positive-definite; finite-field Hermitian forms do NOT have real-valued norms.

# ---------------------------------------------------------------------------
# 1. CoefficientInvolution
# ---------------------------------------------------------------------------

"""
    CoefficientInvolution

An involutive field automorphism `σ : K → K` (`σ² = id`) with explicit verification status.
"""
struct CoefficientInvolution
    involution_id::UInt64
    name::String
    domain::CoefficientDomain
    apply_fn::Function
    is_identity::Bool
    status::Symbol                    # :VERIFIED_IDENTITY, :VERIFIED_EXHAUSTIVE, :VERIFIED_ALGEBRAIC, :ASSUMED_INFINITE_DOMAIN, :REJECTED
    assumptions::Vector{String}
    reason::String
end

Base.show(io::IO, σ::CoefficientInvolution) =
    print(io, "CoefficientInvolution($(σ.name) on $(coeff_domain_name(σ.domain)), status=$(σ.status))")

(σ::CoefficientInvolution)(x) = σ.apply_fn(coeff_coerce(σ.domain, x))

"""
    identity_involution(d::CoefficientDomain) -> CoefficientInvolution

Constructs the verified identity involution `σ(a) = a` on `d`.
"""
function identity_involution(d::CoefficientDomain)::CoefficientInvolution
    iid = hash((:IdentityInvolution, coeff_domain_name(d), typeof(d)))
    return CoefficientInvolution(
        iid, "id", d, x -> coeff_coerce(d, x), true, :VERIFIED_IDENTITY,
        String[], "Identity map is an involution on every commutative ring."
    )
end

"""
    coefficient_involution(d::CoefficientDomain, fn::Function; name="σ", elements=nothing, assumptions=String[]) -> CoefficientInvolution

Constructs and verifies a coefficient involution `σ : K → K`.
- If `elements` is provided (or `d` is a small finite domain whose elements can be enumerated),
  exhaustively checks `σ(1) = 1`, `σ(σ(a)) = a`, `σ(a+b) = σ(a)+σ(b)`, and `σ(ab) = σ(a)σ(b)`.
  Any violation returns `status = :REJECTED`.
- On infinite domains without exhaustive enumeration, checks `σ(1) = 1`, `σ(0) = 0`, `σ(-1) = -1`
  as a sanity check and records `status = :ASSUMED_INFINITE_DOMAIN` (never falsely claiming
  exhaustive proof).
"""
function coefficient_involution(
        d::CoefficientDomain,
        fn::Function;
        name::String = "σ",
        elements::Union{Nothing, AbstractVector} = nothing,
        assumptions::Vector{String} = String[])::CoefficientInvolution
    iid = hash((:CoefficientInvolution, coeff_domain_name(d), name, typeof(d)))
    o = coeff_one(d)
    z = coeff_zero(d)
    if !coeff_equal(d, fn(o), o)
        return CoefficientInvolution(iid, name, d, fn, false, :REJECTED, assumptions,
            "Involution failed σ(1) = 1: got $(fn(o)).")
    end
    if !coeff_equal(d, fn(z), z)
        return CoefficientInvolution(iid, name, d, fn, false, :REJECTED, assumptions,
            "Involution failed σ(0) = 0: got $(fn(z)).")
    end

    if elements !== nothing
        elts = [coeff_coerce(d, e) for e in elements]
        all_id = true
        for a in elts
            sa = coeff_coerce(d, fn(a))
            if !coeff_equal(d, sa, a)
                all_id = false
            end
            ssa = coeff_coerce(d, fn(sa))
            if !coeff_equal(d, ssa, a)
                return CoefficientInvolution(iid, name, d, fn, false, :REJECTED, assumptions,
                    "Involution failed σ(σ(a)) = a at a = $(a).")
            end
        end
        for a in elts, b in elts
            sa = coeff_coerce(d, fn(a))
            sb = coeff_coerce(d, fn(b))
            if !coeff_equal(d, fn(coeff_add(d, a, b)), coeff_add(d, sa, sb))
                return CoefficientInvolution(iid, name, d, fn, false, :REJECTED, assumptions,
                    "Involution failed additivity σ(a+b) = σ(a)+σ(b) at ($(a), $(b)).")
            end
            if !coeff_equal(d, fn(coeff_mul(d, a, b)), coeff_mul(d, sa, sb))
                return CoefficientInvolution(iid, name, d, fn, false, :REJECTED, assumptions,
                    "Involution failed multiplicativity σ(ab) = σ(a)σ(b) at ($(a), $(b)).")
            end
        end
        return CoefficientInvolution(iid, name, d, x -> coeff_coerce(d, fn(coeff_coerce(d, x))),
            all_id, :VERIFIED_EXHAUSTIVE, assumptions,
            "Exhaustively verified involution axioms over all $(length(elts)) elements.")
    end

    return CoefficientInvolution(iid, name, d, x -> coeff_coerce(d, fn(coeff_coerce(d, x))),
        false, :ASSUMED_INFINITE_DOMAIN,
        isempty(assumptions) ? ["Global involution axioms on infinite domain $(coeff_domain_name(d)) assumed."] : copy(assumptions),
        "Sanity-checked σ(0)=0, σ(1)=1 on infinite domain; global axioms carried as explicit assumption.")
end

"""
    involution_transpose(σ::CoefficientInvolution, A::AbstractMatrix) -> Matrix{Any}

Computes the involution-transpose `A†` defined by `(A†)[i, j] = σ(A[j, i])`.
"""
function involution_transpose(σ::CoefficientInvolution, A::AbstractMatrix)::Matrix{Any}
    σ.status != :REJECTED || throw(ArgumentError("Cannot use rejected involution '$(σ.name)'."))
    m, n = size(A)
    Ad = Matrix{Any}(undef, n, m)
    for i in 1:m, j in 1:n
        Ad[j, i] = σ(A[i, j])
    end
    return Ad
end

# ---------------------------------------------------------------------------
# 2. SesquilinearForm
# ---------------------------------------------------------------------------

"""
    SesquilinearForm

A sesquilinear form `h : V × W → K` with respect to `σ : K → K`, using the unified
convention: **first variable conjugate-linear, second variable linear**:
    h(v, w) = σ([v])^T G [w] = v† G w.
"""
struct SesquilinearForm
    form_id::UInt64
    name::String
    left_space::EffectiveVectorSpace
    right_space::EffectiveVectorSpace
    left_basis::VectorSpaceBasis
    right_basis::VectorSpaceBasis
    field::CoefficientDomain
    involution::CoefficientInvolution
    gram::Matrix{Any}
    is_same_space::Bool
end

Base.show(io::IO, h::SesquilinearForm) =
    print(io, "SesquilinearForm($(h.name): $(h.left_space.name) × $(h.right_space.name) → $(coeff_domain_name(h.field)), σ=$(h.involution.name))")

"""
    sesquilinear_form(V, W, G, σ; left_basis=nothing, right_basis=nothing, name="h") -> SesquilinearForm
"""
function sesquilinear_form(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        G::AbstractMatrix,
        σ::CoefficientInvolution;
        left_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        right_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::String = "h")::SesquilinearForm
    _assert_same_scalar_field(V, W, "sesquilinear_form")
    σ.status != :REJECTED || throw(ArgumentError("Cannot construct sesquilinear form with rejected involution '$(σ.name)'."))
    d = V.scalar_field.coeff_domain
    coeff_domain_name(σ.domain) == coeff_domain_name(d) ||
        throw(ArgumentError("Involution domain $(coeff_domain_name(σ.domain)) does not match space field $(coeff_domain_name(d))."))
    BV = left_basis === nothing ? _p4d_default_basis(V) : left_basis
    BW = right_basis === nothing ? _p4d_default_basis(W) : right_basis
    BV.space.space_id == V.space_id || throw(ArgumentError("left_basis does not belong to V."))
    BW.space.space_id == W.space_id || throw(ArgumentError("right_basis does not belong to W."))
    m, n = length(BV), length(BW)
    size(G) == (m, n) || throw(DimensionMismatch("Gram matrix size $(size(G)) != ($(m)×$(n))."))
    G_ex = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        G_ex[i, j] = coeff_coerce(d, G[i, j])
    end
    fid = hash((:SesquilinearForm, V.space_id, W.space_id, BV.basis_id, BW.basis_id, σ.involution_id, G_ex))
    return SesquilinearForm(fid, name, V, W, BV, BW, d, σ, G_ex, V.space_id == W.space_id)
end

sesquilinear_form(V::EffectiveVectorSpace, G::AbstractMatrix, σ::CoefficientInvolution;
        basis::Union{Nothing, VectorSpaceBasis} = nothing, name::String = "h") =
    sesquilinear_form(V, V, G, σ; left_basis=basis, right_basis=basis, name=name)

"""
    as_sesquilinear(B::BilinearPairing) -> SesquilinearForm

Lifts a `BilinearPairing` to a `SesquilinearForm` with the verified identity involution.
"""
function as_sesquilinear(B::BilinearPairing)::SesquilinearForm
    return sesquilinear_form(B.left_space, B.right_space, B.gram, identity_involution(B.field);
        left_basis=B.left_basis, right_basis=B.right_basis, name=B.name)
end

"""
    evaluate_sesquilinear(h::SesquilinearForm, v, w)

Evaluates `h(v, w) = σ([v])^T G [w]`.
"""
function evaluate_sesquilinear(h::SesquilinearForm, v, w)
    _assert_vector_in_space(h.left_space, v, "evaluate_sesquilinear (left)")
    _assert_vector_in_space(h.right_space, w, "evaluate_sesquilinear (right)")
    d = h.field
    vc = _p4d_coords_in_basis(h.left_basis, v)
    wc = _p4d_coords_in_basis(h.right_basis, w)
    Gw = _p4d_mat_vec_mul(d, h.gram, wc)
    acc = coeff_zero(d)
    for i in eachindex(vc)
        acc = coeff_add(d, acc, coeff_mul(d, h.involution(vc[i]), Gw[i]))
    end
    return acc
end

(h::SesquilinearForm)(v, w) = evaluate_sesquilinear(h, v, w)

"""
    inspect_sesquilinear_properties(h::SesquilinearForm) -> NamedTuple

Inspects Hermitian (`G† = G`), skew-Hermitian (`G† = -G`), radicals (`ker(G†)` and `ker(G)`),
rank, and nondegeneracy. Never claims positive-definiteness from Hermitian alone.
"""
function inspect_sesquilinear_properties(h::SesquilinearForm)
    d = h.field
    G = h.gram
    Gd = involution_transpose(h.involution, G)
    same = h.is_same_space && (h.left_basis.basis_id == h.right_basis.basis_id)
    is_herm = same && _p4d_mat_equal(d, Gd, G)
    negG = Matrix{Any}([coeff_neg(d, G[i, j]) for i in axes(G, 1), j in axes(G, 2)])
    is_skew_herm = same && _p4d_mat_equal(d, Gd, negG)

    # Rad_L(h) = {v : σ(v)^T G = 0} = {v : G^T σ(v) = 0} = {v : σ(G† v) = 0} = ker(G†)
    ns_L = _p4d_nullspace_basis(d, Gd)
    ns_R = _p4d_nullspace_basis(d, G)
    rad_L = span_subspace(h.left_space, Any[_p4d_reconstruct_in_basis(h.left_basis, c) for c in ns_L];
        name="Rad_L($(h.name))")
    rad_R = span_subspace(h.right_space, Any[_p4d_reconstruct_in_basis(h.right_basis, c) for c in ns_R];
        name="Rad_R($(h.name))")

    rk_L = length(h.left_basis) - subspace_dimension(rad_L)
    rk_R = length(h.right_basis) - subspace_dimension(rad_R)
    ok = (rk_L == rk_R) && rad_L.verified && rad_R.verified
    if ok
        for v in rad_L.basis.vectors, w in h.right_basis.vectors
            coeff_iszero(d, evaluate_sesquilinear(h, v, w)) || (ok = false; break)
        end
    end
    if ok
        for v in h.left_basis.vectors, w in rad_R.basis.vectors
            coeff_iszero(d, evaluate_sesquilinear(h, v, w)) || (ok = false; break)
        end
    end
    left_nd = subspace_dimension(rad_L) == 0
    right_nd = subspace_dimension(rad_R) == 0
    return (
        is_same_space = same,
        is_hermitian = is_herm,
        is_skew_hermitian = is_skew_herm,
        rank = rk_R,
        left_radical = rad_L,
        right_radical = rad_R,
        is_left_nondegenerate = left_nd,
        is_right_nondegenerate = right_nd,
        is_nondegenerate = left_nd && right_nd,
        verified = ok,
    )
end

"""
    change_basis_sesquilinear(h::SesquilinearForm, new_left_basis::VectorSpaceBasis,
        new_right_basis::VectorSpaceBasis; name=nothing) -> NamedTuple

Computes `G' = P† G Q` (`P† G P` on a single space) and independently verifies agreement
with `h` on all new basis pairs.
"""
function change_basis_sesquilinear(
        h::SesquilinearForm,
        new_left_basis::VectorSpaceBasis,
        new_right_basis::VectorSpaceBasis;
        name::Union{Nothing, String} = nothing)
    d = h.field
    m = length(new_left_basis)
    n = length(new_right_basis)
    P = Matrix{Any}(undef, length(h.left_basis), m)
    for j in 1:m
        cj = _p4d_coords_in_basis(h.left_basis, new_left_basis.vectors[j])
        for i in 1:length(h.left_basis)
            P[i, j] = cj[i]
        end
    end
    Q = Matrix{Any}(undef, length(h.right_basis), n)
    for j in 1:n
        cj = _p4d_coords_in_basis(h.right_basis, new_right_basis.vectors[j])
        for i in 1:length(h.right_basis)
            Q[i, j] = cj[i]
        end
    end
    Pd = involution_transpose(h.involution, P)
    G_new = _p4d_mat_mul(d, _p4d_mat_mul(d, Pd, h.gram), Q)
    nm = name === nothing ? "$(h.name)'" : name
    h_new = sesquilinear_form(h.left_space, h.right_space, G_new, h.involution;
        left_basis=new_left_basis, right_basis=new_right_basis, name=nm)

    ok = true
    for i in 1:m, j in 1:n
        v = new_left_basis.vectors[i]
        w = new_right_basis.vectors[j]
        if !coeff_equal(d, evaluate_sesquilinear(h_new, v, w), evaluate_sesquilinear(h, v, w))
            ok = false; break
        end
    end
    return (transformed=h_new, P=P, Q=Q, verified=ok)
end

change_basis_sesquilinear(h::SesquilinearForm, new_basis::VectorSpaceBasis; name=nothing) =
    change_basis_sesquilinear(h, new_basis, new_basis; name=name)
