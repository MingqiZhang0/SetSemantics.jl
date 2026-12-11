# JMC-GEN4D: Effective Finite-Dimensional Linear Spaces, Linear Operator Realizations,
# Matrix Conventions & Basis Transformations.
#
# Mathematical contracts:
# - Distinguishes finite generating sets from linearly independent bases.
# - Preserves space identity (`space_id`) and basis ordering; two spaces of the same
#   dimension are NOT silently equated, and matrix multiplication is refused if space
#   identities do not match.
# - Distinguishes certified linear actions (:matrix_defined, :algebraic_derivation,
#   :linear_extension_from_basis, :user_declared_with_assumption) from unverified
#   arbitrary callbacks (:unverified_callback).
# - Explicitly tracks matrix convention:
#     :column_coordinate     -> A[:, j] = coord_B(L(v_j)), so coord(L(v)) = A * coord(v)
#     :operator_row_equation -> M[i, :] = coord_B(L(v_i)), so L(Ψ) = M * Ψ (M = transpose(A))
# - Supports 0-dimensional spaces cleanly without silent crashes.

using LinearAlgebra

# ---------------------------------------------------------------------------
# 1. Effective Finite-Dimensional Linear Space
# ---------------------------------------------------------------------------

const VALID_SPACE_BASIS_QUALIFICATIONS = (
    :free_coordinate_space,
    :certified_algebra_basis,
    :certified_subspace_basis,
    :verified_matrix_basis,
    :generating_set_only,
)

"""
    EffectiveLinearSpace{D<:CoefficientDomain, C}

Computable finite-dimensional linear space over coefficient domain `D` with an
explicitly ordered basis, space identity, and basis qualification.
"""
struct EffectiveLinearSpace{D<:CoefficientDomain, C}
    space_id::String
    domain::D
    dimension::Int
    basis_kind::Symbol                  # :coordinate, :nc_poly, :matrix
    basis_elements::Vector{Any}
    basis_labels::Vector{String}
    basis_qualification::Symbol
    system::Union{Nothing, NCRewriteSystem{D, C}}
    cert::Union{Nothing, ConfluenceCertificate}
    scope_description::String
    dependencies::Vector{String}
    verified::Bool
end

"""
    free_coordinate_space(space_id::String, domain::D, dim::Int; labels=nothing) -> EffectiveLinearSpace{D, C}

Constructs the standard free finite-dimensional coordinate space K^dim (including dim == 0).
"""
function free_coordinate_space(
        space_id::String,
        domain::D,
        dim::Int;
        labels::Union{Nothing, Vector{String}} = nothing) where {D<:CoefficientDomain}
    dim >= 0 || throw(ArgumentError("Dimension must be non-negative, got $(dim)"))
    C = coeff_type(domain)
    basis_elems = Any[]
    for j in 1:dim
        v = [i == j ? coeff_one(domain) : coeff_zero(domain) for i in 1:dim]
        push!(basis_elems, v)
    end
    blabels = labels === nothing ? ["e_$(j)" for j in 1:dim] : copy(labels)
    length(blabels) == dim || throw(DimensionMismatch("Expected $(dim) basis labels, got $(length(blabels))"))
    return EffectiveLinearSpace{D, C}(
        space_id, domain, dim, :coordinate, basis_elems, blabels,
        :free_coordinate_space, nothing, nothing,
        "Free coordinate space $(coeff_domain_name(domain))^$(dim)",
        String[], true)
end

"""
    effective_nc_linear_space(space_id, elements, system; cert=nothing, labels=nothing, extract_basis=false, scope="") -> EffectiveLinearSpace{D, C}

Constructs an `EffectiveLinearSpace` spanned by `elements` in a presented NC algebra.
Verifies linear independence via GEN4C `check_linear_independence`:
- If `elements` is linearly dependent and `extract_basis == false`: throws an ArgumentError
  (refusing to treat a dependent generating set as a basis!).
- If `elements` is linearly dependent and `extract_basis == true`: extracts a linearly
  independent basis via GEN4C `extract_linear_basis`.
- Supports empty `elements` as a valid 0-dimensional subspace.
"""
function effective_nc_linear_space(
        space_id::String,
        elements::Vector{GeneralNCPoly{D, C}},
        system::NCRewriteSystem{D, C};
        cert::Union{Nothing, ConfluenceCertificate} = nothing,
        labels::Union{Nothing, Vector{String}} = nothing,
        extract_basis::Bool = false,
        is_full_algebra::Bool = false,
        scope::String = "")::EffectiveLinearSpace{D, C} where {D<:CoefficientDomain, C}
    d = system.presentation.domain
    cv = verify_confluence_certificate(system, cert)

    if isempty(elements)
        return EffectiveLinearSpace{D, C}(
            space_id, d, 0, :nc_poly, Any[], String[],
            :certified_subspace_basis, system, cert,
            isempty(scope) ? "Zero-dimensional subspace of $(system.presentation.name)" : scope,
            cv.valid ? ["verified_confluence_certificate"] : ["normal_form_only_no_confluence_cert"],
            true)
    end

    li = check_linear_independence(elements, system; cert=cert)
    chosen_elems = elements
    chosen_labels = labels === nothing ? ["b_$(i)" for i in 1:length(elements)] : copy(labels)
    length(chosen_labels) == length(elements) || throw(DimensionMismatch("Basis labels length mismatch"))

    if !li.is_independent
        if extract_basis
            chosen_elems = elements[li.pivot_indices]
            chosen_labels = chosen_labels[li.pivot_indices]
        else
            throw(ArgumentError(
                "Provided elements are linearly dependent (rank $(li.rank) < $(length(elements))). " *
                "Cannot construct a basis without extract_basis=true."))
        end
    end

    qual = if cv.valid
        is_full_algebra ? :certified_algebra_basis : :certified_subspace_basis
    else
        :certified_subspace_basis
    end
    deps = cv.valid ?
        ["verified_confluence_certificate", "exact_linear_independence_rank_$(length(chosen_elems))"] :
        ["normal_form_only_no_confluence_cert", "exact_linear_independence_rank_$(length(chosen_elems))"]
    sc = isempty(scope) ?
        "$(length(chosen_elems))-dimensional subspace of $(system.presentation.name) ($(li.scope))" : scope

    return EffectiveLinearSpace{D, C}(
        space_id, d, length(chosen_elems), :nc_poly, Any[e for e in chosen_elems],
        chosen_labels, qual, system, cert, sc, deps, li.verified)
end

"""
    space_coordinates(space::EffectiveLinearSpace{D, C}, elem) -> NamedTuple

Computes the exact coordinate vector of `elem` in `space`.
Returns `(status, coordinates, verified, reason)`.
"""
function space_coordinates(space::EffectiveLinearSpace{D, C}, elem) where {D, C}
    if space.dimension == 0
        if space.basis_kind == :coordinate
            if elem isa AbstractVector && isempty(elem)
                return (status=:UNIQUE_COORDINATES, coordinates=C[], verified=true,
                    reason="Zero vector in 0-dimensional space.")
            else
                return (status=:NOT_IN_SPAN, coordinates=nothing, verified=true,
                    reason="Non-empty coordinate vector does not belong to 0-dimensional space.")
            end
        elseif space.basis_kind == :nc_poly && elem isa GeneralNCPoly{D, C}
            nf = normal_form(space.system, elem; cert=space.cert).polynomial
            if iszero(nf)
                return (status=:UNIQUE_COORDINATES, coordinates=C[], verified=true,
                    reason="Zero element in 0-dimensional space.")
            else
                return (status=:NOT_IN_SPAN, coordinates=nothing, verified=true,
                    reason="Nonzero element does not belong to 0-dimensional space.")
            end
        end
    end

    if space.basis_kind == :coordinate
        elem isa AbstractVector || return (status=:INVALID_INPUT, coordinates=nothing, verified=false,
            reason="Expected coordinate vector for :coordinate space.")
        length(elem) == space.dimension || return (status=:NOT_IN_SPAN, coordinates=nothing, verified=true,
            reason="Vector length $(length(elem)) != space dimension $(space.dimension).")
        coords = C[coeff_coerce(space.domain, x) for x in elem]
        return (status=:UNIQUE_COORDINATES, coordinates=coords, verified=true,
            reason="Standard coordinate representation.")
    elseif space.basis_kind == :nc_poly
        elem isa GeneralNCPoly{D, C} || return (status=:INVALID_INPUT, coordinates=nothing, verified=false,
            reason="Expected GeneralNCPoly for :nc_poly space.")
        basis_polys = GeneralNCPoly{D, C}[b for b in space.basis_elements]
        cres = solve_coordinates(elem, basis_polys, space.system; cert=space.cert)
        return (status=cres.status, coordinates=cres.coordinates, verified=cres.verified, reason=cres.reason)
    else
        return (status=:UNSUPPORTED, coordinates=nothing, verified=false,
            reason="Unsupported basis_kind :$(space.basis_kind).")
    end
end

"""
    reconstruct_element(space::EffectiveLinearSpace{D, C}, coords::AbstractVector)

Reconstructs the mathematical element `Σ_i coords[i] * basis[i]` in `space`.
"""
function reconstruct_element(space::EffectiveLinearSpace{D, C}, coords::AbstractVector) where {D, C}
    length(coords) == space.dimension || throw(DimensionMismatch(
        "Coordinate length $(length(coords)) != space dimension $(space.dimension)"))
    d = space.domain
    if space.basis_kind == :coordinate
        return C[coeff_coerce(d, c) for c in coords]
    elseif space.basis_kind == :nc_poly
        acc = gnc_zero(d)
        for i in 1:space.dimension
            c = coeff_coerce(d, coords[i])
            if !coeff_iszero(d, c)
                acc = acc + gnc_smul(c, space.basis_elements[i]::GeneralNCPoly{D, C})
            end
        end
        return acc
    else
        throw(ArgumentError("Unsupported basis_kind :$(space.basis_kind)"))
    end
end

# ---------------------------------------------------------------------------
# 2. Linear Operator Qualification & Effective Linear Operator
# ---------------------------------------------------------------------------

const VALID_LINEARITY_QUALIFICATIONS = (
    :matrix_defined,
    :algebraic_derivation,          # e.g. ad_H(x) = [x, H], left_mul, right_mul
    :linear_extension_from_basis,   # newly defined linear map from basis images
    :user_declared_with_assumption, # user explicitly asserts linearity (assumption tracked!)
    :unverified_callback,           # raw Julia callback: NOT qualified as linear!
)

const VALID_MATRIX_CONVENTIONS = (
    :column_coordinate,             # A[:, j] = coord(L(v_j)); coord(L(v)) = A * coord(v)
    :operator_row_equation,         # M[i, :] = coord(L(v_i)); L(Ψ) = M * Ψ
)

"""
    EffectiveLinearOperator{D<:CoefficientDomain, C}

Definition-driven linear operator between `domain_space` and `codomain_space`,
with explicit linearity qualification (never silently treating arbitrary Julia
callbacks as proven linear maps).
"""
struct EffectiveLinearOperator{D<:CoefficientDomain, C}
    name::String
    domain_space::EffectiveLinearSpace{D, C}
    codomain_space::EffectiveLinearSpace{D, C}
    action::Union{Nothing, Function}
    matrix::Union{Nothing, Matrix{C}}
    linearity_qualification::Symbol
    linearity_evidence::String
    assumptions::Vector{String}
end

"""
    is_endomorphism(op::EffectiveLinearOperator) -> Bool

Returns `true` iff `domain_space.space_id == codomain_space.space_id` and dimensions match.
"""
is_endomorphism(op::EffectiveLinearOperator) =
    op.domain_space.space_id == op.codomain_space.space_id &&
    op.domain_space.dimension == op.codomain_space.dimension

"""
    matrix_linear_operator(name, dom, cod, A; convention=:column_coordinate) -> EffectiveLinearOperator

Constructs a linear operator defined directly by an exact matrix `A` (automatically
qualified as `:matrix_defined`).
"""
function matrix_linear_operator(
        name::String,
        dom::EffectiveLinearSpace{D, C},
        cod::EffectiveLinearSpace{D, C},
        A::AbstractMatrix;
        convention::Symbol = :column_coordinate)::EffectiveLinearOperator{D, C} where {D, C}
    convention in VALID_MATRIX_CONVENTIONS || throw(ArgumentError("Invalid convention :$(convention)"))
    d = dom.domain
    A_col = convention == :column_coordinate ?
        Matrix{C}([coeff_coerce(d, A[i, j]) for i in 1:size(A, 1), j in 1:size(A, 2)]) :
        Matrix{C}([coeff_coerce(d, A[j, i]) for i in 1:size(A, 2), j in 1:size(A, 1)])
    size(A_col) == (cod.dimension, dom.dimension) || throw(DimensionMismatch(
        "Column-convention matrix size $(size(A_col)) != ($(cod.dimension), $(dom.dimension))"))
    return EffectiveLinearOperator{D, C}(
        name, dom, cod, nothing, A_col,
        :matrix_defined,
        "Linearity holds identically by matrix multiplication A * x over $(coeff_domain_name(d)).",
        String[])
end

"""
    commutator_linear_operator(name, space, H; side=:right) -> EffectiveLinearOperator

Constructs the algebraically certified linear derivation `X -> [X, H]` (`side=:right`,
standard Heisenberg convention) or `X -> [H, X]` (`side=:left`, `ad_H`) on an `:nc_poly` space.
Linearity follows from bilinearity of associative multiplication and central scalars.
"""
function commutator_linear_operator(
        name::String,
        space::EffectiveLinearSpace{D, C},
        H::GeneralNCPoly{D, C};
        side::Symbol = :right)::EffectiveLinearOperator{D, C} where {D, C}
    space.basis_kind == :nc_poly || throw(ArgumentError("commutator_linear_operator requires an :nc_poly space"))
    side in (:right, :left) || throw(ArgumentError("side must be :right ([X, H]) or :left ([H, X])"))
    fn = side == :right ? (x -> nc_commutator(x, H)) : (x -> nc_commutator(H, x))
    desc = side == :right ? "D_H(X) = [X, H]" : "ad_H(X) = [H, X]"
    return EffectiveLinearOperator{D, C}(
        name, space, space, fn, nothing,
        :algebraic_derivation,
        "Linearity of $(desc) follows from distributivity of algebra multiplication and centrality of $(coeff_domain_name(space.domain)).",
        String[])
end

"""
    left_mul_linear_operator(name, space, a) -> EffectiveLinearOperator
    right_mul_linear_operator(name, space, a) -> EffectiveLinearOperator

Constructs certified left/right multiplication operators `L_a(x) = a*x` and `R_a(x) = x*a`.
"""
function left_mul_linear_operator(
        name::String, space::EffectiveLinearSpace{D, C}, a::GeneralNCPoly{D, C})::EffectiveLinearOperator{D, C} where {D, C}
    space.basis_kind == :nc_poly || throw(ArgumentError("left_mul_linear_operator requires an :nc_poly space"))
    return EffectiveLinearOperator{D, C}(
        name, space, space, x -> a * x, nothing,
        :algebraic_derivation,
        "Linearity of L_a(x) = a*x follows from left distributivity and central scalars.",
        String[])
end

function right_mul_linear_operator(
        name::String, space::EffectiveLinearSpace{D, C}, a::GeneralNCPoly{D, C})::EffectiveLinearOperator{D, C} where {D, C}
    space.basis_kind == :nc_poly || throw(ArgumentError("right_mul_linear_operator requires an :nc_poly space"))
    return EffectiveLinearOperator{D, C}(
        name, space, space, x -> x * a, nothing,
        :algebraic_derivation,
        "Linearity of R_a(x) = x*a follows from right distributivity and central scalars.",
        String[])
end

"""
    linear_extension_from_callback(name, dom, cod, f::Function) -> EffectiveLinearOperator

Freezes the images `f(b_j)` on the basis of `dom` and defines the UNIQUE linear
extension `L(Σ c_j b_j) = Σ c_j f(b_j)`. Explicitly records that this is a NEW
linear extension and does NOT claim that `f` itself is linear on all inputs!
"""
function linear_extension_from_callback(
        name::String,
        dom::EffectiveLinearSpace{D, C},
        cod::EffectiveLinearSpace{D, C},
        f::Function)::EffectiveLinearOperator{D, C} where {D, C}
    return EffectiveLinearOperator{D, C}(
        name, dom, cod, f, nothing,
        :linear_extension_from_basis,
        "Defined as the unique linear extension of basis images f(b_j); does NOT assert that raw callback f is linear on arbitrary inputs.",
        ["linear_extension_only_not_callback_linearity"])
end

"""
    declare_linear_operator(name, dom, cod, f::Function; qualification=:unverified_callback, assumption="") -> EffectiveLinearOperator

Wraps a user callback `f`. By default `qualification == :unverified_callback`, which
`matrix_realization` will REFUSE to certify as a linear operator unless the user
explicitly passes `qualification=:user_declared_with_assumption` (recording the assumption)
or uses `linear_extension_from_callback`.
"""
function declare_linear_operator(
        name::String,
        dom::EffectiveLinearSpace{D, C},
        cod::EffectiveLinearSpace{D, C},
        f::Function;
        qualification::Symbol = :unverified_callback,
        assumption::String = "")::EffectiveLinearOperator{D, C} where {D, C}
    qualification in VALID_LINEARITY_QUALIFICATIONS || throw(ArgumentError("Invalid qualification :$(qualification)"))
    assumps = qualification == :user_declared_with_assumption ?
        [isempty(assumption) ? "user_declared_linearity_unproven" : assumption] :
        ["unverified_callback_linearity_not_established"]
    ev = qualification == :user_declared_with_assumption ?
        "User-declared linearity (assumption-dependent, not formally proved)." :
        "Unverified Julia callback: linearity NOT established."
    return EffectiveLinearOperator{D, C}(name, dom, cod, f, nothing, qualification, ev, assumps)
end

# ---------------------------------------------------------------------------
# 3. Matrix Realization & Convention Conversion
# ---------------------------------------------------------------------------

"""
    MatrixRealization{D<:CoefficientDomain, C}

Certified matrix realization of an `EffectiveLinearOperator` with explicit
domain/codomain space identities, basis ordering, matrix convention, closure
status, and verification record.
"""
struct MatrixRealization{D<:CoefficientDomain, C}
    status::Symbol                      # :CLOSED, :NOT_CLOSED, :UNQUALIFIED_LINEARITY, :UNSUPPORTED
    operator::EffectiveLinearOperator{D, C}
    domain_space::EffectiveLinearSpace{D, C}
    codomain_space::EffectiveLinearSpace{D, C}
    matrix::Union{Nothing, Matrix{C}}
    convention::Symbol                  # :column_coordinate or :operator_row_equation
    images::Vector{Any}
    missing_directions::Vector{Any}
    verified::Bool
    reason::String
    dependencies::Vector{String}
end

"""
    to_column_convention(real::MatrixRealization{D, C}) -> MatrixRealization{D, C}
    to_row_convention(real::MatrixRealization{D, C}) -> MatrixRealization{D, C}

Explicitly converts between standard column-coordinate convention (`A[:, j] = coord(L(v_j))`)
and Heisenberg/operator row-equation convention (`M[i, :] = coord(L(v_i))`, `M = transpose(A)`).
"""
function to_column_convention(real::MatrixRealization{D, C})::MatrixRealization{D, C} where {D, C}
    real.status == :CLOSED || return real
    real.convention == :column_coordinate && return real
    A_col = Matrix{C}(transpose(real.matrix))
    return MatrixRealization{D, C}(
        real.status, real.operator, real.domain_space, real.codomain_space,
        A_col, :column_coordinate, real.images, real.missing_directions,
        real.verified, real.reason * " [converted to :column_coordinate]", real.dependencies)
end

function to_row_convention(real::MatrixRealization{D, C})::MatrixRealization{D, C} where {D, C}
    real.status == :CLOSED || return real
    real.convention == :operator_row_equation && return real
    M_row = Matrix{C}(transpose(real.matrix))
    return MatrixRealization{D, C}(
        real.status, real.operator, real.domain_space, real.codomain_space,
        M_row, :operator_row_equation, real.images, real.missing_directions,
        real.verified, real.reason * " [converted to :operator_row_equation]", real.dependencies)
end

"""
    matrix_realization(op::EffectiveLinearOperator{D, C}; convention=:column_coordinate) -> MatrixRealization{D, C}

Computes and independently verifies the matrix realization of `op`.
- Refuses `:unverified_callback` with status `:UNQUALIFIED_LINEARITY`.
- For `:matrix_defined`, returns the matrix directly in the requested convention.
- For `:nc_poly` spaces, reuses GEN4C `normal_form` + `solve_coordinates` to check
  closure and extract exact coordinates. Preserves all `missing_directions` on `:NOT_CLOSED`.
- Supports 0-dimensional spaces cleanly.
"""
function matrix_realization(
        op::EffectiveLinearOperator{D, C};
        convention::Symbol = :column_coordinate)::MatrixRealization{D, C} where {D, C}
    convention in VALID_MATRIX_CONVENTIONS || throw(ArgumentError("Invalid convention :$(convention)"))
    dom = op.domain_space
    cod = op.codomain_space
    d = dom.domain

    if op.linearity_qualification == :unverified_callback
        return MatrixRealization{D, C}(
            :UNQUALIFIED_LINEARITY, op, dom, cod, nothing, convention, Any[], Any[], false,
            "Refused to build matrix realization: operator '$(op.name)' is an :unverified_callback. " *
            "Use algebraic derivations, matrix_linear_operator, linear_extension_from_callback, or explicit assumption.",
            op.assumptions)
    end

    if !coeff_is_field(d) && op.linearity_qualification != :matrix_defined
        return MatrixRealization{D, C}(
            :UNSUPPORTED, op, dom, cod, nothing, convention, Any[], Any[], false,
            "Exact coordinate extraction requires a field; $(coeff_domain_name(d)) is not a field.",
            op.assumptions)
    end

    # Direct matrix-defined operator
    if op.linearity_qualification == :matrix_defined
        A_col = op.matrix
        M_out = convention == :column_coordinate ? copy(A_col) : Matrix{C}(transpose(A_col))
        return MatrixRealization{D, C}(
            :CLOSED, op, dom, cod, M_out, convention, Any[], Any[], true,
            "Matrix realization from :matrix_defined operator '$(op.name)' ($(convention)).",
            vcat(["matrix_defined"], dom.dependencies, cod.dependencies))
    end

    # Zero-dimensional domain
    if dom.dimension == 0
        A_col = Matrix{C}(undef, cod.dimension, 0)
        M_out = convention == :column_coordinate ? A_col : Matrix{C}(undef, 0, cod.dimension)
        return MatrixRealization{D, C}(
            :CLOSED, op, dom, cod, M_out, convention, Any[], Any[], true,
            "Trivial matrix realization on 0-dimensional domain ($(convention)).",
            vcat([string(op.linearity_qualification)], op.assumptions))
    end

    # General action on basis elements
    m = cod.dimension
    n = dom.dimension
    A_col = Matrix{C}(undef, m, n)
    images = Any[]
    missing = Any[]
    all_verified = true

    for j in 1:n
        b_j = dom.basis_elements[j]
        img = op.action(b_j)
        if cod.basis_kind == :nc_poly && img isa GeneralNCPoly{D, C}
            img = normal_form(cod.system, img; cert=cod.cert).polynomial
        end
        push!(images, img)
        cres = space_coordinates(cod, img)
        if cres.status == :UNIQUE_COORDINATES || cres.status == :NON_UNIQUE_COORDINATES
            for i in 1:m
                A_col[i, j] = cres.coordinates[i]
            end
            all_verified = all_verified && cres.verified
        elseif cres.status == :NOT_IN_SPAN
            push!(missing, img)
        else
            return MatrixRealization{D, C}(
                :UNSUPPORTED, op, dom, cod, nothing, convention, images, missing, false,
                cres.reason, vcat([string(op.linearity_qualification)], op.assumptions))
        end
    end

    if !isempty(missing)
        return MatrixRealization{D, C}(
            :NOT_CLOSED, op, dom, cod, nothing, convention, images, missing, true,
            "Space '$(cod.space_id)' is NOT closed under '$(op.name)': $(length(missing)) basis image(s) lie outside span. Higher-order terms preserved.",
            vcat([string(op.linearity_qualification)], op.assumptions, dom.dependencies))
    end

    # Independent verification: reconstruct Σ_i A_col[i, j] * cod.basis[i] == images[j]
    if cod.basis_kind == :nc_poly
        for j in 1:n
            rec = reconstruct_element(cod, A_col[:, j])
            eq_res = decide_nc_equality(cod.system, images[j], rec; cert=cod.cert)
            if eq_res.decision != :EQUAL
                all_verified = false
            end
        end
    end

    M_out = convention == :column_coordinate ? A_col : Matrix{C}(transpose(A_col))
    deps = vcat([string(op.linearity_qualification)], op.assumptions, dom.dependencies, cod.dependencies)
    return MatrixRealization{D, C}(
        :CLOSED, op, dom, cod, M_out, convention, images, Any[], all_verified,
        "Space closed under '$(op.name)'; exact $(size(M_out, 1))×$(size(M_out, 2)) matrix ($(convention)) verified.",
        deps)
end

# ---------------------------------------------------------------------------
# 4. Operator Composition & Arithmetic (Space-Identity Checked!)
# ---------------------------------------------------------------------------

function _exact_matmul(d::D, A::Matrix{C}, B::Matrix{C})::Matrix{C} where {D, C}
    m, k = size(A)
    k2, n = size(B)
    k == k2 || throw(DimensionMismatch("Matrix multiplication dimension mismatch: ($(m)×$(k)) * ($(k2)×$(n))"))
    out = Matrix{C}(undef, m, n)
    for i in 1:m, j in 1:n
        acc = coeff_zero(d)
        for r in 1:k
            acc = coeff_add(d, acc, coeff_mul(d, A[i, r], B[r, j]))
        end
        out[i, j] = acc
    end
    return out
end

function _exact_matadd(d::D, A::Matrix{C}, B::Matrix{C})::Matrix{C} where {D, C}
    size(A) == size(B) || throw(DimensionMismatch("Matrix addition dimension mismatch"))
    return Matrix{C}([coeff_add(d, A[i, j], B[i, j]) for i in 1:size(A, 1), j in 1:size(A, 2)])
end

function _exact_matsub(d::D, A::Matrix{C}, B::Matrix{C})::Matrix{C} where {D, C}
    size(A) == size(B) || throw(DimensionMismatch("Matrix subtraction dimension mismatch"))
    return Matrix{C}([coeff_sub(d, A[i, j], B[i, j]) for i in 1:size(A, 1), j in 1:size(A, 2)])
end

function _exact_matsmul(d::D, c::C, A::Matrix{C})::Matrix{C} where {D, C}
    return Matrix{C}([coeff_mul(d, c, A[i, j]) for i in 1:size(A, 1), j in 1:size(A, 2)])
end

function _exact_identity_matrix(d::D, n::Int) where {D}
    C_t = coeff_type(d)
    return Matrix{C_t}([i == j ? coeff_one(d) : coeff_zero(d) for i in 1:n, j in 1:n])
end

function _exact_zero_matrix(d::D, m::Int, n::Int) where {D}
    C_t = coeff_type(d)
    return Matrix{C_t}([coeff_zero(d) for _ in 1:m, _ in 1:n])
end

function _exact_matpow(d::D, A::Matrix{C}, k::Int)::Matrix{C} where {D, C}
    n, m = size(A)
    n == m || throw(DimensionMismatch("Matrix power requires a square matrix"))
    k >= 0 || throw(ArgumentError("Matrix power exponent must be non-negative"))
    res = _exact_identity_matrix(d, n)
    base = copy(A)
    e = k
    while e > 0
        if isodd(e)
            res = _exact_matmul(d, res, base)
        end
        e >>= 1
        if e > 0
            base = _exact_matmul(d, base, base)
        end
    end
    return res
end

"""
    compose_realizations(R2::MatrixRealization, R1::MatrixRealization) -> MatrixRealization

Composes `R2 ∘ R1`. Refuses composition if `R1.codomain_space.space_id != R2.domain_space.space_id`
even when matrix dimensions happen to match!
"""
function compose_realizations(R2::MatrixRealization{D, C}, R1::MatrixRealization{D, C})::MatrixRealization{D, C} where {D, C}
    R1.status == :CLOSED && R2.status == :CLOSED || throw(ArgumentError("Both realizations must be :CLOSED to compose"))
    R1.codomain_space.space_id == R2.domain_space.space_id || throw(ArgumentError(
        "Space identity mismatch in operator composition: codomain '$(R1.codomain_space.space_id)' != domain '$(R2.domain_space.space_id)'."))
    A2 = to_column_convention(R2).matrix
    A1 = to_column_convention(R1).matrix
    A_comp = _exact_matmul(R1.domain_space.domain, A2, A1)
    op = matrix_linear_operator("$(R2.operator.name) ∘ $(R1.operator.name)", R1.domain_space, R2.codomain_space, A_comp)
    return matrix_realization(op; convention=:column_coordinate)
end

# ---------------------------------------------------------------------------
# 5. Basis Transformation & Similarity (Reusing GEN4C Exact Linear Solver)
# ---------------------------------------------------------------------------

"""
    exact_matrix_inverse(d::D, P::Matrix{C}) -> NamedTuple

Computes the exact inverse of `P` over field `d` via GEN4C `solve_exact_linear_system`
on each standard basis vector, independently verifying `P * P_inv == I` and `P_inv * P == I`.
"""
function exact_matrix_inverse(d::D, P::Matrix{C}) where {D<:CoefficientDomain, C}
    n, m = size(P)
    n == m || return (invertible=false, inverse=nothing, verified=false, reason="Matrix is not square ($(n)×$(m)).")
    coeff_is_field(d) || return (invertible=false, inverse=nothing, verified=false, reason="Domain $(coeff_domain_name(d)) is not a field.")
    if n == 0
        return (invertible=true, inverse=Matrix{C}(undef, 0, 0), verified=true, reason="0×0 identity inverse.")
    end
    Pinv = Matrix{C}(undef, n, n)
    unks = [ScalarUnknown("x_$(i)", d; scope_id="inv") for i in 1:n]
    for j in 1:n
        ej = [i == j ? coeff_one(d) : coeff_zero(d) for i in 1:n]
        sys = ExactLinearSystem{D, C}(d, P, ej, unks, ScalarConstraint[], Dict{Symbol, Any}())
        lres = solve_exact_linear_system(sys)
        if lres.status != :UNIQUE_SOLUTION
            return (invertible=false, inverse=nothing, verified=true,
                reason="Matrix is singular (column $(j) solve status: :$(lres.status)).")
        end
        for i in 1:n
            Pinv[i, j] = lres.solution_space.particular[i]
        end
    end
    I_n = _exact_identity_matrix(d, n)
    ok = (_exact_matmul(d, P, Pinv) == I_n) && (_exact_matmul(d, Pinv, P) == I_n)
    return (invertible=ok, inverse=Pinv, verified=ok,
        reason=ok ? "Exact inverse computed and verified (P*P⁻¹ == P⁻¹*P == I)." : "Inverse verification failed.")
end

struct BasisTransformation{D<:CoefficientDomain, C}
    from_space::EffectiveLinearSpace{D, C}
    to_space::EffectiveLinearSpace{D, C}
    P::Matrix{C}        # [v]_from = P * [v]_to
    P_inv::Matrix{C}    # [v]_to = P_inv * [v]_from
    verified::Bool
    reason::String
end

"""
    basis_transformation(from_space, to_space, P) -> BasisTransformation

Validates a change-of-basis matrix `P` between two bases of the same mathematical space
(checking matching dimension, invertibility via GEN4C exact solver, and if both are
`:nc_poly` spaces, verifying that `to_space.basis[j] == Σ_i P[i, j] * from_space.basis[i]`).
"""
function basis_transformation(
        from_space::EffectiveLinearSpace{D, C},
        to_space::EffectiveLinearSpace{D, C},
        P::AbstractMatrix)::BasisTransformation{D, C} where {D, C}
    from_space.dimension == to_space.dimension || throw(DimensionMismatch(
        "Basis transformation dimension mismatch: $(from_space.dimension) != $(to_space.dimension)"))
    d = from_space.domain
    n = from_space.dimension
    P_exact = Matrix{C}([coeff_coerce(d, P[i, j]) for i in 1:n, j in 1:n])
    inv_res = exact_matrix_inverse(d, P_exact)
    inv_res.invertible || throw(ArgumentError("Change-of-basis matrix P is not invertible: $(inv_res.reason)"))

    correspondence_ok = true
    if from_space.basis_kind == :nc_poly && to_space.basis_kind == :nc_poly
        for j in 1:n
            rec = reconstruct_element(from_space, P_exact[:, j])
            eq_res = decide_nc_equality(from_space.system, to_space.basis_elements[j], rec; cert=from_space.cert)
            if eq_res.decision != :EQUAL
                correspondence_ok = false
            end
        end
        correspondence_ok || throw(ArgumentError(
            "Matrix P is invertible, but its columns do NOT match the coordinates of to_space basis in from_space!"))
    end

    return BasisTransformation{D, C}(
        from_space, to_space, P_exact, inv_res.inverse,
        inv_res.verified && correspondence_ok,
        "Verified change-of-basis transformation P ([v]_B = P [v]_C).")
end

"""
    similarity_transform(real::MatrixRealization{D, C}, bt::BasisTransformation{D, C}) -> MatrixRealization{D, C}

Computes the similar matrix representation `A_C = P⁻¹ A_B P` in the new basis `bt.to_space`.
"""
function similarity_transform(
        real::MatrixRealization{D, C},
        bt::BasisTransformation{D, C})::MatrixRealization{D, C} where {D, C}
    real.status == :CLOSED || throw(ArgumentError("Realization must be :CLOSED"))
    real.domain_space.space_id == bt.from_space.space_id &&
        real.codomain_space.space_id == bt.from_space.space_id ||
        throw(ArgumentError("Realization spaces do not match BasisTransformation.from_space"))
    d = real.domain_space.domain
    A_B = to_column_convention(real).matrix
    A_C = _exact_matmul(d, _exact_matmul(d, bt.P_inv, A_B), bt.P)
    op_C = matrix_linear_operator("$(real.operator.name)_in_$(bt.to_space.space_id)", bt.to_space, bt.to_space, A_C)
    return matrix_realization(op_C; convention=:column_coordinate)
end
