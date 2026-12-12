# Algebra Phase 4A — Free-Module Matrix Realizations (Noncommutative Left & Right),
# General Finite Module Equation Solving, GEN4C Exact Linear Solver Bridge,
# GEN4D EffectiveLinearSpace Bridge & Phase 3D Field Extension as K-Module Bridge.
#
# Mathematical contracts:
# - Noncommutative Left Free Module Matrix Convention (`:left_row_coordinate`):
#     v = Σ_i r_i e_i,  T(e_i) = Σ_j B[i, j] f_j  =>  coord(T(v)) = coord(v) * B
#     where row i of B stores coord(T(e_i)), preserving noncommutative order `r_i * B[i, j]`.
#     Composition: matrix(T ∘ S) = matrix(S) * matrix(T)!
# - Noncommutative Right Free Module Matrix Convention (`:right_column_coordinate`):
#     v = Σ_i e_i r_i,  T(e_i) = Σ_j f_j A[j, i]  =>  coord(T(v)) = A * coord(v)
#     where col i of A stores coord(T(e_i)), preserving noncommutative order `A[j, i] * r_i`.
#     Composition: matrix(T ∘ S) = matrix(T) * matrix(S)!
# - Commutative Column Convention (`:column_coordinate`):
#     Permitted for `:left` modules ONLY when `R.is_commutative == :VERIFIED`!
#     Refused for left modules over noncommutative rings!
# - General ring linear equations NEVER silently invoke field Gauss-Jordan elimination.
# - Field free modules bridge cleanly to GEN4C (`solve_exact_linear_system`) and
#   GEN4D (`EffectiveLinearSpace`), while Phase 3D `AlgebraicExtension` bridges cleanly
#   as a K-module whose `left_multiplication_hom` reproduces `multiplication_matrix(a)`!

const VALID_MODULE_MATRIX_CONVENTIONS = (
    :left_row_coordinate,
    :right_column_coordinate,
    :column_coordinate,
)

# ---------------------------------------------------------------------------
# 1. Exact Ring Matrix Multiplication (Respecting Noncommutative Scalar Order)
# ---------------------------------------------------------------------------

function ring_mat_mul(R::EffectiveScalarRing, A::Matrix{Any}, B::Matrix{Any})::Matrix{Any}
    m, k1 = size(A)
    k2, n = size(B)
    k1 == k2 || throw(DimensionMismatch("Matrix multiplication dimension mismatch: $(size(A)) * $(size(B))"))
    C = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        acc = R.zero
        for t in 1:k1
            acc = scalar_add(R, acc, scalar_mul(R, A[i, t], B[t, j]))
        end
        C[i, j] = acc
    end
    return C
end

function ring_rowvec_mat(R::EffectiveScalarRing, v::Vector{Any}, B::Matrix{Any})::Vector{Any}
    m, n = size(B)
    length(v) == m || throw(DimensionMismatch("Row vector length $(length(v)) != matrix rows $(m)"))
    out = Vector{Any}(undef, n)
    for j in 1:n
        acc = R.zero
        for i in 1:m
            acc = scalar_add(R, acc, scalar_mul(R, v[i], B[i, j]))
        end
        out[j] = acc
    end
    return out
end

function ring_mat_colvec(R::EffectiveScalarRing, A::Matrix{Any}, v::Vector{Any})::Vector{Any}
    m, n = size(A)
    length(v) == n || throw(DimensionMismatch("Matrix cols $(n) != col vector length $(length(v))"))
    out = Vector{Any}(undef, m)
    for i in 1:m
        acc = R.zero
        for j in 1:n
            acc = scalar_add(R, acc, scalar_mul(R, A[i, j], v[j]))
        end
        out[i] = acc
    end
    return out
end

function ring_mat_equal(R::EffectiveScalarRing, A::Matrix, B::Matrix)::Bool
    size(A) == size(B) || return false
    for idx in eachindex(A)
        scalar_eq(R, A[idx], B[idx]) == :EQUAL || return false
    end
    return true
end

# ---------------------------------------------------------------------------
# 2. ModuleMatrixRealization
# ---------------------------------------------------------------------------

"""
    ModuleMatrixRealization

Matrix realization of a module homomorphism `T : F → G` between finite-rank free modules
`F` and `G` over `R`, preserving exact domain/codomain/basis identities, side (`:left`/`:right`),
and matrix coordinate convention (`:left_row_coordinate`, `:right_column_coordinate`, or
`:column_coordinate` for verified commutative rings).
"""
struct ModuleMatrixRealization
    hom::EffectiveModuleHom
    domain_free::EffectiveModule
    codomain_free::EffectiveModule
    scalar_ring::EffectiveScalarRing
    side::Symbol
    convention::Symbol
    matrix::Matrix{Any}
    verified::Bool
    verification_details::Dict{Symbol, Any}
end

Base.show(io::IO, mr::ModuleMatrixRealization) =
    print(io, "ModuleMatrixRealization($(mr.hom.name), size=$(size(mr.matrix)), conv=$(mr.convention))")

"""
    matrix_realization(T::EffectiveModuleHom; convention=:auto, verify=true, budget=50_000) -> ModuleMatrixRealization

Extract the exact matrix of a module homomorphism `T : F → G` between finite-rank free
modules `F` and `G` from `T`'s action on `standard_basis(F)`.
- Rejects unverified callbacks (`T.qualification == :unverified_callback`) unless verified first!
- Rejects `:column_coordinate` on `:left` modules over noncommutative rings!
- Independently verifies `coord(T(v)) == apply_matrix(coord(v))` on basis elements and
  (if finite and within budget) all elements of `F`.
"""
function matrix_realization(
        T::EffectiveModuleHom;
        convention::Symbol = :auto,
        verify::Bool = true,
        budget::Int = 50_000)::ModuleMatrixRealization
    F = T.domain
    G = T.codomain
    _assert_free_module(F, "matrix_realization domain")
    _assert_free_module(G, "matrix_realization codomain")
    _assert_compatible_module_pair(F, G, "matrix_realization")
    R = module_scalar_ring(F)

    if T.qualification == :unverified_callback
        # Must verify before building a certified matrix realization
        ev = verify_module_homomorphism(T; budget=budget)
        ev.status == :VERIFIED ||
            throw(ArgumentError("Cannot build matrix realization for unverified/invalid callback $(T.name): $(ev.explanation)"))
    end

    conv = if convention == :auto
        F.side == :left ? :left_row_coordinate : :right_column_coordinate
    else
        convention
    end
    conv in VALID_MODULE_MATRIX_CONVENTIONS ||
        throw(ArgumentError("Invalid matrix convention $(repr(conv)); expected one of $(VALID_MODULE_MATRIX_CONVENTIONS)"))

    if conv == :column_coordinate && F.side == :left && R.is_commutative != :VERIFIED
        throw(ArgumentError("Convention :column_coordinate is INVALID for left modules over noncommutative/unverified-commutative ring '$(R.name)'. Use :left_row_coordinate."))
    end
    if conv == :left_row_coordinate && F.side != :left
        throw(ArgumentError("Convention :left_row_coordinate requires a :left module (got $(F.side))."))
    end
    if conv == :right_column_coordinate && F.side != :right
        throw(ArgumentError("Convention :right_column_coordinate requires a :right module (got $(F.side))."))
    end

    n = free_basis_length(F)
    m = free_basis_length(G)
    sb = standard_basis(F)

    M = if conv == :left_row_coordinate
        # n × m matrix: row i = coord(T(e_i))
        mat = Matrix{Any}(undef, n, m)
        for i in 1:n
            cs = coordinates(G, evaluate_hom(T, sb[i]))
            for j in 1:m
                mat[i, j] = cs[j]
            end
        end
        mat
    else
        # m × n matrix: col j = coord(T(e_j))
        mat = Matrix{Any}(undef, m, n)
        for j in 1:n
            cs = coordinates(G, evaluate_hom(T, sb[j]))
            for i in 1:m
                mat[i, j] = cs[i]
            end
        end
        mat
    end

    # Independent verification of matrix action against T
    ver_ok = true
    checked_count = 0
    if verify
        test_vecs = if F.is_complete_finite && F.elements !== nothing && length(F.elements) <= budget
            F.elements
        else
            # Check standard basis + zero + sum of basis vectors
            tv = Any[F.zero]
            append!(tv, sb)
            if n >= 2
                push!(tv, mod_add(F, sb[1], sb[2]))
            end
            tv
        end
        for v in test_vecs
            checked_count += 1
            cv = coordinates(F, v)
            ctv = coordinates(G, evaluate_hom(T, v))
            pred = conv == :left_row_coordinate ? ring_rowvec_mat(R, cv, M) : ring_mat_colvec(R, M, cv)
            if length(pred) != length(ctv) || !all(i -> scalar_eq(R, pred[i], ctv[i]) == :EQUAL, eachindex(ctv))
                ver_ok = false
                break
            end
        end
    end

    return ModuleMatrixRealization(
        T, F, G, R, F.side, conv, M, ver_ok,
        Dict{Symbol, Any}(:checked_vectors => checked_count, :size => size(M))
    )
end

"""
    compose_matrix_realizations(M_T::ModuleMatrixRealization, M_S::ModuleMatrixRealization) -> NamedTuple

Compose matrix realizations corresponding to `T ∘ S : domain(S) → codomain(T)`:
- Strictly checks `M_S.codomain_free.module_id == M_T.domain_free.module_id` and matching convention!
- For `:left_row_coordinate`: `coord((T∘S)(v)) = (coord(v) * B_S) * B_T = coord(v) * (B_S * B_T)`!
- For `:right_column_coordinate` / `:column_coordinate`: `coord((T∘S)(v)) = A_T * (A_S * coord(v)) = (A_T * A_S) * coord(v)`!
- Cross-checks against `matrix_realization(compose_module_homs(T, S))`.
"""
function compose_matrix_realizations(M_T::ModuleMatrixRealization, M_S::ModuleMatrixRealization)
    M_S.codomain_free.module_id == M_T.domain_free.module_id ||
        throw(ArgumentError("Cannot compose matrix realizations: intermediate module mismatch ('$(M_S.codomain_free.name)' vs '$(M_T.domain_free.name)')."))
    M_T.convention == M_S.convention ||
        throw(ArgumentError("Matrix convention mismatch: $(M_T.convention) vs $(M_S.convention)."))
    R = M_T.scalar_ring
    prod_mat = M_T.convention == :left_row_coordinate ?
        ring_mat_mul(R, M_S.matrix, M_T.matrix) :
        ring_mat_mul(R, M_T.matrix, M_S.matrix)

    comp_hom = compose_module_homs(M_T.hom, M_S.hom)
    direct_mr = matrix_realization(comp_hom; convention=M_T.convention, verify=true)
    agrees = ring_mat_equal(R, prod_mat, direct_mr.matrix)
    return (
        matrix = prod_mat,
        convention = M_T.convention,
        composed_hom = comp_hom,
        direct_realization = direct_mr,
        agrees_with_composition = agrees,
    )
end

# ---------------------------------------------------------------------------
# 3. General Module Equation Solving: f(x) = b
#    (Automatic Strategy Selection: GEN4C Field Elimination vs. Finite Search vs. UNSUPPORTED)
# ---------------------------------------------------------------------------

"""
    ModuleEquationSolution

Structured solution to `f(x) = b` for a module homomorphism `f : M → N` and `b ∈ N`.
Distinguishes:
- `:UNIQUE_SOLUTION`
- `:ALL_SOLUTIONS_FINITE` (exact finite coset `x₀ + ker(f)`)
- `:PARAMETRIZED_FIELD_SOLUTIONS` (via GEN4C Gauss-Jordan with `EliminationTrace`)
- `:NO_SOLUTION` (exhaustive finite proof or GEN4C `InconsistencyCertificate`)
- `:UNSUPPORTED` (non-field infinite ring or unverified callback; NEVER silently divides!)
"""
struct ModuleEquationSolution
    status::Symbol
    strategy::Symbol
    particular::Any
    solutions::Union{Nothing, Vector{Any}}
    kernel_submodule::Union{Nothing, EffectiveSubmodule}
    nullspace_basis::Union{Nothing, Vector{Any}}
    gen4c_result::Any
    verified::Bool
    reason::String
    metrics::Dict{Symbol, Any}
end

"""
    solve_module_equation(f::EffectiveModuleHom, b; strategy=:auto, budget=200_000) -> ModuleEquationSolution

Solve `f(x) = b` for `x ∈ domain(f)`:
- Validates `b ∈ codomain(f)` (rejecting floats and foreign elements!).
- If `strategy == :gauss_jordan`: requires free modules over a verified field with `CoefficientDomain`;
  explicitly returns `:UNSUPPORTED` for non-fields (e.g. `ℤ/4ℤ`, `ℤ`, `M₂(𝔽₂)`).
- If `strategy == :auto`:
  1. Uses GEN4C `solve_exact_linear_system` if `f` is between finite-rank free modules over
     a verified field carrying a `CoefficientDomain` (e.g. `ℚ`, `𝔽_p`, `AlgebraicExtensionDomain`, `VerifiedFiniteFieldDomain`).
  2. Otherwise, if `domain(f)` is complete finite, uses exact finite enumeration + kernel coset
     verification (`x₀ + ker(f)`), independently checking every solution!
  3. Otherwise returns `:UNSUPPORTED`.
"""
function solve_module_equation(
        f::EffectiveModuleHom,
        b;
        strategy::Symbol = :auto,
        budget::Int = 200_000)::ModuleEquationSolution
    M = f.domain; N = f.codomain
    if b isa AbstractFloat
        throw(ArgumentError("Floating-point RHS $(repr(b)) is not allowed in exact module equation solving."))
    end
    N.is_valid(b) || throw(ArgumentError("RHS $(repr(b)) is not a valid element of codomain $(N.name)."))

    can_field_gj = (M.kind == :free || M.kind == :extension_module) &&
                   (N.kind == :free || N.kind == :extension_module) &&
                   M.side in (:left, :right) &&
                   module_scalar_ring(M).is_field == :VERIFIED &&
                   module_scalar_ring(M).coeff_domain !== nothing

    if strategy == :gauss_jordan && !can_field_gj
        return ModuleEquationSolution(
            :UNSUPPORTED, :gauss_jordan, nothing, nothing, nothing, nothing, nothing, false,
            "Gauss-Jordan elimination requires finite-rank free modules over a verified field CoefficientDomain; $(M.name) → $(N.name) does not qualify (division by non-units is prohibited).",
            Dict{Symbol, Any}()
        )
    end

    use_gj = (strategy == :gauss_jordan) || (strategy == :auto && can_field_gj)

    if use_gj
        R = module_scalar_ring(M)
        dom = R.coeff_domain::CoefficientDomain
        C = coeff_type(dom)
        conv = M.side == :left ? :column_coordinate : :right_column_coordinate
        mr = matrix_realization(f; convention=conv, verify=true)
        m_rows, n_cols = size(mr.matrix)
        A_typed = Matrix{C}(undef, m_rows, n_cols)
        for i in 1:m_rows, j in 1:n_cols
            A_typed[i, j] = coeff_coerce(dom, mr.matrix[i, j])
        end
        b_coords = coordinates(N, b)
        b_typed = C[coeff_coerce(dom, c) for c in b_coords]
        unks = [scalar_unknown("x_$(j)", dom) for j in 1:n_cols]
        sys = ExactLinearSystem{typeof(dom), C}(dom, A_typed, b_typed, unks, ScalarConstraint[],
            Dict{Symbol, Any}(:source => "phase4a_module_equation"))
        res = solve_exact_linear_system(sys; max_steps=budget,
            completeness_scope="exact free module over $(coeff_domain_name(dom))")

        if res.status == :NO_SOLUTION
            return ModuleEquationSolution(
                :NO_SOLUTION, :gen4c_gauss_jordan, nothing, Any[], nothing, nothing, res, true,
                "No solution (certified by GEN4C InconsistencyCertificate over $(coeff_domain_name(dom))).",
                res.metrics
            )
        elseif res.status == :UNIQUE_SOLUTION || res.status == :PARAMETRIZED_ALL_SOLUTIONS
            ss = res.solution_space
            x0 = module_element(M, Any[c for c in ss.particular])
            # Independently verify f(x0) == b in the actual module!
            ver_ok = (mod_eq(N, evaluate_hom(f, x0), b) == :EQUAL)
            ns_vecs = Any[module_element(M, Any[c for c in v]) for v in ss.nullspace_basis]
            for v in ns_vecs
                if mod_eq(N, evaluate_hom(f, v), N.zero) != :EQUAL
                    ver_ok = false
                end
            end
            st = res.status == :UNIQUE_SOLUTION ? :UNIQUE_SOLUTION : :PARAMETRIZED_FIELD_SOLUTIONS
            return ModuleEquationSolution(
                st, :gen4c_gauss_jordan, x0, res.status == :UNIQUE_SOLUTION ? Any[x0] : nothing,
                nothing, ns_vecs, res, ver_ok,
                "Solved via GEN4C Gauss-Jordan over $(coeff_domain_name(dom)) (rank=$(ss.rank), nullity=$(ss.dimension)).",
                res.metrics
            )
        else
            return ModuleEquationSolution(
                res.status, :gen4c_gauss_jordan, nothing, nothing, nothing, nothing, res, false,
                res.reason, res.metrics
            )
        end
    end

    # General finite module solver (works for ANY finite ring, including ℤ/4ℤ, M₂(𝔽₂), 𝔽₂[ε]/(ε²))
    if M.is_complete_finite && M.elements !== nothing
        elems = _dedup_module_elements(M, M.elements)
        if length(elems) > budget
            return ModuleEquationSolution(
                :RESOURCE_LIMIT, :finite_complete_search, nothing, nothing, nothing, nothing, nothing, false,
                "Module size $(length(elems)) exceeds budget $(budget).",
                Dict{Symbol, Any}(:module_size => length(elems))
            )
        end
        sols = Any[]
        evals = 0
        for x in elems
            evals += 1
            fx = evaluate_hom(f, x)
            d = mod_eq(N, fx, b)
            if d == :UNKNOWN
                return ModuleEquationSolution(
                    :INCONCLUSIVE, :finite_complete_search, nothing, nothing, nothing, nothing, nothing, false,
                    "Codomain equality undecided at x = $(repr(x)).",
                    Dict{Symbol, Any}(:evals => evals)
                )
            elseif d == :EQUAL
                push!(sols, x)
            end
        end

        ker_res = module_kernel(f; budget=budget)
        if isempty(sols)
            return ModuleEquationSolution(
                :NO_SOLUTION, :finite_complete_search, nothing, Any[], ker_res.submodule, nothing, nothing, true,
                "Exhaustive search over all $(length(elems)) elements of $(M.name) proved f(x) = $(repr(b)) has NO solution.",
                Dict{Symbol, Any}(:evals => evals, :module_size => length(elems))
            )
        end

        x0 = sols[1]
        # Independently verify that sols == x0 + ker(f)
        coset = Any[mod_add(M, x0, k) for k in ker_res.elements]
        coset_ok = (length(coset) == length(sols)) &&
                   all(s -> _elem_in_list(M, s, coset), sols) &&
                   all(c -> _elem_in_list(M, c, sols), coset) &&
                   all(s -> mod_eq(N, evaluate_hom(f, s), b) == :EQUAL, sols)

        st = length(sols) == 1 ? :UNIQUE_SOLUTION : :ALL_SOLUTIONS_FINITE
        return ModuleEquationSolution(
            st, :finite_complete_search, x0, sols, ker_res.submodule, nothing, nothing, coset_ok,
            "Found complete finite solution coset x₀ + ker(f) of size $(length(sols)) in $(M.name) (verified=$(coset_ok)).",
            Dict{Symbol, Any}(:evals => evals, :module_size => length(elems), :kernel_size => length(ker_res.elements))
        )
    end

    return ModuleEquationSolution(
        :UNSUPPORTED, :none, nothing, nothing, nothing, nothing, nothing, false,
        "No applicable exact solver for $(f.name): $(M.name) → $(N.name) (neither complete finite nor finite-rank free over a verified field CoefficientDomain).",
        Dict{Symbol, Any}()
    )
end

# ---------------------------------------------------------------------------
# 4. GEN4D EffectiveLinearSpace Bridge (Free K-Module over Verified Field → EffectiveLinearSpace)
# ---------------------------------------------------------------------------

"""
    free_module_to_linear_space(F::EffectiveModule; space_id=F.name) -> EffectiveLinearSpace

Bridge a finite-rank free `K`-module `F` over a verified field `CoefficientDomain` to a
GEN4D `EffectiveLinearSpace`. Strictly refuses non-free modules and non-field scalar rings!
"""
function free_module_to_linear_space(F::EffectiveModule; space_id::String = F.name)
    _assert_free_module(F, "free_module_to_linear_space")
    R = module_scalar_ring(F)
    (R.is_field == :VERIFIED && R.coeff_domain !== nothing && coeff_is_field(R.coeff_domain)) ||
        throw(ArgumentError("free_module_to_linear_space requires a verified field CoefficientDomain; ring '$(R.name)' has is_field=$(R.is_field)."))
    n = free_basis_length(F)
    labels = get(F.metadata, :basis_labels, String["e_$(i)" for i in 1:n])
    return free_coordinate_space(space_id, R.coeff_domain, n; labels=labels)
end

# ---------------------------------------------------------------------------
# 5. Phase 3D Field Extension L/K as a Finite-Rank Free K-Module
# ---------------------------------------------------------------------------

"""
    extension_as_left_module(L::AlgebraicExtension; emb=canonical_embedding(L), name=nothing) -> EffectiveModule

Interpret a Phase 3D finite simple algebraic field extension `L/K` as a finite-rank free
left `K`-module:
- Scalar ring: `K = effective_scalar_ring(L.base_domain)`.
- Scalar action: `a · b := ι(a) * b`, where `ι : K → L` is the verified `FieldEmbedding`
  (distinct from `L`'s internal ring multiplication!).
- Standard basis: the Phase 3D power basis `B = (1, α, ..., α^{n-1})`.
- Coordinates & reconstruction delegate directly to Phase 3D `ext_coordinates` and `ext_reconstruct`.
"""
function extension_as_left_module(
        L::AlgebraicExtension{D, C};
        emb::FieldEmbedding = canonical_embedding(L),
        name::Union{Nothing, String} = nothing) where {D<:CoefficientDomain, C}
    emb.verified || throw(ArgumentError("FieldEmbedding $(emb) is not verified."))
    emb.source_domain == L.base_domain ||
        throw(ArgumentError("Embedding source '$(emb.source_name)' does not match base field '$(coeff_domain_name(L.base_domain))'."))

    K_ring = effective_scalar_ring(L.base_domain)
    DL = effective_coefficient_domain(L)
    pb = power_basis(L)
    n = pb.degree
    mname = name === nothing ? "$(L.name)_as_$(K_ring.name)_module" : name

    is_fin = coeff_is_finite(DL)
    elems = is_fin ? Any[e for e in coeff_elements(DL)] : nothing

    meta = Dict{Symbol, Any}(
        :extension => L,
        :embedding => emb,
        :power_basis => pb,
        :free_rank => n,
        :standard_basis => Any[b for b in pb.elements],
        :basis_labels => copy(pb.labels),
        :ibn_status => :VERIFIED_IBN,
        :is_free => true,
        :coord_fn => v -> ext_coordinates(pb, v),
        :reconstruct_fn => cs -> ext_reconstruct(pb, C[coeff_coerce(L.base_domain, c) for c in cs]),
    )

    return effective_left_module(
        K_ring, mname;
        elements = elems,
        is_complete_finite = is_fin,
        is_valid = x -> (x isa AlgebraicExtensionElement && x.extension.fingerprint == L.fingerprint),
        eq_decider = (x, y) -> (x == y ? :EQUAL : :NOT_EQUAL),
        add = (x, y) -> x + y,
        neg = x -> -x,
        zero = ext_zero(L),
        action = (a, b) -> embed_element(emb, a) * b,
        kind = :extension_module,
        metadata = meta,
        verify = false
    )
end

"""
    left_multiplication_hom(L_mod::EffectiveModule, a::AlgebraicExtensionElement; name=nothing) -> EffectiveModuleHom

Construct the `K`-linear left multiplication operator `T_a : L → L`, `b ↦ a * b`, as an
`EffectiveModuleHom` on `L_mod = extension_as_left_module(L)`.
Its `matrix_realization(T_a; convention=:column_coordinate)` reproduces Phase 3D
`multiplication_matrix(a).matrix` identically!
"""
function left_multiplication_hom(
        L_mod::EffectiveModule,
        a::AlgebraicExtensionElement;
        name::Union{Nothing, String} = nothing)
    L_mod.kind == :extension_module ||
        throw(ArgumentError("left_multiplication_hom requires an :extension_module created by extension_as_left_module."))
    L_mod.is_valid(a) ||
        throw(ArgumentError("Element $(repr(a)) does not belong to $(L_mod.name)."))
    hname = name === nothing ? "T_mul($(a))" : name
    return effective_module_hom(L_mod, L_mod, b -> a * b;
        name=hname, qualification=:algebraic_derivation, verify=false)
end
