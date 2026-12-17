# Algebra Phase 5A — Module-Valued Bilinear Maps & Balanced Maps
#
# Mathematical contracts:
# - For commutative ring R and R-modules M, N, P, a bilinear map b : M × N -> P
#   satisfies biadditivity, left/right R-linearity, and R-balance b(r m, n) = b(m, r n).
# - Supports:
#   1. Finite-dimensional vector spaces V × W -> P over a shared verified field K,
#      specified by generator values b(e_i, f_j) ∈ P (guaranteed bilinear by construction).
#   2. Finitely presented PID modules M × N -> P over a shared EffectiveEuclideanDomain R,
#      specified by generator images b(e_i, f_j) ∈ R^p representing classes in P = R^p/im(C),
#      with exact relation-descent verification via Phase 4C `solve_pid_linear_system`.
#   3. Phase 4D `BilinearPairing` adaptation as a special case V × W -> K^1 without losing
#      pairing identity or evidence.
#   4. Arbitrary Julia callbacks: explicitly marked `:UNVERIFIED_CALLBACK` unless exhaustively
#      verified on a finite domain within budget; NEVER accepted as verified universal maps
#      based on random sampling.

const VALID_BILINEAR_MAP_QUALIFICATIONS = (
    :VERIFIED_FREE_GENERATOR_EXTENSION,
    :VERIFIED_PRESENTED_DESCENT,
    :VERIFIED_PAIRING_ADAPTER,
    :VERIFIED_FINITE_EXHAUSTIVE,
    :UNVERIFIED_CALLBACK,
)

"""
    BilinearModuleMap

A module-valued bilinear map `b : M × N → P` over a commutative base ring `R`.
"""
struct BilinearModuleMap
    map_id::UInt64
    name::String
    kind::Symbol                        # :vector_space, :presented_pid, :callback
    qualification::Symbol               # one of VALID_BILINEAR_MAP_QUALIFICATIONS
    left_module::Any                    # EffectiveVectorSpace or FinitelyPresentedModule
    right_module::Any                   # EffectiveVectorSpace or FinitelyPresentedModule
    codomain::Any                       # EffectiveVectorSpace or FinitelyPresentedModule
    left_id::UInt64
    right_id::UInt64
    codomain_id::UInt64
    ring_id::UInt64
    left_basis::Any                     # VectorSpaceBasis or nothing
    right_basis::Any                    # VectorSpaceBasis or nothing
    codomain_basis::Any                 # VectorSpaceBasis or nothing
    # Generator values:
    # - for :vector_space: matrix (dim P) × (m*n) of field coords, plus raw generator vectors
    # - for :presented_pid: RingMatrix{E} of size p × (m*n) (lift L) + descent witness Y
    coord_matrix::Any
    generator_values::Any
    descent_witness::Any
    callback_fn::Union{Nothing, Function}
    source_pairing::Union{Nothing, BilinearPairing}
    verified::Bool
end

const EffectiveBilinearMap = BilinearModuleMap

Base.show(io::IO, b::BilinearModuleMap) =
    print(io, "BilinearModuleMap($(b.name): $(b.left_module.name) × $(b.right_module.name) → $(b.codomain.name), qual=$(b.qualification))")

# ---------------------------------------------------------------------------
# 1. Vector-Space Bilinear Module Maps
# ---------------------------------------------------------------------------

"""
    bilinear_map_from_generator_values(V::EffectiveVectorSpace, W::EffectiveVectorSpace,
        P::EffectiveVectorSpace, gen_vals::AbstractMatrix;
        left_basis=nothing, right_basis=nothing, codomain_basis=nothing, name="b") -> BilinearModuleMap

Constructs the unique K-bilinear map `b : V × W → P` sending `(e_i, f_j) ↦ gen_vals[i, j] ∈ P`.
Guaranteed bilinear by construction on verified bases `B_V, B_W`.
"""
function bilinear_map_from_generator_values(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        P::EffectiveVectorSpace,
        gen_vals::AbstractMatrix;
        left_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        right_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        codomain_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::String = "b")::BilinearModuleMap
    _assert_same_scalar_field(V, W, "bilinear_map_from_generator_values (V, W)")
    _assert_same_scalar_field(V, P, "bilinear_map_from_generator_values (V, P)")
    BV = left_basis === nothing ? _p4d_default_basis(V) : left_basis
    BW = right_basis === nothing ? _p4d_default_basis(W) : right_basis
    BP = codomain_basis === nothing ? _p4d_default_basis(P) : codomain_basis
    BV.space.space_id == V.space_id || throw(ArgumentError("left_basis does not belong to V."))
    BW.space.space_id == W.space_id || throw(ArgumentError("right_basis does not belong to W."))
    BP.space.space_id == P.space_id || throw(ArgumentError("codomain_basis does not belong to P."))

    m, n, p = length(BV), length(BW), length(BP)
    size(gen_vals) == (m, n) ||
        throw(DimensionMismatch("gen_vals size $(size(gen_vals)) != ($(m), $(n))."))

    d = V.scalar_field.coeff_domain
    L = Matrix{Any}(undef, p, m * n)
    gv_copy = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        v_ij = gen_vals[i, j]
        _assert_vector_in_space(P, v_ij, "bilinear_map_from_generator_values gen_vals[$(i),$(j)]")
        gv_copy[i, j] = v_ij
        coords = _p4d_coords_in_basis(BP, v_ij)
        col = tensor_pair_index(i, j, n)
        for r in 1:p
            L[r, col] = coeff_coerce(d, coords[r])
        end
    end

    ring_id = hash((:ScalarField, V.scalar_field.ring_id))
    mid = hash((:BilinearModuleMap, :vector_space, V.space_id, W.space_id, P.space_id,
                BV.basis_id, BW.basis_id, BP.basis_id, L))
    return BilinearModuleMap(
        mid, name, :vector_space, :VERIFIED_FREE_GENERATOR_EXTENSION,
        V, W, P, V.space_id, W.space_id, P.space_id, ring_id,
        BV, BW, BP, L, gv_copy, nothing, nothing, nothing, true
    )
end

"""
    bilinear_map_from_coordinates(V::EffectiveVectorSpace, W::EffectiveVectorSpace,
        P::EffectiveVectorSpace, L::AbstractMatrix;
        left_basis=nothing, right_basis=nothing, codomain_basis=nothing, name="b") -> BilinearModuleMap

Constructs `b : V × W → P` directly from its `dim(P) × (dim(V)*dim(W))` coordinate matrix `L`
in `index(i, j) = (i - 1) * n + j` order.
"""
function bilinear_map_from_coordinates(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        P::EffectiveVectorSpace,
        L::AbstractMatrix;
        left_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        right_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        codomain_basis::Union{Nothing, VectorSpaceBasis} = nothing,
        name::String = "b")::BilinearModuleMap
    _assert_same_scalar_field(V, W, "bilinear_map_from_coordinates (V, W)")
    _assert_same_scalar_field(V, P, "bilinear_map_from_coordinates (V, P)")
    BV = left_basis === nothing ? _p4d_default_basis(V) : left_basis
    BW = right_basis === nothing ? _p4d_default_basis(W) : right_basis
    BP = codomain_basis === nothing ? _p4d_default_basis(P) : codomain_basis
    m, n, p = length(BV), length(BW), length(BP)
    size(L) == (p, m * n) ||
        throw(DimensionMismatch("Coordinate matrix size $(size(L)) != ($(p), $(m*n))."))
    d = V.scalar_field.coeff_domain
    gen_vals = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        col = tensor_pair_index(i, j, n)
        cvec = Any[coeff_coerce(d, L[r, col]) for r in 1:p]
        gen_vals[i, j] = reconstruct_vector(BP, cvec)
    end
    return bilinear_map_from_generator_values(V, W, P, gen_vals;
        left_basis=BV, right_basis=BW, codomain_basis=BP, name=name)
end

# ---------------------------------------------------------------------------
# 2. Finitely Presented PID Module Bilinear Maps
# ---------------------------------------------------------------------------

"""
    _verify_pid_descent(L::RingMatrix{E}, D::RingMatrix{E}, C::RingMatrix{E}) -> NamedTuple

Checks whether `L(im(D)) ⊆ im(C)` by solving `C * y_k = L * d_k` for each column `d_k` of `D`
using Phase 4C `solve_pid_linear_system`. Returns `(ok, witness_Y, failed_col, residual)`.
"""
function _verify_pid_descent(L::RingMatrix{E}, D::RingMatrix{E}, C::RingMatrix{E}) where {E}
    R = L.ring
    LD = ring_mat_mul_pid(L, D) # p × num_rels
    num_rels = LD.ncols
    p = C.nrows
    c_cols = C.ncols

    Y_entries = fill(pid_zero(R), c_cols, num_rels)
    for k in 1:num_rels
        rhs = E[LD.entries[r, k] for r in 1:p]
        # If rhs is already zero, y_k = 0 is a valid witness even when C has 0 columns
        if all(x -> pid_iszero(R, x), rhs)
            continue
        end
        if c_cols == 0
            return (ok = false, witness_Y = nothing, failed_col = k, residual = rhs)
        end
        sol = solve_pid_linear_system(C, rhs)
        if sol.status != :SOLVED
            return (ok = false, witness_Y = nothing, failed_col = k, residual = rhs)
        end
        for r in 1:c_cols
            Y_entries[r, k] = sol.particular[r]
        end
    end
    Y = ring_matrix(R, Y_entries)
    # Independent check: L * D == C * Y
    CY = ring_mat_mul_pid(C, Y)
    if !ring_mat_eq(LD, CY)
        return (ok = false, witness_Y = nothing, failed_col = 0, residual = nothing)
    end
    return (ok = true, witness_Y = Y, failed_col = 0, residual = nothing)
end

"""
    bilinear_map_from_generator_values(M::FinitelyPresentedModule{E}, N::FinitelyPresentedModule{E},
        P::FinitelyPresentedModule{E}, gen_vals::AbstractMatrix; name="b") -> BilinearModuleMap

Constructs a verified `R`-bilinear map `b : M × N → P` from generator images
`gen_vals[i, j] ∈ R^p` (representing classes in `P = R^p / im(C)`).
Strictly verifies that the induced lift `L : R^{mn} → R^p` descends modulo
`D = [A ⊗ I_n   I_m ⊗ B]` into `im(C)` via Phase 4C `solve_pid_linear_system`.
Rejects any invalid generator images with a concrete relation-violation error.
"""
function bilinear_map_from_generator_values(
        M::FinitelyPresentedModule{E},
        N::FinitelyPresentedModule{E},
        P::FinitelyPresentedModule{E},
        gen_vals::AbstractMatrix;
        name::String = "b")::BilinearModuleMap where {E}
    _assert_same_pid(M.ring, N.ring, "bilinear_map_from_generator_values (M, N)")
    _assert_same_pid(M.ring, P.ring, "bilinear_map_from_generator_values (M, P)")
    R = M.ring
    m, n, p = M.num_generators, N.num_generators, P.num_generators
    size(gen_vals) == (m, n) ||
        throw(DimensionMismatch("gen_vals size $(size(gen_vals)) != ($(m), $(n))."))

    L_entries = Matrix{E}(undef, p, m * n)
    gv_copy = Matrix{Vector{E}}(undef, m, n)
    for i in 1:m, j in 1:n
        v = gen_vals[i, j]
        length(v) == p || throw(DimensionMismatch("gen_vals[$(i),$(j)] length $(length(v)) != $(p)."))
        v_coerced = E[pid_coerce(R, v[r]) for r in 1:p]
        gv_copy[i, j] = v_coerced
        col = tensor_pair_index(i, j, n)
        for r in 1:p
            L_entries[r, col] = v_coerced[r]
        end
    end
    L = ring_matrix(R, L_entries)

    # Build tensor relation matrix D = [A ⊗ I_n   I_m ⊗ B]
    I_n = ring_identity_matrix(R, n)
    I_m = ring_identity_matrix(R, m)
    D_left = _pid_kron_mat(M.relation_matrix, I_n)
    D_right = _pid_kron_mat(I_m, N.relation_matrix)
    D = _pid_hcat(D_left, D_right)

    desc = _verify_pid_descent(L, D, P.relation_matrix)
    if !desc.ok
        throw(ArgumentError(
            "Generator values do NOT descend to a well-defined bilinear map $(M.name) × $(N.name) → $(P.name): " *
            "relation column $(desc.failed_col) maps to $(desc.residual) ∉ im(C)."))
    end

    mid_M = _p5a_presented_module_id(M)
    mid_N = _p5a_presented_module_id(N)
    mid_P = _p5a_presented_module_id(P)
    rid = _p5a_pid_ring_id(R)
    map_id = hash((:BilinearModuleMap, :presented_pid, mid_M, mid_N, mid_P, L.entries))
    return BilinearModuleMap(
        map_id, name, :presented_pid, :VERIFIED_PRESENTED_DESCENT,
        M, N, P, mid_M, mid_N, mid_P, rid,
        nothing, nothing, nothing, L, gv_copy, desc.witness_Y, nothing, nothing, true
    )
end

# ---------------------------------------------------------------------------
# 3. Phase 4D BilinearPairing Adapter & Callback Wrapper
# ---------------------------------------------------------------------------

"""
    bilinear_map_from_pairing(B::BilinearPairing; codomain_space=nothing, name=nothing) -> BilinearModuleMap

Adapts a Phase 4D scalar-valued `BilinearPairing` `B : V × W → K` into a
`BilinearModuleMap` `V × W → K^1` while preserving `B`'s identity and evidence.
"""
function bilinear_map_from_pairing(
        B::BilinearPairing;
        codomain_space::Union{Nothing, EffectiveVectorSpace} = nothing,
        name::Union{Nothing, String} = nothing)::BilinearModuleMap
    K_space = codomain_space === nothing ?
        coordinate_vector_space(B.field, 1; name="$(coeff_domain_name(B.field))^1") :
        codomain_space
    _p5a_dim(K_space) == 1 ||
        throw(ArgumentError("codomain_space for BilinearPairing adapter must be 1-dimensional."))
    _assert_same_scalar_field(B.left_space, K_space, "bilinear_map_from_pairing")

    m, n = size(B.gram)
    BP = _p4d_default_basis(K_space)
    gen_vals = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        gen_vals[i, j] = reconstruct_vector(BP, Any[B.gram[i, j]])
    end
    b = bilinear_map_from_generator_values(B.left_space, B.right_space, K_space, gen_vals;
        left_basis=B.left_basis, right_basis=B.right_basis, codomain_basis=BP,
        name=(name === nothing ? B.name : name))
    return BilinearModuleMap(
        b.map_id, b.name, :vector_space, :VERIFIED_PAIRING_ADAPTER,
        b.left_module, b.right_module, b.codomain,
        b.left_id, b.right_id, b.codomain_id, b.ring_id,
        b.left_basis, b.right_basis, b.codomain_basis,
        b.coord_matrix, b.generator_values, nothing, nothing, B, true
    )
end

"""
    construct_bilinear_map(M, N, P, fn::Function; name="b_cb") -> BilinearModuleMap

Wraps an arbitrary Julia callback `fn(x, y) -> p` as an `:UNVERIFIED_CALLBACK`
`BilinearModuleMap`. It is NEVER treated as verified for universal tensor extension
unless independently qualified (e.g. exhaustive finite verification).
"""
function construct_bilinear_map(
        V::EffectiveVectorSpace,
        W::EffectiveVectorSpace,
        P::EffectiveVectorSpace,
        fn::Function;
        name::String = "b_cb")::BilinearModuleMap
    _assert_same_scalar_field(V, W, "construct_bilinear_map (V, W)")
    _assert_same_scalar_field(V, P, "construct_bilinear_map (V, P)")
    ring_id = hash((:ScalarField, V.scalar_field.ring_id))
    mid = hash((:BilinearModuleMap, :callback, V.space_id, W.space_id, P.space_id, name, objectid(fn)))
    return BilinearModuleMap(
        mid, name, :callback, :UNVERIFIED_CALLBACK,
        V, W, P, V.space_id, W.space_id, P.space_id, ring_id,
        nothing, nothing, nothing, nothing, nothing, nothing, fn, nothing, false
    )
end

# ---------------------------------------------------------------------------
# 4. Evaluation, Verification, Balance, Restriction & Composition
# ---------------------------------------------------------------------------

"""
    evaluate_bilinear_map(b::BilinearModuleMap, x, y)

Evaluates `b(x, y) ∈ P`.
"""
function evaluate_bilinear_map(b::BilinearModuleMap, x, y)
    if b.kind == :vector_space
        _assert_vector_in_space(b.left_module, x, "evaluate_bilinear_map (left)")
        _assert_vector_in_space(b.right_module, y, "evaluate_bilinear_map (right)")
        d = b.left_module.scalar_field.coeff_domain
        xc = _p4d_coords_in_basis(b.left_basis, x)
        yc = _p4d_coords_in_basis(b.right_basis, y)
        xy = _coeff_kron_vec(d, xc, yc)
        p_coords = _p4d_mat_vec_mul(d, b.coord_matrix, xy)
        return reconstruct_vector(b.codomain_basis, p_coords)
    elseif b.kind == :presented_pid
        R = b.left_module.ring
        length(x) == b.left_module.num_generators ||
            throw(DimensionMismatch("Left representative length $(length(x)) != $(b.left_module.num_generators)."))
        length(y) == b.right_module.num_generators ||
            throw(DimensionMismatch("Right representative length $(length(y)) != $(b.right_module.num_generators)."))
        xy = _pid_kron_vec(R, x, y)
        return ring_mat_vec_mul(b.coord_matrix, xy)
    elseif b.kind == :callback
        return b.callback_fn(x, y)
    else
        throw(ArgumentError("Unknown BilinearModuleMap kind: $(b.kind)"))
    end
end

(b::BilinearModuleMap)(x, y) = evaluate_bilinear_map(b, x, y)

"""
    is_balanced_map(b::BilinearModuleMap, r, x, y) -> Bool

Checks the balance relation `b(r·x, y) == b(x, r·y)` on a specific triple `(r, x, y)`.
"""
function is_balanced_map(b::BilinearModuleMap, r, x, y)::Bool
    if b.kind == :vector_space || b.kind == :callback
        rc = coeff_coerce(b.left_module.scalar_field.coeff_domain, r)
        rx = vector_scale(b.left_module, rc, x)
        ry = vector_scale(b.right_module, rc, y)
        return _p5a_vec_eq(b.codomain, evaluate_bilinear_map(b, rx, y), evaluate_bilinear_map(b, x, ry))
    elseif b.kind == :presented_pid
        R = b.left_module.ring
        rc = pid_coerce(R, r)
        rx = [pid_mul(R, rc, pid_coerce(R, xi)) for xi in x]
        ry = [pid_mul(R, rc, pid_coerce(R, yi)) for yi in y]
        decomp_P = decompose_presented_module(b.codomain)
        return presented_mod_equal(decomp_P, evaluate_bilinear_map(b, rx, y), evaluate_bilinear_map(b, x, ry))
    end
    return false
end

"""
    verify_bilinear_map(b::BilinearModuleMap) -> TensorVerificationResult

Independently verifies that `b` is a legitimate module-valued bilinear map.
Unverified callbacks are rejected (never promoted by sampling).
"""
function verify_bilinear_map(b::BilinearModuleMap)::TensorVerificationResult
    checks = Dict{Symbol, Bool}()
    if b.kind == :callback
        checks[:is_callback_verified] = false
        return TensorVerificationResult(
            false, :MISSING_EVIDENCE, :UNVERIFIED, checks,
            "Unverified Julia callback cannot be certified as globally bilinear without exhaustive finite verification or structural construction.",
            nothing
        )
    elseif b.kind == :vector_space
        V, W, P = b.left_module, b.right_module, b.codomain
        checks[:left_id] = (b.left_id == V.space_id)
        checks[:right_id] = (b.right_id == W.space_id)
        checks[:codomain_id] = (b.codomain_id == P.space_id)
        checks[:same_field] = (V.scalar_field.ring_id == W.scalar_field.ring_id == P.scalar_field.ring_id)
        BV, BW, BP = b.left_basis, b.right_basis, b.codomain_basis
        m, n, p = length(BV), length(BW), length(BP)
        checks[:matrix_dims] = (size(b.coord_matrix) == (p, m * n))
        # Verify generator values match coord_matrix
        gen_ok = true
        for i in 1:m, j in 1:n
            val = evaluate_bilinear_map(b, BV.vectors[i], BW.vectors[j])
            if !_p5a_vec_eq(P, val, b.generator_values[i, j])
                gen_ok = false
                break
            end
        end
        checks[:generator_values_match] = gen_ok
        ok = all(values(checks))
        return TensorVerificationResult(ok, ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
            ok ? "Verified K-bilinear map by basis generator extension." : "Bilinear map verification failed.", nothing)
    elseif b.kind == :presented_pid
        M, N, P = b.left_module, b.right_module, b.codomain
        R = M.ring
        checks[:same_ring] = (_p5a_pid_ring_id(M.ring) == _p5a_pid_ring_id(N.ring) == _p5a_pid_ring_id(P.ring))
        m, n, p = M.num_generators, N.num_generators, P.num_generators
        checks[:matrix_dims] = (b.coord_matrix.nrows == p && b.coord_matrix.ncols == m * n)
        I_n = ring_identity_matrix(R, n)
        I_m = ring_identity_matrix(R, m)
        D = _pid_hcat(_pid_kron_mat(M.relation_matrix, I_n), _pid_kron_mat(I_m, N.relation_matrix))
        LD = ring_mat_mul_pid(b.coord_matrix, D)
        descent_ok = (b.descent_witness !== nothing) &&
                     ring_mat_eq(LD, ring_mat_mul_pid(P.relation_matrix, b.descent_witness))
        checks[:relation_descent] = descent_ok
        ok = all(values(checks))
        return TensorVerificationResult(ok, ok ? :VERIFIED : :FAILED, :EXACT_COMPUTATIONAL, checks,
            ok ? "Verified R-bilinear map on finitely presented modules (LD = CY)." : "Presented bilinear map descent verification failed.", nothing)
    end
    return TensorVerificationResult(false, :UNSUPPORTED, :UNVERIFIED, checks, "Unsupported kind $(b.kind).", nothing)
end

"""
    compose_bilinear_output(f::EffectiveLinearMap, b::BilinearModuleMap; name=nothing) -> BilinearModuleMap

Forms the composite bilinear map `f ∘ b : V × W → Q` for `b : V × W → P` and `f : P → Q`.
"""
function compose_bilinear_output(
        f::EffectiveLinearMap,
        b::BilinearModuleMap;
        name::Union{Nothing, String} = nothing)::BilinearModuleMap
    b.kind == :vector_space || throw(ArgumentError("compose_bilinear_output with EffectiveLinearMap requires a :vector_space BilinearModuleMap."))
    _assert_certified_linear_map(f, "compose_bilinear_output")
    f.domain.space_id == b.codomain.space_id ||
        throw(ArgumentError("Codomain of b does not match domain of f."))
    m, n = length(b.left_basis), length(b.right_basis)
    gen_vals = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        gen_vals[i, j] = f(b.generator_values[i, j])
    end
    return bilinear_map_from_generator_values(b.left_module, b.right_module, f.codomain, gen_vals;
        left_basis=b.left_basis, right_basis=b.right_basis,
        name=(name === nothing ? "$(f.name)∘$(b.name)" : name))
end

"""
    restrict_bilinear_map(b::BilinearModuleMap, U_left::VectorSubspace, U_right::VectorSubspace; name=nothing) -> BilinearModuleMap

Restricts a vector-space bilinear map `b : V × W → P` to subspaces `U_left ⊆ V`, `U_right ⊆ W`.
"""
function restrict_bilinear_map(
        b::BilinearModuleMap,
        U_left::VectorSubspace,
        U_right::VectorSubspace;
        name::Union{Nothing, String} = nothing)::BilinearModuleMap
    b.kind == :vector_space || throw(ArgumentError("restrict_bilinear_map requires a :vector_space BilinearModuleMap."))
    U_left.ambient.space_id == b.left_module.space_id ||
        throw(ArgumentError("U_left is not a subspace of b.left_module."))
    U_right.ambient.space_id == b.right_module.space_id ||
        throw(ArgumentError("U_right is not a subspace of b.right_module."))
    d = b.left_module.scalar_field.coeff_domain
    UL_space = coordinate_vector_space(d, length(U_left.basis_vectors); name=U_left.name)
    UR_space = coordinate_vector_space(d, length(U_right.basis_vectors); name=U_right.name)
    m, n = length(U_left.basis_vectors), length(U_right.basis_vectors)
    gen_vals = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        gen_vals[i, j] = evaluate_bilinear_map(b, U_left.basis_vectors[i], U_right.basis_vectors[j])
    end
    return bilinear_map_from_generator_values(UL_space, UR_space, b.codomain, gen_vals;
        codomain_basis=b.codomain_basis,
        name=(name === nothing ? "$(b.name)|($(U_left.name)×$(U_right.name))" : name))
end
