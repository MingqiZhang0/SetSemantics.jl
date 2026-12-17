# Algebra Phase 5A — Tensor Products of Linear Maps & Bifunctoriality
#
# Mathematical contracts:
# - Given f : M → M' and g : N → N', constructs f ⊗ g : M ⊗ N → M' ⊗ N'
#   satisfying (f ⊗ g)(x ⊗ y) = f(x) ⊗ g(y) via the universal property of M ⊗ N
#   applied to the bilinear map (x, y) ↦ τ'(f(x), g(y)).
# - Supports non-square (rectangular) maps K^m → K^p, K^n → K^q.
# - Supports finitely presented PID module homomorphisms represented by lifts
#   F : R^m → R^{m'}, G : R^n → R^{n'} with relation-descent verification and
#   lift-independence (different lifts of the same hom induce the same tensor hom).
# - Verifies bifunctoriality:
#     id_M ⊗ id_N = id_{M⊗N}
#     (f₂ ∘ f₁) ⊗ (g₂ ∘ g₁) = (f₂ ⊗ g₂) ∘ (f₁ ⊗ g₁)
#     (f₁ + f₂) ⊗ g = f₁ ⊗ g + f₂ ⊗ g
# - Isomorphism transport: if f, g are verified isomorphisms, constructs f⁻¹ ⊗ g⁻¹
#   and verifies bidirectional composition.
# - Explicitly does NOT inherit injectivity (non-flatness: 2 : Z → Z tensored with Z/2Z is 0).

"""
    PresentedModuleHom{E}

A verified `R`-module homomorphism `f : M → M'` between finitely presented PID modules
`M = R^m / im(A)` and `M' = R^{m'} / im(A')`, represented by a matrix lift
`F : R^m → R^{m'}` with descent witness `Y` (`F * A = A' * Y`).
"""
struct PresentedModuleHom{E}
    hom_id::UInt64
    name::String
    domain::FinitelyPresentedModule{E}
    codomain::FinitelyPresentedModule{E}
    matrix_lift::RingMatrix{E}
    descent_witness::RingMatrix{E}
end

Base.show(io::IO, f::PresentedModuleHom) =
    print(io, "PresentedModuleHom($(f.name): $(f.domain.name) → $(f.codomain.name))")

function presented_module_hom(
        M::FinitelyPresentedModule{E},
        Mp::FinitelyPresentedModule{E},
        F::RingMatrix{E};
        name::String = "f")::PresentedModuleHom{E} where {E}
    _assert_same_pid(M.ring, Mp.ring, "presented_module_hom")
    F.nrows == Mp.num_generators && F.ncols == M.num_generators ||
        throw(DimensionMismatch("Lift size $(F.nrows)×$(F.ncols) != $(Mp.num_generators)×$(M.num_generators)."))
    desc = _verify_pid_descent(F, M.relation_matrix, Mp.relation_matrix)
    desc.ok || throw(ArgumentError("Matrix lift $(name) does not descend from $(M.name) to $(Mp.name) at column $(desc.failed_col)."))
    hid = hash((:PresentedModuleHom, _p5a_presented_module_id(M), _p5a_presented_module_id(Mp), F.entries))
    return PresentedModuleHom{E}(hid, name, M, Mp, copy(F), desc.witness_Y)
end

function compose_presented_homs(
        f2::PresentedModuleHom{E},
        f1::PresentedModuleHom{E};
        name::Union{Nothing, String} = nothing)::PresentedModuleHom{E} where {E}
    _p5a_presented_module_id(f1.codomain) == _p5a_presented_module_id(f2.domain) ||
        throw(ArgumentError("Cannot compose $(f2.name) ∘ $(f1.name): domain/codomain mismatch."))
    F = ring_mat_mul_pid(f2.matrix_lift, f1.matrix_lift)
    nm = name === nothing ? "$(f2.name)∘$(f1.name)" : name
    return presented_module_hom(f1.domain, f2.codomain, F; name=nm)
end

function identity_presented_hom(M::FinitelyPresentedModule{E}; name::String = "id_$(M.name)")::PresentedModuleHom{E} where {E}
    I_m = ring_identity_matrix(M.ring, M.num_generators)
    return presented_module_hom(M, M, I_m; name=name)
end

# ---------------------------------------------------------------------------
# 1. Tensor Product of Linear Maps: f ⊗ g
# ---------------------------------------------------------------------------

"""
    tensor_linear_map(f::EffectiveLinearMap, g::EffectiveLinearMap;
        domain_tensor=nothing, codomain_tensor=nothing, budget=default_tensor_budget(), name=nothing) -> TensorLinearMap

Constructs `f ⊗ g : V ⊗ W → V' ⊗ W'` via the universal property of `V ⊗ W`
applied to `(x, y) ↦ f(x) ⊗ g(y)`. Supports arbitrary rectangular maps.
"""
function tensor_linear_map(
        f::EffectiveLinearMap,
        g::EffectiveLinearMap;
        domain_tensor::Union{Nothing, EffectiveTensorProduct} = nothing,
        codomain_tensor::Union{Nothing, EffectiveTensorProduct} = nothing,
        budget::TensorComputationBudget = default_tensor_budget(),
        name::Union{Nothing, String} = nothing)::TensorLinearMap
    _assert_certified_linear_map(f, "tensor_linear_map (f)")
    _assert_certified_linear_map(g, "tensor_linear_map (g)")
    _assert_same_scalar_field(f.domain, g.domain, "tensor_linear_map (domains)")

    T_dom = domain_tensor === nothing ?
        vector_space_tensor_product(f.domain, g.domain; budget=budget) : domain_tensor
    T_cod = codomain_tensor === nothing ?
        vector_space_tensor_product(f.codomain, g.codomain; budget=budget) : codomain_tensor

    T_dom.left_id == f.domain.space_id || throw(ArgumentError("domain_tensor left space != f.domain."))
    T_dom.right_id == g.domain.space_id || throw(ArgumentError("domain_tensor right space != g.domain."))
    T_cod.left_id == f.codomain.space_id || throw(ArgumentError("codomain_tensor left space != f.codomain."))
    T_cod.right_id == g.codomain.space_id || throw(ArgumentError("codomain_tensor right space != g.codomain."))

    m, n = length(T_dom.left_basis), length(T_dom.right_basis)
    gen_vals = Matrix{Any}(undef, m, n)
    for i in 1:m, j in 1:n
        fx = f(T_dom.left_basis.vectors[i])
        gy = g(T_dom.right_basis.vectors[j])
        gen_vals[i, j] = pure_tensor(T_cod, fx, gy).value
    end
    nm = name === nothing ? "($(f.name)⊗$(g.name))" : name
    b_fg = bilinear_map_from_generator_values(f.domain, g.domain, T_cod.space, gen_vals;
        left_basis=T_dom.left_basis, right_basis=T_dom.right_basis,
        codomain_basis=T_cod.tensor_basis, name="τ'∘($(f.name)×$(g.name))")
    return extend_bilinear_map(T_dom, b_fg; name=nm)
end

"""
    tensor_linear_map(f::PresentedModuleHom{E}, g::PresentedModuleHom{E};
        domain_tensor=nothing, codomain_tensor=nothing, budget=default_tensor_budget(), name=nothing) -> TensorLinearMap

Constructs `f ⊗ g : M ⊗ N → M' ⊗ N'` for finitely presented PID module homomorphisms,
strictly verifying relation descent `(F ⊗ G) D = D' Y`.
"""
function tensor_linear_map(
        f::PresentedModuleHom{E},
        g::PresentedModuleHom{E};
        domain_tensor::Union{Nothing, EffectiveTensorProduct} = nothing,
        codomain_tensor::Union{Nothing, EffectiveTensorProduct} = nothing,
        budget::TensorComputationBudget = default_tensor_budget(),
        name::Union{Nothing, String} = nothing)::TensorLinearMap where {E}
    _assert_same_pid(f.domain.ring, g.domain.ring, "tensor_linear_map (presented)")
    T_dom = domain_tensor === nothing ?
        presented_module_tensor_product(f.domain, g.domain; budget=budget) : domain_tensor
    T_cod = codomain_tensor === nothing ?
        presented_module_tensor_product(f.codomain, g.codomain; budget=budget) : codomain_tensor

    T_dom.left_id == _p5a_presented_module_id(f.domain) || throw(ArgumentError("domain_tensor left != f.domain."))
    T_dom.right_id == _p5a_presented_module_id(g.domain) || throw(ArgumentError("domain_tensor right != g.domain."))
    T_cod.left_id == _p5a_presented_module_id(f.codomain) || throw(ArgumentError("codomain_tensor left != f.codomain."))
    T_cod.right_id == _p5a_presented_module_id(g.codomain) || throw(ArgumentError("codomain_tensor right != g.codomain."))

    FG = _pid_kron_mat(f.matrix_lift, g.matrix_lift)
    nm = name === nothing ? "($(f.name)⊗$(g.name))" : name
    return tensor_linear_map_from_lift(T_dom, T_cod.space, FG; name=nm)
end

"""
    compose_tensor_linear_maps(L2::TensorLinearMap, L1::TensorLinearMap, T_mid::EffectiveTensorProduct; name=nothing) -> TensorLinearMap

Composes `L2 : T_mid → P` with `L1 : T_dom → T_mid.space`.
"""
function compose_tensor_linear_maps(
        L2::TensorLinearMap,
        L1::TensorLinearMap,
        T_mid::EffectiveTensorProduct;
        name::Union{Nothing, String} = nothing)::TensorLinearMap
    L2.domain_tensor.tensor_id == T_mid.tensor_id || throw(ArgumentError("L2 domain != T_mid."))
    nm = name === nothing ? "$(L2.name)∘$(L1.name)" : name
    if L1.kind == :vector_space
        L1.codomain_id == T_mid.space.space_id || throw(ArgumentError("L1 codomain != T_mid.space."))
        comp_lm = compose_linear_maps(L2.linear_map, L1.linear_map; name=nm)
        mat = linear_map_matrix(comp_lm; domain_basis=L1.domain_tensor.tensor_basis).matrix
        mid = hash((:TensorLinearMap, :vector_space, L1.domain_tensor.tensor_id, L2.codomain_id, mat))
        return TensorLinearMap(mid, nm, :vector_space, L1.domain_tensor, L2.codomain, L2.codomain_id,
            L1.ring_id, comp_lm, mat, nothing, nothing, true)
    elseif L1.kind == :presented_pid
        L1.codomain_id == _p5a_presented_module_id(T_mid.space) || throw(ArgumentError("L1 codomain != T_mid.space."))
        comp_mat = ring_mat_mul_pid(L2.matrix_lift, L1.matrix_lift)
        return tensor_linear_map_from_lift(L1.domain_tensor, L2.codomain, comp_mat; name=nm)
    end
    throw(ArgumentError("Unsupported kind $(L1.kind)"))
end

"""
    is_zero_tensor_linear_map(L::TensorLinearMap) -> Bool

Checks whether `L : T → P` is the zero homomorphism (useful for non-flatness counterexamples!).
"""
function is_zero_tensor_linear_map(L::TensorLinearMap)::Bool
    T = L.domain_tensor
    if L.kind == :vector_space
        m, n = length(T.left_basis), length(T.right_basis)
        for i in 1:m, j in 1:n
            t_ij = pure_tensor(T, T.left_basis.vectors[i], T.right_basis.vectors[j])
            (vector_iszero(L.codomain, L(t_ij)) == :EQUAL || vector_iszero(L.codomain, L(t_ij)) === true) || return false
        end
        return true
    elseif L.kind == :presented_pid
        R = T.space.ring
        decomp_P = decompose_presented_module(L.codomain)
        zero_P = fill(pid_zero(R), L.codomain.num_generators)
        m, n = T.left_module.num_generators, T.right_module.num_generators
        for i in 1:m, j in 1:n
            e_i = [idx == i ? pid_one(R) : pid_zero(R) for idx in 1:m]
            f_j = [idx == j ? pid_one(R) : pid_zero(R) for idx in 1:n]
            t_ij = pure_tensor(T, e_i, f_j)
            presented_mod_equal(decomp_P, L(t_ij), zero_P) || return false
        end
        return true
    end
    return false
end

"""
    tensor_isomorphism_inverse(f_inv, g_inv, T_dom, T_cod) -> NamedTuple

Given inverse maps `f_inv : M' → M`, `g_inv : N' → N`, constructs `f⁻¹ ⊗ g⁻¹ : T_cod → T_dom`.
"""
function tensor_isomorphism_inverse(f, g, f_inv, g_inv, T_dom::EffectiveTensorProduct, T_cod::EffectiveTensorProduct)
    fg = tensor_linear_map(f, g; domain_tensor=T_dom, codomain_tensor=T_cod)
    fg_inv = tensor_linear_map(f_inv, g_inv; domain_tensor=T_cod, codomain_tensor=T_dom)
    comp_dom = compose_tensor_linear_maps(fg_inv, fg, T_cod)
    comp_cod = compose_tensor_linear_maps(fg, fg_inv, T_dom)

    if T_dom.kind == :vector_space
        id_dom = tensor_linear_map(identity_linear_map(T_dom.left_module), identity_linear_map(T_dom.right_module);
            domain_tensor=T_dom, codomain_tensor=T_dom)
        id_cod = tensor_linear_map(identity_linear_map(T_cod.left_module), identity_linear_map(T_cod.right_module);
            domain_tensor=T_cod, codomain_tensor=T_cod)
    else
        id_dom = tensor_linear_map(identity_presented_hom(T_dom.left_module), identity_presented_hom(T_dom.right_module);
            domain_tensor=T_dom, codomain_tensor=T_dom)
        id_cod = tensor_linear_map(identity_presented_hom(T_cod.left_module), identity_presented_hom(T_cod.right_module);
            domain_tensor=T_cod, codomain_tensor=T_cod)
    end
    ok = compare_tensor_linear_maps(comp_dom, id_dom) && compare_tensor_linear_maps(comp_cod, id_cod)
    return (forward = fg, inverse = fg_inv, verified = ok)
end
