# Algebra Phase 2C: Effective Free Monoids, Multi-Sorted Free Term Algebras,
# Finite Free Objects with Universal Properties, and Universal Direct Product Bridge.
#
# Mathematical boundaries:
# - Infinite free monoids X* (for X ≠ ∅) and infinite free term algebras T_Σ(X)
#   are represented at Layer C (Effective Generated Structures), NOT as
#   SetSemantics Foundation-certified infinite inductive carriers (see ADR on
#   inductive/finite-sequence carrier boundary).
# - `bounded_enumerate_words` explicitly marks its output as `:bounded_enumeration`,
#   never claiming complete carrier enumeration for non-empty X.
# - Finite free objects (e.g., 1-generator involution, 2-generator semilattice)
#   provide exact universal extension, homomorphism verification, and elementwise
#   uniqueness verification, distinguishing concrete target verification from
#   universally quantified formal theorems.

# ---------------------------------------------------------------------------
# 1. Effective Free Monoid X*
# ---------------------------------------------------------------------------

"""
    FreeMonoidSpec

Effective specification of the free monoid `X*` over a finite set of
`NCGenerator`s (identified by `(id, algebra_id, theory_id, sort_key)`,
never by `display_name`).
"""
struct FreeMonoidSpec
    algebra_id::String
    generators::Vector{NCGenerator}
    gen_set::Set{NCGenerator}
    is_finite::Bool     # true iff isempty(generators) (only {ε})
end

function free_monoid(algebra_id::String, generators::Vector{NCGenerator})
    seen = Set{NCGenerator}()
    for g in generators
        g in seen && throw(ArgumentError("Duplicate generator '$(g.id)' in free_monoid"))
        g.algebra_id == algebra_id ||
            throw(ArgumentError("Generator '$(g.id)' belongs to algebra '$(g.algebra_id)', expected '$(algebra_id)'"))
        push!(seen, g)
    end
    return FreeMonoidSpec(algebra_id, copy(generators), seen, isempty(generators))
end

"""
    FreeMonoidWord

An element of the effective free monoid `X*`, represented as an immutable
tuple of `NCGenerator`s bound to a specific `FreeMonoidSpec`.
"""
struct FreeMonoidWord
    monoid_id::String
    letters::Tuple{Vararg{NCGenerator}}
end

Base.:(==)(u::FreeMonoidWord, v::FreeMonoidWord) =
    u.monoid_id == v.monoid_id && u.letters == v.letters
Base.hash(u::FreeMonoidWord, h::UInt) = hash((:FreeMonoidWord, u.monoid_id, u.letters), h)
Base.length(w::FreeMonoidWord) = length(w.letters)

empty_word(fm::FreeMonoidSpec) = FreeMonoidWord(fm.algebra_id, ())

function free_word(fm::FreeMonoidSpec, letters::AbstractVector{NCGenerator})
    for g in letters
        g in fm.gen_set || throw(ArgumentError("Generator '$(g.id)' does not belong to free monoid '$(fm.algebra_id)'"))
    end
    return FreeMonoidWord(fm.algebra_id, Tuple(letters))
end

free_word(fm::FreeMonoidSpec, g::NCGenerator) = free_word(fm, NCGenerator[g])

"""
    generator_insertion(fm::FreeMonoidSpec, g::NCGenerator) -> FreeMonoidWord

Canonical generator map `η : X → X*`, sending `x ↦ (x)`.
"""
generator_insertion(fm::FreeMonoidSpec, g::NCGenerator) = free_word(fm, g)

function concat_words(u::FreeMonoidWord, v::FreeMonoidWord)::FreeMonoidWord
    u.monoid_id == v.monoid_id ||
        throw(ArgumentError("Cannot concatenate words from different free monoids ('$(u.monoid_id)' vs '$(v.monoid_id)')"))
    return FreeMonoidWord(u.monoid_id, (u.letters..., v.letters...))
end

"""
    bounded_enumerate_words(fm::FreeMonoidSpec, max_length::Int)
        -> NamedTuple{(:words, :is_complete_carrier, :status, :max_length)}

Enumerate all words in `X*` of length `<= max_length`.
Explicitly marks `is_complete_carrier = fm.is_finite` (`true` only when `X = ∅`).
"""
function bounded_enumerate_words(fm::FreeMonoidSpec, max_length::Int)
    max_length >= 0 || throw(ArgumentError("max_length must be >= 0"))
    words = FreeMonoidWord[empty_word(fm)]
    frontier = FreeMonoidWord[empty_word(fm)]
    for _ in 1:max_length
        next_frontier = FreeMonoidWord[]
        for w in frontier
            for g in fm.generators
                nw = FreeMonoidWord(fm.algebra_id, (w.letters..., g))
                push!(words, nw)
                push!(next_frontier, nw)
            end
        end
        frontier = next_frontier
        isempty(frontier) && break
    end
    return (
        words = words,
        is_complete_carrier = fm.is_finite,
        status = fm.is_finite ? :complete_finite_carrier : :bounded_enumeration,
        max_length = max_length,
    )
end

"""
    FreeMonoidExtension

Unique monoid homomorphism `f̄ : X* → M` extending a generator assignment `f : X → M`.
Works for arbitrary (including infinite) target monoids `M` with effective `target_mul`
and `target_one`.
"""
struct FreeMonoidExtension
    free_monoid::FreeMonoidSpec
    assignment::Dict{NCGenerator, Any}
    target_mul::Function
    target_one::Any
    target_eq::Function
    target_valid::Function
end

function extend_free_monoid_map(
        fm::FreeMonoidSpec,
        assignment::AbstractDict{NCGenerator, <:Any};
        target_mul::Function,
        target_one,
        target_eq::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        target_valid::Function = _ -> true)
    target_valid(target_one) || throw(ArgumentError("target_one is not a valid element of target monoid"))
    assign = Dict{NCGenerator, Any}()
    for g in fm.generators
        haskey(assignment, g) || throw(ArgumentError("Missing assignment for generator '$(g.id)'"))
        v = assignment[g]
        target_valid(v) || throw(ArgumentError("Assigned value for '$(g.id)' is not valid in target monoid"))
        assign[g] = v
    end
    return FreeMonoidExtension(fm, assign, target_mul, target_one, target_eq, target_valid)
end

"""
    evaluate_free_extension(ext::FreeMonoidExtension, w::FreeMonoidWord)

Evaluate `f̄(x₁...xₙ) = f(x₁) · ... · f(xₙ)` with `f̄(ε) = e_M`.
"""
function evaluate_free_extension(ext::FreeMonoidExtension, w::FreeMonoidWord)
    w.monoid_id == ext.free_monoid.algebra_id ||
        throw(ArgumentError("Word belongs to '$(w.monoid_id)', expected '$(ext.free_monoid.algebra_id)'"))
    isempty(w.letters) && return ext.target_one
    acc = ext.assignment[w.letters[1]]
    for i in 2:length(w.letters)
        acc = ext.target_mul(acc, ext.assignment[w.letters[i]])
    end
    return acc
end

# ---------------------------------------------------------------------------
# 2. Effective Multi-Sorted Free Term Algebra T_Σ(X)
# ---------------------------------------------------------------------------

"""
    FreeGenerator

A sorted free generator in a multi-sorted free term algebra `T_Σ(X)`.
Explicitly distinguished from bound formula variables (`AlgVar`).
"""
struct FreeGenerator
    id::String
    algebra_id::String
    carrier::AlgebraicCarrier
end

Base.:(==)(a::FreeGenerator, b::FreeGenerator) =
    a.id == b.id && a.algebra_id == b.algebra_id && a.carrier.decl == b.carrier.decl
Base.hash(a::FreeGenerator, h::UInt) =
    hash((:FreeGenerator, a.id, a.algebra_id, a.carrier.decl.semantic_key), h)

"""
    FreeTermAlgebraSpec

Multi-sorted free term algebra `T_Σ(X)` over a `GenerativeTheorySpec` signature
and sorted `FreeGenerator`s. Terms are represented as `AlgTerm`s whose leaves are
tagged with `free_gen_var_name(g)` and strictly validated against `generators`.
"""
struct FreeTermAlgebraSpec
    algebra_id::String
    signature_spec::GenerativeTheorySpec
    generators::Vector{FreeGenerator}
    gen_by_var_name::Dict{String, FreeGenerator}
end

free_gen_var_name(g::FreeGenerator) = "__freegen__$(g.algebra_id)__$(g.id)"

function free_term_algebra(algebra_id::String, spec::GenerativeTheorySpec, generators::Vector{FreeGenerator})
    carrier_keys = Set(c.decl.semantic_key for c in spec.carriers)
    gen_map = Dict{String, FreeGenerator}()
    for g in generators
        g.algebra_id == algebra_id ||
            throw(ArgumentError("FreeGenerator '$(g.id)' has algebra_id '$(g.algebra_id)', expected '$(algebra_id)'"))
        g.carrier.decl.semantic_key in carrier_keys ||
            throw(ArgumentError("FreeGenerator '$(g.id)' sort '$(g.carrier.decl.semantic_key)' not in spec"))
        vn = free_gen_var_name(g)
        haskey(gen_map, vn) && throw(ArgumentError("Duplicate FreeGenerator '$(g.id)'"))
        gen_map[vn] = g
    end
    return FreeTermAlgebraSpec(algebra_id, spec, copy(generators), gen_map)
end

"""
    free_gen_term(fta::FreeTermAlgebraSpec, g::FreeGenerator) -> AlgVar

Canonical insertion `η_s : X_s → T_Σ(X)_s` producing a validated `AlgTerm`.
"""
function free_gen_term(fta::FreeTermAlgebraSpec, g::FreeGenerator)::AlgVar
    vn = free_gen_var_name(g)
    haskey(fta.gen_by_var_name, vn) ||
        throw(ArgumentError("FreeGenerator '$(g.id)' does not belong to free term algebra '$(fta.algebra_id)'"))
    return alg_var(vn, g.carrier)
end

"""
    free_app_term(fta::FreeTermAlgebraSpec, op::UniversalOperation, args::Vector{<:AlgTerm}) -> AlgApp

Form a validated compound term `ω(t₁, ..., tₙ) ∈ T_Σ(X)`. Fails closed if `op` is
not in `fta.signature_spec`, arity mismatches, or any argument sort mismatches.
"""
function free_app_term(fta::FreeTermAlgebraSpec, op::UniversalOperation, args::Vector{<:AlgTerm})::AlgApp
    op_keys = Set(operation_key(o) for o in fta.signature_spec.operations)
    operation_key(op) in op_keys ||
        throw(ArgumentError("Operation '$(operation_key(op))' is not in signature"))
    sig = operation_signature(op)
    in_sorts = input_sorts(sig)
    length(args) == length(in_sorts) ||
        throw(ArgumentError("Arity mismatch for '$(operation_key(op))': expected $(length(in_sorts)), got $(length(args))"))
    for (i, (a, expected_s)) in enumerate(zip(args, in_sorts))
        _validate_free_term(fta, a)
        term_carrier(a).decl == expected_s.decl ||
            throw(ArgumentError("Sort mismatch at arg $(i) of '$(operation_key(op))': expected $(expected_s.decl.semantic_key), got $(term_carrier(a).decl.semantic_key)"))
    end
    return alg_app(op, args...)
end

function _validate_free_term(fta::FreeTermAlgebraSpec, t::AlgTerm)
    if t isa AlgVar
        haskey(fta.gen_by_var_name, t.name) ||
            throw(ArgumentError("Variable '$(t.name)' is not a declared FreeGenerator of '$(fta.algebra_id)' (bound AlgVars cannot masquerade as free generators)"))
        return true
    elseif t isa AlgApp
        op_keys = Set(operation_key(o) for o in fta.signature_spec.operations)
        operation_key(t.op) in op_keys ||
            throw(ArgumentError("Operation '$(operation_key(t.op))' not in signature"))
        for a in t.args
            _validate_free_term(fta, a)
        end
        return true
    end
    throw(ArgumentError("Unsupported AlgTerm subtype: $(typeof(t))"))
end

"""
    FreeTermExtension

Unique Σ-homomorphism `eval_f : T_Σ(X) → A` extending a sorted generator
assignment `f_s : X_s → A_s` to an effective target Σ-algebra `A`.
"""
struct FreeTermExtension
    free_algebra::FreeTermAlgebraSpec
    target_rep::EffectiveRepresentation
    assignment::Dict{FreeGenerator, Any}
end

function extend_free_term_map(
        fta::FreeTermAlgebraSpec,
        target_rep::EffectiveRepresentation,
        assignment::AbstractDict{FreeGenerator, <:Any})
    assign = Dict{FreeGenerator, Any}()
    for g in fta.generators
        haskey(assignment, g) || throw(ArgumentError("Missing assignment for FreeGenerator '$(g.id)'"))
        has_effective_carrier(target_rep, g.carrier) ||
            throw(ArgumentError("Target representation lacks carrier '$(g.carrier.decl.semantic_key)'"))
        ec = get_effective_carrier(target_rep, g.carrier)
        val = assignment[g]
        ec.is_valid_element(val) ||
            throw(ArgumentError("Assigned value $(repr(val)) for '$(g.id)' is invalid in '$(g.carrier.decl.semantic_key)'"))
        assign[g] = val
    end
    return FreeTermExtension(fta, target_rep, assign)
end

function evaluate_free_term_extension(ext::FreeTermExtension, t::AlgTerm)
    _validate_free_term(ext.free_algebra, t)
    env = Dict{String, Any}(free_gen_var_name(g) => v for (g, v) in ext.assignment)
    res = evaluate_term(ext.free_algebra.signature_spec, ext.target_rep, t; env=env)
    is_success(res) || throw(ArgumentError("Free term evaluation failed: $(res.explanation)"))
    return res.value
end

# ---------------------------------------------------------------------------
# 3. Finite Free Objects & Universal Properties
# ---------------------------------------------------------------------------

"""
    FiniteFreeInvolution

The finite free algebra on 1 generator `a` for the equational theory of
involutions `σ(σ(x)) = x`.
Elements: `[:a, :sigma_a]` with `σ(:a) = :sigma_a`, `σ(:sigma_a) = :a`.
"""
struct FiniteFreeInvolution
    elements::Vector{Symbol}
    generator::Symbol
    sigma::Function
end

function finite_free_involution()
    sigma(x::Symbol) = x == :a ? :sigma_a : (x == :sigma_a ? :a : throw(ArgumentError("Invalid element $(x)")))
    return FiniteFreeInvolution([:a, :sigma_a], :a, sigma)
end

"""
    extend_involution_map(free_inv::FiniteFreeInvolution, target_sigma::Function, target_u;
        target_eq = (x, y) -> (x == y ? :EQUAL : :NOT_EQUAL))
        -> NamedTuple

Given any target involution `(A, σ_A)` and `u ∈ A` satisfying `σ_A(σ_A(u)) = u`,
construct the unique involution homomorphism `f̄ : F(a) → A` with `f̄(a) = u`,
`f̄(σ(a)) = σ_A(u)`.
Verifies:
1. Target satisfies `σ_A(σ_A(u)) = u` (fails closed otherwise).
2. `f̄` preserves `σ` on all elements of `F(a)`.
3. `f̄(a) = u`.
4. Uniqueness: any homomorphism `g` with `g(a) = u` must satisfy `g(σ(a)) = σ_A(g(a)) = σ_A(u) = f̄(σ(a))`.
Note: `f̄` is NOT required to be injective (e.g. if `σ_A(u) = u`, `f̄` is still a valid unique homomorphism).
"""
function extend_involution_map(
        free_inv::FiniteFreeInvolution,
        target_sigma::Function,
        target_u;
        target_eq::Function = (x, y) -> (x == y ? :EQUAL : :NOT_EQUAL))
    su = target_sigma(target_u)
    ssu = target_sigma(su)
    if target_eq(ssu, target_u) != :EQUAL
        return (
            status = :INVALID_TARGET_THEORY,
            hom = nothing,
            preserves_sigma = false,
            is_injective = false,
            uniqueness_argument = "Target fails involution law σ(σ(u)) = u",
        )
    end
    hom(x::Symbol) = x == :a ? target_u : (x == :sigma_a ? su : throw(ArgumentError("Invalid element $(x)")))
    # Verify homomorphism preservation on all elements
    pres = all(x -> target_eq(hom(free_inv.sigma(x)), target_sigma(hom(x))) == :EQUAL, free_inv.elements)
    inj = (target_eq(target_u, su) != :EQUAL)
    return (
        status = :SUCCESS,
        hom = hom,
        preserves_sigma = pres,
        is_injective = inj,
        uniqueness_argument = "For any involution homomorphism g with g(a) = u: g(a) = u = f̄(a) and g(σ(a)) = σ_A(g(a)) = σ_A(u) = f̄(σ(a)).",
        evidence_tier = :effective_universal_extension,
    )
end

"""
    FiniteFreeSemilattice

The finite free semilattice (associative, commutative, idempotent binary op, no nullary)
on 2 generators `a, b`. Elements are non-empty subsets `[:a, :b, :ab]` with union op.
"""
struct FiniteFreeSemilattice
    elements::Vector{Set{Symbol}}
    gen_a::Set{Symbol}
    gen_b::Set{Symbol}
    join::Function
end

function finite_free_semilattice()
    ga = Set([:a])
    gb = Set([:b])
    gab = Set([:a, :b])
    return FiniteFreeSemilattice([ga, gb, gab], ga, gb, union)
end

function extend_semilattice_map(
        free_sl::FiniteFreeSemilattice,
        target_join::Function,
        val_a,
        val_b;
        target_eq::Function = (x, y) -> (x == y ? :EQUAL : :NOT_EQUAL))
    val_ab = target_join(val_a, val_b)
    # Check semilattice laws on the generated image {val_a, val_b, val_ab}
    imgs = Any[val_a, val_b, val_ab]
    for x in imgs
        target_eq(target_join(x, x), x) == :EQUAL ||
            return (status=:INVALID_TARGET_THEORY, hom=nothing, preserves_join=false,
                uniqueness_argument="Target fails idempotence on $(repr(x))")
    end
    for x in imgs, y in imgs
        target_eq(target_join(x, y), target_join(y, x)) == :EQUAL ||
            return (status=:INVALID_TARGET_THEORY, hom=nothing, preserves_join=false,
                uniqueness_argument="Target fails commutativity on ($(repr(x)), $(repr(y)))")
    end
    for x in imgs, y in imgs, z in imgs
        target_eq(target_join(target_join(x, y), z), target_join(x, target_join(y, z))) == :EQUAL ||
            return (status=:INVALID_TARGET_THEORY, hom=nothing, preserves_join=false,
                uniqueness_argument="Target fails associativity")
    end
    hom(s::Set{Symbol}) = s == free_sl.gen_a ? val_a :
                          (s == free_sl.gen_b ? val_b :
                          (s == Set([:a, :b]) ? val_ab : throw(ArgumentError("Invalid semilattice element $(s)"))))
    pres = all(x -> all(y -> target_eq(hom(free_sl.join(x, y)), target_join(hom(x), hom(y))) == :EQUAL,
                        free_sl.elements), free_sl.elements)
    return (
        status = :SUCCESS,
        hom = hom,
        preserves_join = pres,
        uniqueness_argument = "For any semilattice homomorphism g with g({a})=u, g({b})=v: g({a,b}) = g({a}∪{b}) = g({a})⋆g({b}) = u⋆v = f̄({a,b}).",
        evidence_tier = :effective_universal_extension,
    )
end

# ---------------------------------------------------------------------------
# 4. Formal Universal Product Bridge (ST1 + ST2)
# ---------------------------------------------------------------------------

"""
    construct_universal_product_with_pairing(theory::TheorySnapshot,
        A::AlgebraicCarrier, f_A::UnaryOperation,
        B::AlgebraicCarrier, f_B::UnaryOperation,
        C::AlgebraicCarrier, g_CA::MapDeclaration, g_CA_resp,
        g_CB::MapDeclaration, g_CB_resp,
        key::String, name::String) -> NamedTuple

Formal bridge reusing ST1 (`construct_direct_product_unary_algebra`) and ST2
(`construct_product_pairing_map`) to obtain:
- Constructed product carrier `P = A × B` with canonical projections `π₁, π₂`
- Componentwise unary operation `R_f` with `KernelChecked` totality & functionality
- Unique pairing map `⟨g_CA, g_CB⟩ : C → A × B` with `KernelChecked` projections
  `π₁ ∘ ⟨g_CA, g_CB⟩ = g_CA` and `π₂ ∘ ⟨g_CA, g_CB⟩ = g_CB`.
"""
function construct_universal_product_with_pairing(
        theory::TheorySnapshot,
        A::AlgebraicCarrier, f_A::UnaryOperation,
        B::AlgebraicCarrier, f_B::UnaryOperation,
        C::AlgebraicCarrier,
        g_CA::MapDeclaration, g_CA_resp,
        g_CB::MapDeclaration, g_CB_resp,
        key::String, name::String;
        f_A_idempotent::Union{Nothing, AlgebraicEvidence} = nothing,
        f_B_idempotent::Union{Nothing, AlgebraicEvidence} = nothing)
    prod_alg = construct_direct_product_unary_algebra(
        theory, A, f_A, B, f_B, key, name;
        f_A_idempotent=f_A_idempotent, f_B_idempotent=f_B_idempotent)
    t1 = prod_alg.theory
    pairing = construct_product_pairing_map(
        t1, g_CA, g_CA_resp, g_CB, g_CB_resp, C, prod_alg.product_result,
        "$(key)_pairing", "$(name)_Pairing")
    return (
        theory = pairing.theory,
        product_algebra = prod_alg,
        pairing = pairing,
        product_carrier = prod_alg.product_carrier,
        proj1 = prod_alg.product_result.proj1,
        proj2 = prod_alg.product_result.proj2,
        pairing_map = pairing.map_result.map_decl,
    )
end
