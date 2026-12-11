# Algebra Phase 2C: Free Associative K-Algebras, Noncommutative Presentations,
# Ideal-Consistency Verification, Universal Induced Homomorphisms & GEN4B-D Bridge.
#
# Mathematical boundaries:
# - `FreeAssociativeAlgebra` and `PresentedNCAlgebra` live at Layer C/D
#   (Effective Computational Representations), NOT as SetSemantics ST3
#   Foundation-certified quotient carriers.
# - Distinguishes:
#     (1) Free associative algebra K⟨X⟩
#     (2) Generating relation set R ⊆ K⟨X⟩ vs generated two-sided ideal I = (R)
#     (3) Computational presentation K⟨X⟩/I
#     (4) Induced homomorphism φ : K⟨X⟩/I → B vs faithful representation.

"""
    FreeAssociativeAlgebra{D<:CoefficientDomain}

Effective representation of the free unital associative `K`-algebra `K⟨X⟩`
reusing GEN4B `CoefficientDomain`, `NCGenerator`, and `GeneralNCPoly`.
"""
struct FreeAssociativeAlgebra{D<:CoefficientDomain}
    algebra_id::String
    domain::D
    generators::Vector{NCGenerator}
    gen_set::Set{NCGenerator}
end

function free_associative_algebra(algebra_id::String, domain::D, generators::Vector{NCGenerator}) where {D<:CoefficientDomain}
    seen = Set{NCGenerator}()
    for g in generators
        g in seen && throw(ArgumentError("Duplicate generator '$(g.id)' in free_associative_algebra"))
        g.algebra_id == algebra_id ||
            throw(ArgumentError("Generator '$(g.id)' belongs to '$(g.algebra_id)', expected '$(algebra_id)'"))
        push!(seen, g)
    end
    return FreeAssociativeAlgebra{D}(algebra_id, domain, copy(generators), seen)
end

"""
    FreeAlgebraExtension{D<:CoefficientDomain}

Unique unital `K`-algebra homomorphism `f̄ : K⟨X⟩ → B` extending `f : X → B`
via `f̄(Σ_w a_w w) = Σ_w a_w f̄(w)`.
"""
struct FreeAlgebraExtension{D<:CoefficientDomain}
    free_algebra::FreeAssociativeAlgebra{D}
    assignment::Dict{NCGenerator, Any}
    target_add::Function
    target_mul::Function
    target_scale::Function
    target_zero::Any
    target_one::Any
    target_eq::Function
    target_iszero::Function
end

function extend_free_algebra_map(
        free_alg::FreeAssociativeAlgebra{D},
        assignment::AbstractDict{NCGenerator, <:Any};
        target_add::Function = +,
        target_mul::Function = *,
        target_scale::Function = (c, x) -> c * x,
        target_zero,
        target_one,
        target_eq::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        target_iszero::Function = x -> (target_eq(x, target_zero) == :EQUAL)) where {D<:CoefficientDomain}
    assign = Dict{NCGenerator, Any}()
    for g in free_alg.generators
        haskey(assignment, g) || throw(ArgumentError("Missing assignment for generator '$(g.id)'"))
        assign[g] = assignment[g]
    end
    return FreeAlgebraExtension{D}(free_alg, assign, target_add, target_mul, target_scale,
        target_zero, target_one, target_eq, target_iszero)
end

"""
    evaluate_free_algebra_extension(ext::FreeAlgebraExtension, p::GeneralNCPoly)

Evaluate `f̄(p) = Σ_w a_w f̄(w)` in the target unital `K`-algebra `B`.
Preserves noncommutative word order.
"""
function evaluate_free_algebra_extension(ext::FreeAlgebraExtension, p::GeneralNCPoly)
    p.domain == ext.free_algebra.domain ||
        throw(ArgumentError("Polynomial domain $(p.domain) does not match free algebra domain $(ext.free_algebra.domain)"))
    acc = ext.target_zero
    for (w, c) in p.terms
        coeff_iszero(p.domain, c) && continue
        w_val = if isempty(w)
            ext.target_one
        else
            cur = ext.assignment[w[1]]
            for i in 2:length(w)
                cur = ext.target_mul(cur, ext.assignment[w[i]])
            end
            cur
        end
        term_val = ext.target_scale(c, w_val)
        acc = ext.target_add(acc, term_val)
    end
    return acc
end

"""
    verify_presentation_ideal_consistency(pres::PresentedNCAlgebra, sys::NCRewriteSystem)
        -> NamedTuple{(:consistent, :dropped_relations, :invalid_rules, :reason)}

Verify that a rewrite system `sys` is consistent with the two-sided ideal generated
by `pres.relations`:
1. Every rule in `sys.rules` originates from `pres.relations` or a valid derived critical pair.
2. No original relation in `pres.relations` was silently dropped: every `r ∈ pres.relations`
   reduces to `0` under `sys`.
"""
function verify_presentation_ideal_consistency(pres::PresentedNCAlgebra, sys::NCRewriteSystem)
    pres.domain == sys.presentation.domain ||
        return (consistent=false, dropped_relations=String[], invalid_rules=String[],
            reason="Domain mismatch between presentation and rewrite system")
    rel_ids = Set(r.id for r in pres.relations)
    invalid_rules = String[]
    for rule in sys.rules
        sr = rule.source_relation
        if sr === nothing || (!(sr.id in rel_ids) && sr.source_kind != :derived_critical_pair)
            push!(invalid_rules, rule.id)
        end
    end
    dropped = String[]
    for rel in pres.relations
        red = reduce_nc_poly(sys, rel.poly)
        if red.status != :SUCCESS || !iszero(red.polynomial)
            push!(dropped, rel.id)
        end
    end
    ok = isempty(invalid_rules) && isempty(dropped)
    reason = ok ? "All $(length(pres.relations)) original relations reduce to 0 and all $(length(sys.rules)) rules have valid provenance." :
        "Ideal consistency failed: dropped=$(dropped), invalid_rules=$(invalid_rules)"
    return (consistent=ok, dropped_relations=dropped, invalid_rules=invalid_rules, reason=reason)
end

"""
    PresentationHomomorphism{D<:CoefficientDomain}

Result of applying the universal property of a presented algebra `A = K⟨X⟩/(R)`
to a generator assignment `f : X → B`.
- `status == :SUCCESS` iff `f̄(r) = 0` for EVERY defining relation `r ∈ R`.
- `status == :INVALID_RELATION_REALIZATION` if ANY defining relation fails,
  recording `failed_relations` with their residuals.
"""
struct PresentationHomomorphism{D<:CoefficientDomain}
    presentation::PresentedNCAlgebra{D}
    free_extension::FreeAlgebraExtension{D}
    status::Symbol
    verified_relation_ids::Vector{String}
    failed_relations::Vector{Tuple{String, Any}}
    explanation::String
end

function induce_presentation_homomorphism(
        pres::PresentedNCAlgebra{D},
        assignment::AbstractDict{NCGenerator, <:Any};
        target_add::Function = +,
        target_mul::Function = *,
        target_scale::Function = (c, x) -> c * x,
        target_zero,
        target_one,
        target_eq::Function = (a, b) -> (a == b ? :EQUAL : :NOT_EQUAL),
        target_iszero::Function = x -> (target_eq(x, target_zero) == :EQUAL)) where {D<:CoefficientDomain}
    free_alg = free_associative_algebra(pres.id, pres.domain, pres.generators)
    ext = extend_free_algebra_map(free_alg, assignment;
        target_add=target_add, target_mul=target_mul, target_scale=target_scale,
        target_zero=target_zero, target_one=target_one, target_eq=target_eq,
        target_iszero=target_iszero)

    verified = String[]
    failed = Tuple{String, Any}[]
    for rel in pres.relations
        val = evaluate_free_algebra_extension(ext, rel.poly)
        if target_iszero(val)
            push!(verified, rel.id)
        else
            push!(failed, (rel.id, val))
        end
    end

    if !isempty(failed)
        return PresentationHomomorphism{D}(pres, ext, :INVALID_RELATION_REALIZATION,
            verified, failed,
            "Generator assignment failed $(length(failed)) of $(length(pres.relations)) defining relations: $(first.(failed))")
    end

    return PresentationHomomorphism{D}(pres, ext, :SUCCESS,
        verified, failed,
        "All $(length(verified)) defining relations vanish under f̄; unique induced homomorphism φ : K⟨X⟩/(R) → B certified on computational presentation.")
end

function evaluate_presentation_hom(hom::PresentationHomomorphism, p::GeneralNCPoly)
    hom.status == :SUCCESS ||
        throw(ArgumentError("Cannot evaluate invalid PresentationHomomorphism ($(hom.status)): $(hom.explanation)"))
    return evaluate_free_algebra_extension(hom.free_extension, p)
end

"""
    check_matrix_representation_faithfulness(hom::PresentationHomomorphism, basis_words::Vector{NCGenWord})
        -> NamedTuple{(:linearly_independent, :rank, :num_basis_words, :explanation)}

Check whether the images of `basis_words` under a rational matrix `PresentationHomomorphism`
are linearly independent over `ℚ` (via exact `Rational{BigInt}` row echelon reduction).
Distinguishes a mere homomorphism from a faithful representation on a given basis.
"""
function check_matrix_representation_faithfulness(
        hom::PresentationHomomorphism,
        basis_words::Vector{NCGenWord})
    hom.status == :SUCCESS || throw(ArgumentError("PresentationHomomorphism is not valid"))
    dom = hom.presentation.domain
    vecs = Vector{Vector{Rational{BigInt}}}()
    for w in basis_words
        p = gnc_term(dom, coeff_one(dom), w)
        M = evaluate_presentation_hom(hom, p)
        push!(vecs, Rational{BigInt}[Rational{BigInt}(x) for x in vec(M)])
    end
    isempty(vecs) && return (linearly_independent=true, rank=0, num_basis_words=0, explanation="Empty basis")
    m = length(vecs[1])
    k = length(vecs)
    A = Matrix{Rational{BigInt}}(undef, m, k)
    for j in 1:k, i in 1:m
        A[i, j] = vecs[j][i]
    end
    # Exact RREF rank over Q
    r = 0
    row = 1
    for col in 1:k
        row > m && break
        piv = 0
        for i in row:m
            if A[i, col] != 0
                piv = i; break
            end
        end
        piv == 0 && continue
        if piv != row
            A[row, :], A[piv, :] = A[piv, :], A[row, :]
        end
        pv = A[row, col]
        A[row, :] .= A[row, :] ./ pv
        for i in 1:m
            i == row && continue
            f = A[i, col]
            f == 0 && continue
            A[i, :] .-= f .* A[row, :]
        end
        r += 1
        row += 1
    end
    indep = (r == k)
    return (
        linearly_independent = indep,
        rank = r,
        num_basis_words = k,
        explanation = indep ? "Images of all $(k) basis words are linearly independent over Q (rank = $(r))." :
            "Images are linearly dependent over Q (rank = $(r) < $(k)); representation has non-trivial kernel on this span.",
    )
end
