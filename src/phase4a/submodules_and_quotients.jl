# Algebra Phase 4A — Generated Submodules (Reusing Phase 2C `generate_submodule`),
# Kernels, Images, Quotient Modules, Universal Descent, First Isomorphism Theorem &
# Module Presentations.
#
# Mathematical contracts:
# - `generate_effective_submodule` directly delegates to Phase 2C `generate_submodule` /
#   `generate_subalgebra` with fixed scalar sort(s), preserving the original scalar ring R
#   and independently verifying minimality via `verify_generated_subalgebra`.
# - Quotient modules `M/N` ALWAYS keep the exact original scalar ring `R` and verify
#   representative independence across ALL members of every equivalence class.
# - `induce_quotient_homomorphism(Q, f)` verifies `N ⊆ ker(f)` and refuses otherwise.
# - `effective_first_isomorphism_theorem(f)` constructs `M/ker(f) ≅ im(f)` with explicit
#   inverse and verifies BOTH addition and scalar action preservation.

"""
    EffectiveSubmodule

A verified submodule `N ⊆ M` over the exact same scalar ring(s) as `M`, carrying:
- `submodule::EffectiveModule` (the restricted module structure on `N`),
- `parent::EffectiveModule`,
- `inclusion::EffectiveModuleHom` (`ι : N → M`),
- `elements::Vector{Any}`,
- optional Phase 2C `generation_result::GeneratedSubalgebra` and `minimality_verified::Bool`.
"""
struct EffectiveSubmodule
    name::String
    parent::EffectiveModule
    submodule::EffectiveModule
    inclusion::EffectiveModuleHom
    elements::Vector{Any}
    generation_result::Union{Nothing, GeneratedSubalgebra}
    minimality_verified::Bool
    verification::Dict{Symbol, Any}
end

Base.show(io::IO, N::EffectiveSubmodule) =
    print(io, "EffectiveSubmodule($(N.name) ⊆ $(N.parent.name), |N|=$(length(N.elements)))")

function _elem_in_list(M::EffectiveModule, x, list::AbstractVector)::Bool
    return any(y -> mod_eq(M, x, y) == :EQUAL, list)
end

function _dedup_module_elements(M::EffectiveModule, elems::AbstractVector)::Vector{Any}
    out = Any[]
    for x in elems
        _elem_in_list(M, x, out) || push!(out, x)
    end
    return out
end

"""
    verify_submodule(M::EffectiveModule, subset_elements::AbstractVector;
        name="N", verify_module=true) -> NamedTuple

Verify that `subset_elements` forms a genuine submodule of `M`:
- non-empty and contains `0_M`,
- closed under `+`, `-`, and all scalar actions of `M` over the FULL scalar ring(s) of `M`.
Returns `(valid, submodule_obj, reason, counterexample)`.
"""
function verify_submodule(
        M::EffectiveModule,
        subset_elements::AbstractVector;
        name::String = "Sub($(M.name))",
        verify_module::Bool = false)
    elems = Any[]
    for x in subset_elements
        if !M.is_valid(x)
            return (valid=false, submodule_obj=nothing,
                    reason="Element $(repr(x)) is not valid in parent module $(M.name).", counterexample=x)
        end
        _elem_in_list(M, x, elems) || push!(elems, x)
    end

    if !_elem_in_list(M, M.zero, elems)
        return (valid=false, submodule_obj=nothing,
                reason="Subset does not contain zero element 0_M of $(M.name).", counterexample=M.zero)
    end

    # Additive & negation closure
    for a in elems
        na = M.neg(a)
        if !_elem_in_list(M, na, elems)
            return (valid=false, submodule_obj=nothing,
                    reason="Subset not closed under negation on $(repr(a)).", counterexample=a)
        end
        for b in elems
            ab = M.add(a, b)
            if !_elem_in_list(M, ab, elems)
                return (valid=false, submodule_obj=nothing,
                        reason="Subset not closed under addition on ($(repr(a)), $(repr(b))).", counterexample=(a, b))
            end
        end
    end

    # Left scalar closure over FULL left_ring
    if M.side == :left || M.side == :bimodule
        R = M.left_ring
        (R.is_complete_finite && R.elements !== nothing) ||
            return (valid=false, submodule_obj=nothing,
                    reason="Left scalar ring $(R.name) is not complete finite.", counterexample=nothing)
        for r in R.elements, a in elems
            ra = M.left_action(r, a)
            if !_elem_in_list(M, ra, elems)
                return (valid=false, submodule_obj=nothing,
                        reason="Subset not closed under left scalar action $(repr(r)) · $(repr(a)) = $(repr(ra)).",
                        counterexample=(r, a))
            end
        end
    end

    # Right scalar closure over FULL right_ring
    if M.side == :right || M.side == :bimodule
        S = M.right_ring
        (S.is_complete_finite && S.elements !== nothing) ||
            return (valid=false, submodule_obj=nothing,
                    reason="Right scalar ring $(S.name) is not complete finite.", counterexample=nothing)
        for a in elems, s in S.elements
            as = M.right_action(a, s)
            if !_elem_in_list(M, as, elems)
                return (valid=false, submodule_obj=nothing,
                        reason="Subset not closed under right scalar action $(repr(a)) · $(repr(s)) = $(repr(as)).",
                        counterexample=(a, s))
            end
        end
    end

    sub_mod = _make_effective_module(
        name, M.side, M.left_ring, M.right_ring;
        elements=elems, is_complete_finite=true,
        is_valid=x -> M.is_valid(x) && _elem_in_list(M, x, elems),
        eq_decider=M.eq_decider,
        add=M.add, neg=M.neg, zero=M.zero,
        left_action=M.left_action, right_action=M.right_action,
        kind=:submodule,
        metadata=Dict{Symbol, Any}(:parent_module_id => M.module_id),
        verify=verify_module
    )
    incl = effective_module_hom(sub_mod, M, x -> x;
        name="ι_$(name)→$(M.name)", qualification=:canonical_inclusion, verify=false)
    sub_obj = EffectiveSubmodule(
        name, M, sub_mod, incl, elems, nothing, false,
        Dict{Symbol, Any}(:closure_verified => true, :element_count => length(elems))
    )
    return (valid=true, submodule_obj=sub_obj,
            reason="Verified submodule $(name) of $(M.name) with $(length(elems)) elements.", counterexample=nothing)
end

"""
    generate_effective_submodule(M::EffectiveModule, generators::AbstractVector;
        name="⟨S⟩", budget=100_000, independent_exhaustive=false) -> EffectiveSubmodule

Generate the submodule `⟨generators⟩_R ⊆ M` by REUSING Phase 2C `generate_submodule` /
`generate_subalgebra` with `fixed_sorts` holding the scalar ring(s) fixed, and
independently verifying the acyclic generation trace & minimality via Phase 2C
`verify_generated_subalgebra`.
"""
function generate_effective_submodule(
        M::EffectiveModule,
        generators::AbstractVector;
        name::String = "⟨S⟩_$(M.name)",
        budget::Int = 100_000,
        independent_exhaustive::Bool = false)::EffectiveSubmodule
    (M.is_complete_finite && M.elements !== nothing) ||
        throw(ArgumentError("generate_effective_submodule requires a complete finite module $(M.name)."))
    for g in generators
        M.is_valid(g) || throw(ArgumentError("Generator $(repr(g)) is not valid in $(M.name)"))
    end

    gdata = to_generative_module_spec(M)
    M_car = gdata.info.M_car

    gen = if M.side == :left
        generate_submodule(gdata.spec, gdata.rep, gdata.info.R_car, M_car, collect(Any, generators); budget=budget)
    elseif M.side == :right
        generate_submodule(gdata.spec, gdata.rep, gdata.info.S_car, M_car, collect(Any, generators); budget=budget)
    else
        # Bimodule: fix both left and right scalar sorts
        generate_subalgebra(gdata.spec, gdata.rep;
            generators=Dict(M_car => collect(Any, generators)),
            fixed_sorts=Set([gdata.info.R_car.decl.semantic_key, gdata.info.S_car.decl.semantic_key]),
            include_nullary=true, allow_empty=false, budget=budget)
    end
    gen.status == :SUCCESS ||
        throw(ArgumentError("Submodule generation did not succeed (status=$(gen.status)): $(gen.explanation)"))

    vgen = verify_generated_subalgebra(gen; independent_exhaustive=false)
    vgen.valid || throw(ErrorException("Generated submodule failed Phase 2C minimality verification: $(vgen.reason)"))

    sub_elems = gen.elements[M_car.decl.semantic_key]
    vsub = verify_submodule(M, sub_elems; name=name, verify_module=false)
    vsub.valid || throw(ErrorException("Generated submodule failed direct closure verification: $(vsub.reason)"))

    # Optional independent exhaustive minimality check over all subsets of small finite M
    exh_min = true
    if independent_exhaustive && length(M.elements) <= 10
        all_e = _dedup_module_elements(M, M.elements)
        n = length(all_e)
        for mask in 0:((1 << n) - 1)
            cand = Any[all_e[i] for i in 1:n if ((mask >> (i - 1)) & 1) == 1]
            all(g -> _elem_in_list(M, g, cand), generators) || continue
            vc = verify_submodule(M, cand; name="cand", verify_module=false)
            if vc.valid
                for ge in sub_elems
                    if !_elem_in_list(M, ge, cand)
                        exh_min = false; break
                    end
                end
            end
            exh_min || break
        end
        exh_min || throw(ErrorException("Independent exhaustive check found a smaller submodule!"))
    end

    base = vsub.submodule_obj
    return EffectiveSubmodule(
        name, M, base.submodule, base.inclusion, base.elements,
        gen, vgen.minimality_verified && exh_min,
        Dict{Symbol, Any}(
            :phase2c_trace_steps => length(gen.steps),
            :phase2c_checks => vgen.checks,
            :phase2c_minimality => vgen.minimality_verified,
            :independent_exhaustive_minimality => independent_exhaustive ? exh_min : :not_run,
            :fixed_sorts => collect(gen.fixed_sorts),
        )
    )
end

# ---------------------------------------------------------------------------
# 2. Kernels, Images & Homomorphism Factorization
# ---------------------------------------------------------------------------

"""
    module_kernel(f::EffectiveModuleHom; name="ker(f)", budget=200_000) -> NamedTuple

Compute `ker(f) = {m ∈ M : f(m) = 0_N}` as a verified `EffectiveSubmodule` of `domain(f)`,
together with its canonical inclusion homomorphism `ι : ker(f) → M`.
"""
function module_kernel(f::EffectiveModuleHom; name::String = "ker($(f.name))", budget::Int = 200_000)
    M = f.domain; N = f.codomain
    (M.is_complete_finite && M.elements !== nothing) ||
        throw(ArgumentError("module_kernel requires complete finite domain $(M.name)."))
    ker_elems = Any[]
    for m in M.elements
        y = evaluate_hom(f, m)
        d = mod_eq(N, y, N.zero)
        d == :UNKNOWN && throw(ArgumentError("Undecided equality in codomain $(N.name) while computing kernel."))
        if d == :EQUAL
            _elem_in_list(M, m, ker_elems) || push!(ker_elems, m)
        end
    end
    vsub = verify_submodule(M, ker_elems; name=name, verify_module=false)
    vsub.valid || throw(ErrorException("Computed kernel failed submodule verification: $(vsub.reason) (is $(f.name) a valid module homomorphism?)"))
    return (
        submodule = vsub.submodule_obj,
        inclusion = vsub.submodule_obj.inclusion,
        elements = vsub.submodule_obj.elements,
        verified = true,
    )
end

"""
    module_image(f::EffectiveModuleHom; name="im(f)", budget=200_000) -> NamedTuple

Compute `im(f) = {n ∈ N : ∃m ∈ M, f(m) = n}` as a verified `EffectiveSubmodule` of `codomain(f)`,
preserving preimage witnesses, inclusion `ι : im(f) → N`, and surjective corestriction
`f_surj : M → im(f)`.
"""
function module_image(f::EffectiveModuleHom; name::String = "im($(f.name))", budget::Int = 200_000)
    M = f.domain; N = f.codomain
    (M.is_complete_finite && M.elements !== nothing) ||
        throw(ArgumentError("module_image requires complete finite domain $(M.name)."))
    im_elems = Any[]
    witnesses = Tuple{Any, Any}[]   # (image_elem, preimage_elem)
    for m in M.elements
        y = evaluate_hom(f, m)
        if !_elem_in_list(N, y, im_elems)
            push!(im_elems, y)
            push!(witnesses, (y, m))
        end
    end
    vsub = verify_submodule(N, im_elems; name=name, verify_module=false)
    vsub.valid || throw(ErrorException("Computed image failed submodule verification: $(vsub.reason)"))
    im_sub = vsub.submodule_obj
    f_surj = effective_module_hom(M, im_sub.submodule, m -> evaluate_hom(f, m);
        name="$(f.name)_surj", qualification=:verified_finite, verify=true, budget=budget)
    return (
        submodule = im_sub,
        inclusion = im_sub.inclusion,
        surjection = f_surj,
        elements = im_sub.elements,
        preimage_witnesses = witnesses,
        verified = true,
    )
end

"""
    factorize_module_hom(f::EffectiveModuleHom; budget=200_000) -> NamedTuple

Factor `f : M → N` as `M —(f_surj)→ im(f) —(ι)→ N`, verifying `ι ∘ f_surj = f`,
surjectivity of `f_surj`, and injectivity of `ι`.
"""
function factorize_module_hom(f::EffectiveModuleHom; budget::Int = 200_000)
    im_res = module_image(f; budget=budget)
    comp = compose_module_homs(im_res.inclusion, im_res.surjection)
    eq_ok = homs_equal_finite(comp, f) == :EQUAL
    surj_ok = check_surjective(im_res.surjection).is_surjective == true
    inj_ok = check_injective(im_res.inclusion).is_injective == true
    return (
        image = im_res.submodule,
        surjection = im_res.surjection,
        inclusion = im_res.inclusion,
        factorization_verified = (eq_ok && surj_ok && inj_ok),
    )
end

# ---------------------------------------------------------------------------
# 3. Quotient Modules M/N, Canonical Projection & Universal Property
# ---------------------------------------------------------------------------

"""
    EffectiveQuotientModule

Effective quotient module `M / N` over the EXACT same scalar ring(s) as `M`,
using GEN4A `EquivalenceClass`es for `m ~ m' ⇔ m - m' ∈ N`, with independently verified
representative independence for `+`, `-`, and scalar action(s).
"""
struct EffectiveQuotientModule
    name::String
    parent::EffectiveModule
    submodule::EffectiveSubmodule
    quotient::EffectiveModule
    projection::EffectiveModuleHom
    classes::Vector{EquivalenceClass}
    congruence_verified::Bool
    verification::Dict{Symbol, Any}
end

Base.show(io::IO, Q::EffectiveQuotientModule) =
    print(io, "EffectiveQuotientModule($(Q.name) = $(Q.parent.name)/$(Q.submodule.name), |Q|=$(length(Q.classes)))")

"""
    effective_quotient_module(M::EffectiveModule, N::EffectiveSubmodule;
        name=nothing, budget=200_000) -> EffectiveQuotientModule

Construct the quotient module `M / N`:
1. Verifies `N` is a submodule of `M` (`N.parent.module_id == M.module_id`).
2. Partitions `M` into equivalence classes `m ~ m' ⇔ m - m' ∈ N`.
3. Exhaustively checks representative independence of `+`, `-`, and all scalar actions
   across ALL members of every equivalence class (never blindly trusting a single representative!).
4. Preserves the EXACT original scalar ring `R` of `M`.
5. Verifies the canonical projection `q : M → M/N` is a surjective module homomorphism
   with `ker(q) = N`.
"""
function effective_quotient_module(
        M::EffectiveModule,
        N::EffectiveSubmodule;
        name::Union{Nothing, String} = nothing,
        budget::Int = 200_000)::EffectiveQuotientModule
    N.parent.module_id == M.module_id ||
        throw(ArgumentError("Submodule $(N.name) does not belong to parent module $(M.name)."))
    (M.is_complete_finite && M.elements !== nothing) ||
        throw(ArgumentError("effective_quotient_module requires a complete finite module $(M.name)."))

    qname = name === nothing ? "$(M.name)/$(N.name)" : name
    elems = _dedup_module_elements(M, M.elements)
    n_elems = length(elems)
    rel(a, b) = _elem_in_list(M, mod_sub(M, a, b), N.elements)

    # Partition into EquivalenceClasses
    classes = EquivalenceClass[]
    assigned = falses(n_elems)
    for i in 1:n_elems
        assigned[i] && continue
        members = Any[elems[i]]
        assigned[i] = true
        for j in (i + 1):n_elems
            if !assigned[j] && rel(elems[i], elems[j])
                push!(members, elems[j])
                assigned[j] = true
            end
        end
        push!(classes, EquivalenceClass(elems[i], members, length(classes) + 1))
    end

    function _find_class(m)::EquivalenceClass
        for cls in classes
            if rel(m, cls.representative)
                return cls
            end
        end
        throw(ArgumentError("Element $(repr(m)) does not belong to any coset of $(qname)"))
    end

    # Exhaustively verify representative independence across ALL class members!
    rep_indep_checks = 0
    for c1 in classes, c2 in classes
        ref_sum = _find_class(mod_add(M, c1.representative, c2.representative)).class_index
        for a in c1.members, b in c2.members
            rep_indep_checks += 1
            rep_indep_checks > budget && throw(ErrorException("Budget exceeded verifying quotient congruence"))
            _find_class(mod_add(M, a, b)).class_index == ref_sum ||
                throw(ErrorException("Quotient addition failed representative independence!"))
        end
    end
    for c in classes
        ref_neg = _find_class(mod_neg(M, c.representative)).class_index
        for a in c.members
            rep_indep_checks += 1
            _find_class(mod_neg(M, a)).class_index == ref_neg ||
                throw(ErrorException("Quotient negation failed representative independence!"))
        end
    end
    if M.side == :left || M.side == :bimodule
        for r in M.left_ring.elements, c in classes
            ref_s = _find_class(mod_smul_left(M, r, c.representative)).class_index
            for a in c.members
                rep_indep_checks += 1
                _find_class(mod_smul_left(M, r, a)).class_index == ref_s ||
                    throw(ErrorException("Quotient left scalar action failed representative independence!"))
            end
        end
    end
    if M.side == :right || M.side == :bimodule
        for c in classes, s in M.right_ring.elements
            ref_s = _find_class(mod_smul_right(M, c.representative, s)).class_index
            for a in c.members
                rep_indep_checks += 1
                _find_class(mod_smul_right(M, a, s)).class_index == ref_s ||
                    throw(ErrorException("Quotient right scalar action failed representative independence!"))
            end
        end
    end

    zero_cls = _find_class(M.zero)
    _q_valid(c) = (c isa EquivalenceClass && 1 <= c.class_index <= length(classes) && classes[c.class_index] === c)
    _q_eq(c1, c2) = (c1.class_index == c2.class_index ? :EQUAL : :NOT_EQUAL)
    _q_add(c1, c2) = _find_class(mod_add(M, c1.representative, c2.representative))
    _q_neg(c) = _find_class(mod_neg(M, c.representative))
    _q_lsmul = (M.side == :left || M.side == :bimodule) ?
        ((r, c) -> _find_class(mod_smul_left(M, r, c.representative))) : nothing
    _q_rsmul = (M.side == :right || M.side == :bimodule) ?
        ((c, s) -> _find_class(mod_smul_right(M, c.representative, s))) : nothing

    q_mod = _make_effective_module(
        qname, M.side, M.left_ring, M.right_ring;
        elements=Any[c for c in classes], is_complete_finite=true,
        is_valid=_q_valid, eq_decider=_q_eq,
        add=_q_add, neg=_q_neg, zero=zero_cls,
        left_action=_q_lsmul, right_action=_q_rsmul,
        kind=:quotient,
        metadata=Dict{Symbol, Any}(:parent_module_id => M.module_id, :submodule_name => N.name),
        verify=true, budget=budget
    )
    q_proj = effective_module_hom(M, q_mod, m -> _find_class(m);
        name="q_$(M.name)→$(qname)", qualification=:canonical_projection, verify=true, budget=budget)

    return EffectiveQuotientModule(
        qname, M, N, q_mod, q_proj, classes, true,
        Dict{Symbol, Any}(
            :rep_indep_checks => rep_indep_checks,
            :num_classes => length(classes),
            :projection_verified => (q_proj.evidence !== nothing && q_proj.evidence.status == :VERIFIED),
        )
    )
end

"""
    induce_quotient_homomorphism(Q::EffectiveQuotientModule, f::EffectiveModuleHom;
        name=nothing, budget=200_000) -> NamedTuple

Universal property of quotient modules:
Given `f : M → P` with `N ⊆ ker(f)`, constructs the unique module homomorphism
`f̄ : M/N → P` such that `f̄ ∘ q = f`, verifying representative independence across all
coset members, homomorphism laws, factoring, and uniqueness.
Throws `ArgumentError` if `N ⊈ ker(f)`!
"""
function induce_quotient_homomorphism(
        Q::EffectiveQuotientModule,
        f::EffectiveModuleHom;
        name::Union{Nothing, String} = nothing,
        budget::Int = 200_000)
    f.domain.module_id == Q.parent.module_id ||
        throw(ArgumentError("Domain of $(f.name) ($(f.domain.name)) does not match quotient parent $(Q.parent.name)."))
    P = f.codomain

    # Check N ⊆ ker(f)
    for n in Q.submodule.elements
        fn = evaluate_hom(f, n)
        if mod_eq(P, fn, P.zero) != :EQUAL
            throw(ArgumentError("Cannot induce quotient homomorphism: submodule element $(repr(n)) ∈ $(Q.submodule.name) maps to nonzero $(repr(fn)) != 0_$(P.name) (N ⊈ ker(f))."))
        end
    end

    # Independently check representative independence of f on every coset
    for cls in Q.classes
        ref_val = evaluate_hom(f, cls.representative)
        for m in cls.members
            if mod_eq(P, evaluate_hom(f, m), ref_val) != :EQUAL
                throw(ArgumentError("Map $(f.name) is not constant on coset $(cls): representative independence failed."))
            end
        end
    end

    iname = name === nothing ? "$(f.name)̄" : name
    f_bar = effective_module_hom(Q.quotient, P, cls -> evaluate_hom(f, cls.representative);
        name=iname, qualification=:canonical_quotient_descent, verify=true, budget=budget)
    comp_ok = homs_equal_finite(compose_module_homs(f_bar, Q.projection), f) == :EQUAL
    return (
        induced_hom = f_bar,
        factoring_verified = comp_ok,
        hom_verified = (f_bar.evidence !== nothing && f_bar.evidence.status == :VERIFIED),
        uniqueness_basis = "q : M → M/N is surjective, so f̄ ∘ q = f uniquely determines f̄([m]) = f(m).",
    )
end

# ---------------------------------------------------------------------------
# 4. Effective First Isomorphism Theorem for Modules: M / ker(f) ≅ im(f)
# ---------------------------------------------------------------------------

"""
    effective_first_isomorphism_theorem(f::EffectiveModuleHom; budget=200_000) -> NamedTuple

Construct and independently verify the First Isomorphism Theorem `M / ker(f) ≅ im(f)`:
1. Computes `K = ker(f)` and `I = im(f)` (with surjective corestriction `f_surj : M → im(f)`).
2. Constructs the quotient module `Q = M / K` preserving the exact scalar ring `R`.
3. Induces `f̄ : M/K → im(f)` via the universal property of `Q`.
4. Constructs the explicit inverse `f̄⁻¹ : im(f) → M/K` and verifies that `f̄` is a
   genuine module isomorphism (preserving BOTH addition AND scalar action, plus both
   roundtrip identities).
"""
function effective_first_isomorphism_theorem(f::EffectiveModuleHom; budget::Int = 200_000)
    ev = verify_module_homomorphism(f; budget=budget)
    ev.status == :VERIFIED ||
        throw(ArgumentError("First Isomorphism Theorem requires a verified module homomorphism; $(f.name) has status=$(ev.status): $(ev.explanation)"))

    ker_res = module_kernel(f; budget=budget)
    im_res = module_image(f; budget=budget)
    Q = effective_quotient_module(f.domain, ker_res.submodule; budget=budget)
    ind = induce_quotient_homomorphism(Q, im_res.surjection; name="iso_$(f.name)", budget=budget)
    iso = check_module_isomorphism(ind.induced_hom; budget=budget)

    return (
        kernel = ker_res.submodule,
        image = im_res.submodule,
        quotient = Q,
        induced_iso = ind.induced_hom,
        inverse_iso = iso.inverse,
        is_isomorphism = (iso.status == :VERIFIED && iso.is_isomorphism == true),
        factoring_verified = ind.factoring_verified,
        reason = iso.reason,
    )
end

# ---------------------------------------------------------------------------
# 5. Free Generating Map π : R^n → M & Finite Module Presentations R^n / ⟨rels⟩
# ---------------------------------------------------------------------------

"""
    free_generating_map(M::EffectiveModule, generators::AbstractVector; budget=200_000) -> NamedTuple

Construct the canonical `R`-module homomorphism `π : R^n → M` sending `e_i ↦ generators[i]`.
Checks whether `π` is surjective (i.e. `generators` generate `M`) and computes its relation
kernel `K = ker(π)` when `R^n` is finite.
"""
function free_generating_map(M::EffectiveModule, generators::AbstractVector; budget::Int = 200_000)
    M.side in (:left, :right) || throw(ArgumentError("free_generating_map requires :left or :right module"))
    R = module_scalar_ring(M)
    n = length(generators)
    F = free_module(R, n; side=M.side)
    ext = extend_generator_map(F, M, generators; name="π_gen_$(M.name)", verify_finite=true, budget=budget)
    surj = check_surjective(ext.hom)
    ker_res = (F.is_complete_finite && F.elements !== nothing) ? module_kernel(ext.hom; budget=budget) : nothing
    return (
        free_module = F,
        generating_map = ext.hom,
        is_surjective = surj.is_surjective,
        surjective_status = surj.status,
        relation_kernel = ker_res === nothing ? nothing : ker_res.submodule,
    )
end

"""
    module_presentation(R::EffectiveScalarRing, n::Int, relations::AbstractVector;
        side=:left, name=nothing, budget=200_000) -> NamedTuple

Construct a finitely presented `R`-module `M = R^n / ⟨relations⟩_R` over a finite ring `R`:
- `relations` is a vector of coordinate vectors in `R^n`.
- Generates the relation submodule `K = ⟨relations⟩_R ⊆ R^n` via Phase 2C `generate_submodule`.
- Constructs the quotient module `Q = R^n / K`.
"""
function module_presentation(
        R::EffectiveScalarRing,
        n::Int,
        relations::AbstractVector;
        side::Symbol = :left,
        name::Union{Nothing, String} = nothing,
        budget::Int = 200_000)
    F = free_module(R, n; side=side)
    (F.is_complete_finite && F.elements !== nothing) ||
        throw(ArgumentError("Effective finite module_presentation requires finite R^$(n)."))
    rel_elems = Any[module_element(F, r) for r in relations]
    K = generate_effective_submodule(F, rel_elems; name="Rel($(R.name)^$(n))", budget=budget)
    pname = name === nothing ? "$(R.name)^$(n)/⟨rels⟩" : name
    Q = effective_quotient_module(F, K; name=pname, budget=budget)
    return (
        free_module = F,
        relation_submodule = K,
        quotient = Q,
        presented_module = Q.quotient,
        projection = Q.projection,
    )
end
