# JMC-GEN4C: Unified Equation Solving Pipeline, Ansatz Solution Reconstruction,
# General Coordinate Solving, Basis Extraction & Linear Operator Representations.
#
# Mathematical boundaries:
# - Strategy selection is driven strictly by mathematical properties and contracts
#   (linearity, field invertibility, certified normal forms, central unknowns) —
#   NEVER by algebra or structure names.
# - Reconstructed algebra solutions are genuine `GeneralNCPoly` objects that can
#   immediately re-enter computation (`X^2`, `[X, H]`, etc.).
# - `linear_operator_representation(L, basis, system; cert)` checks closure of
#   `span(basis)` under `L` via exact coordinate solving. If `L(b_i) ∉ span(basis)`,
#   it reports `:NOT_CLOSED` and preserves all exact outside-span higher-order terms.

# ---------------------------------------------------------------------------
# 1. Reconstructing Algebra Elements from LinearSolutionSpace
# ---------------------------------------------------------------------------

struct AnsatzSolutionSpace{D<:CoefficientDomain, C}
    ansatz::LinearAnsatz{D, C}
    linear_solution::LinearSolutionSpace{D, C}
    particular_poly::GeneralNCPoly{D, C}
    basis_polys::Vector{GeneralNCPoly{D, C}}
    free_parameters::Vector{ScalarParameter}
    parametric_poly::Union{Nothing, GeneralNCPoly{ScalarPolyDomain, ScalarPoly}}
    completeness_scope::String
end

"""
    reconstruct_ansatz_solutions(ansatz::LinearAnsatz{D, C}, sol::LinearSolutionSpace{D, C}; param_prefix="t") -> AnsatzSolutionSpace{D, C}

Maps a `LinearSolutionSpace` back into the presented algebra as exact
`GeneralNCPoly{D, C}` elements (`particular_poly` and `basis_polys`), plus a
parametric `GeneralNCPoly{ScalarPolyDomain, ScalarPoly}` expression
`X(t_1, ..., t_k) = x0 + Σ t_i v_i` that can immediately re-enter computation.
"""
function reconstruct_ansatz_solutions(
        ansatz::LinearAnsatz{D, C},
        sol::LinearSolutionSpace{D, C};
        param_prefix::String = "t")::AnsatzSolutionSpace{D, C} where {D, C}
    d = ansatz.domain
    n = length(ansatz.basis_elements)
    length(sol.particular) == n || throw(DimensionMismatch("Solution vector length != ansatz basis length"))

    part_poly = gnc_zero(d)
    for j in 1:n
        c = sol.particular[j]
        if !coeff_iszero(d, c)
            part_poly = part_poly + gnc_smul(c, ansatz.basis_elements[j])
        end
    end

    bpolys = GeneralNCPoly{D, C}[]
    for v in sol.nullspace_basis
        vp = gnc_zero(d)
        for j in 1:n
            c = v[j]
            if !coeff_iszero(d, c)
                vp = vp + gnc_smul(c, ansatz.basis_elements[j])
            end
        end
        push!(bpolys, vp)
    end

    free_params = ScalarParameter[
        ScalarParameter("$(param_prefix)_$(k)", ScalarPolyDomain();
            display_name="$(param_prefix)$(k)", scope_id="solution_$(ansatz.name)")
        for k in 1:length(bpolys)
    ]

    param_poly = if d isa RationalDomain || d isa ScalarPolyDomain
        acc = lift_nc_poly_to_scalar_poly(part_poly)
        for (tp, bp) in zip(free_params, bpolys)
            acc = acc + gnc_smul(param_scalar_poly(tp), lift_nc_poly_to_scalar_poly(bp))
        end
        acc
    else
        nothing
    end

    scope = if ansatz.basis_status == :certified_algebra_basis
        "Complete solution space in the entire presented algebra ($(ansatz.scope_description))."
    elseif ansatz.basis_status == :certified_subspace_basis
        "Complete solution space within the specified ansatz subspace ($(ansatz.scope_description))."
    else
        "Parametrized coefficient solutions over $(ansatz.scope_description) (basis linear independence not certified; coefficient dimension may exceed object dimension)."
    end

    return AnsatzSolutionSpace{D, C}(ansatz, sol, part_poly, bpolys, free_params, param_poly, scope)
end

"""
    substitute_scalar_solution(poly::GeneralNCPoly{ScalarPolyDomain, ScalarPoly}, unknowns::Vector{ScalarUnknown}, vals::Vector{Rational{BigInt}}) -> GeneralNCPoly{RationalDomain, Rational{BigInt}}

Substitutes concrete rational values for `unknowns` in `poly` (assuming no remaining
symbolic parameters) and returns an exact `GeneralNCPoly{RationalDomain, Rational{BigInt}}`.
"""
function substitute_scalar_solution(
        poly::GeneralNCPoly{ScalarPolyDomain, ScalarPoly},
        unknowns::Vector{ScalarUnknown},
        vals::Vector{Rational{BigInt}})::GeneralNCPoly{RationalDomain, Rational{BigInt}}
    rdom = RationalDomain()
    sub_map = Dict{String, Rational{BigInt}}(
        unknown_poly_key(u) => v for (u, v) in zip(unknowns, vals)
    )
    out = Dict{NCGenWord, Rational{BigInt}}()
    for (w, sp) in poly.terms
        acc = Rational{BigInt}(0)
        for (mon, c) in sp.terms
            prod_val = c
            for (vname, exp) in mon
                haskey(sub_map, vname) || throw(ArgumentError("Unbound variable '$(vname)' during substitution"))
                prod_val *= sub_map[vname]^exp
            end
            acc += prod_val
        end
        if !iszero(acc)
            out[w] = acc
        end
    end
    return _clean_general_nc_poly(rdom, out)
end

# ---------------------------------------------------------------------------
# 2. Unified Solve Result & Strategy-Composed Solving Pipeline
# ---------------------------------------------------------------------------

struct SolveResult
    status::Symbol
    task::SolveTask
    strategy_name::String
    extraction_evidence::Union{Nothing, ConstraintExtractionEvidence}
    linear_system::Union{Nothing, ExactLinearSystem}
    solution_space::Union{Nothing, LinearSolutionSpace}
    ansatz_solution::Union{Nothing, AnsatzSolutionSpace}
    inconsistency_cert::Union{Nothing, InconsistencyCertificate}
    conditional_result::Union{Nothing, ConditionalLinearResult}
    verified::Bool
    verification_details::Dict{Symbol, Any}
    completeness_scope::String
    explanation::String
    evidence::ComputationalEvidence
    metrics::Dict{Symbol, Any}
end

"""
    solve_equation_task(task::SolveTask) -> SolveResult

Executes the full definition-driven GEN4C equation solving pipeline:
1. Validate budgets & unknown centrality.
2. Extract scalar constraints with `ConstraintExtractionEvidence` (including
   independent `ConfluenceCertificate` re-verification and rewrite trace checks).
3. Classify linearity and extract `ExactLinearSystem`.
4. Dispatch strictly on mathematical properties (field invertibility, linearity,
   parametric structure) — NEVER on algebra names.
5. Solve exactly, independently verify solution space or inconsistency certificate,
   reconstruct ansatz algebra elements, and independently verify original equations.
"""
function solve_equation_task(task::SolveTask)::SolveResult
    t0 = time_ns()
    eqsys = task.system
    max_unks = get(task.budget, :max_unknowns, 256)
    max_eqs = get(task.budget, :max_equations, 2048)
    max_entries = get(task.budget, :max_matrix_entries, 250_000)
    max_elim = get(task.budget, :max_elimination_steps, 200_000)
    max_red = get(task.budget, :max_reduction_steps, 20_000)
    max_terms = get(task.budget, :max_terms, 10_000)

    if length(eqsys.unknowns) > max_unks || length(eqsys.equations) > max_eqs
        ev = ComputationalEvidence(:executed; limitations=["Resource budget exceeded before extraction."])
        return SolveResult(:RESOURCE_LIMIT, task, "BudgetGuard", nothing, nothing, nothing, nothing,
            nothing, nothing, false, Dict{Symbol, Any}(), "Incomplete (resource limit)",
            "Problem size exceeds budget (unknowns=$(length(eqsys.unknowns))/$(max_unks), equations=$(length(eqsys.equations))/$(max_eqs)).",
            ev, Dict{Symbol, Any}())
    end

    # Stage 1-2: Constraint Extraction
    ext = extract_constraints(eqsys; ansatz=task.ansatz,
        max_reduction_steps=max_red, max_terms=max_terms)
    if ext.status != :SUCCESS
        st = ext.status == :RESOURCE_LIMIT ? :RESOURCE_LIMIT : :INVALID_INPUT
        ev = ComputationalEvidence(:executed; dependencies=ext.dependencies, limitations=[ext.reason])
        return SolveResult(st, task, "NCConstraintExtraction", ext, nothing, nothing, nothing,
            nothing, nothing, false, Dict{Symbol, Any}(), "Incomplete", ext.reason, ev, ext.metrics)
    end

    # Stage 3: Linear Classification
    cls = classify_and_extract_linear_system(ext.constraints, eqsys.unknowns, eqsys.domain;
        parameters=eqsys.parameters, max_matrix_entries=max_entries)
    if cls.status == :NONLINEAR_UNSUPPORTED
        ev = ComputationalEvidence(:exact_computational; dependencies=ext.dependencies,
            limitations=["Nonlinear equations are outside the GEN4C exact linear fragment."])
        return SolveResult(:NONLINEAR_UNSUPPORTED, task, "LinearClassificationGuard", ext, nothing,
            nothing, nothing, nothing, nothing, false, Dict{Symbol, Any}(), "Not solved (nonlinear)",
            cls.reason, ev, merge(ext.metrics, cls.metrics))
    elseif cls.status == :RESOURCE_LIMIT || cls.status == :INVALID_INPUT
        ev = ComputationalEvidence(:executed; dependencies=ext.dependencies, limitations=[cls.reason])
        return SolveResult(cls.status, task, "LinearClassificationGuard", ext, nothing,
            nothing, nothing, nothing, nothing, false, Dict{Symbol, Any}(), "Not solved",
            cls.reason, ev, merge(ext.metrics, cls.metrics))
    elseif cls.status == :PARAMETRIC_LINEAR
        # Minimal conditional scalar linear solver for 1x1 parametric systems
        if size(cls.parametric_A) == (1, 1) && length(eqsys.unknowns) == 1
            a = cls.parametric_A[1, 1]
            b = cls.parametric_b[1]
            assump = :none
            for (p, sym) in task.parameter_assumptions
                if a == param_scalar_poly(p) && sym == :nonzero
                    assump = :nonzero
                end
            end
            cres = solve_conditional_scalar_linear(a, b, eqsys.unknowns[1]; assumption=assump)
            ev = ComputationalEvidence(:conditional_mathematical; dependencies=ext.dependencies,
                limitations=["Conditional symbolic branch analysis; division valid only where stated denominator != 0."])
            return SolveResult(cres.status, task, "ConditionalScalarLinearSolver", ext, nothing,
                nothing, nothing, nothing, cres, true, Dict{Symbol, Any}(:exhaustive => cres.is_exhaustive),
                cres.is_exhaustive ? "Exhaustive conditional parameter classification" : "Partial conditional branch",
                cres.reason, ev, merge(ext.metrics, cls.metrics))
        else
            ev = ComputationalEvidence(:executed; dependencies=ext.dependencies,
                limitations=["General multi-variable symbolic-parameter linear elimination requires explicit parameter branching (not silently dividing by symbolic parameters)."])
            return SolveResult(:UNSUPPORTED, task, "ParametricLinearGuard", ext, nothing,
                nothing, nothing, nothing, nothing, false, Dict{Symbol, Any}(), "Not solved (symbolic parameters)",
                "Multi-variable parametric linear system over Q[params] requires explicit parameter specialization or branching; silent division by symbolic parameters is prohibited.",
                ev, merge(ext.metrics, cls.metrics))
        end
    end

    # Stage 4: Exact Linear Solving over Field
    linsys = cls.linear_system
    lres = solve_exact_linear_system(linsys; max_steps=max_elim, completeness_scope=ext.ansatz_scope)
    elapsed_ms = (time_ns() - t0) / 1e6
    metrics = merge(ext.metrics, cls.metrics, lres.metrics, Dict{Symbol, Any}(:elapsed_ms => elapsed_ms))

    if lres.status == :UNSUPPORTED || lres.status == :RESOURCE_LIMIT
        ev = ComputationalEvidence(:executed; dependencies=ext.dependencies, limitations=[lres.reason])
        return SolveResult(lres.status, task, "ExactGaussJordanSolver", ext, linsys, nothing, nothing,
            nothing, nothing, false, Dict{Symbol, Any}(), "Not solved", lres.reason, ev, metrics)
    end

    # Stage 5: Independent Verification & Ansatz Reconstruction
    ver_details = Dict{Symbol, Any}()
    if lres.status == :NO_SOLUTION
        iv = verify_inconsistency_certificate(linsys, lres.inconsistency_cert)
        ver_details[:inconsistency_verified] = iv.valid
        ver_details[:inconsistency_reason] = iv.reason
        final_status = (ext.equivalence_kind == :equivalent_in_presentation) ? :NO_SOLUTION : :SUFFICIENT_CONDITION_ONLY
        scope = (ext.equivalence_kind == :equivalent_in_presentation) ?
            "Certified no solution in $(ext.ansatz_scope) (via verified normal-form basis + Farkas witness)." :
            "Inconsistent sufficient coefficient system only (no verified ConfluenceCertificate; cannot prove no solution in presentation)."
        ev = ComputationalEvidence(iv.valid ? :independently_checked : :exact_computational;
            dependencies=ext.dependencies,
            limitations=["Layer 4 computational certificate; NOT a SetSemantics KernelChecked theorem."])
        return SolveResult(final_status, task, "ExactGaussJordanSolver", ext, linsys, nothing, nothing,
            lres.inconsistency_cert, nothing, iv.valid, ver_details, scope,
            lres.reason, ev, metrics)
    end

    sol = lres.solution_space
    sv = verify_linear_solution_space(linsys, sol)
    ver_details[:linear_space_verified] = sv.valid
    ver_details[:linear_space_checks] = sv.checks

    ans_sol = task.ansatz === nothing ? nothing : reconstruct_ansatz_solutions(task.ansatz, sol)

    # Independently verify original NC equations on particular + basis solutions (for RationalDomain)
    orig_eq_ok = true
    if ans_sol !== nothing && eqsys.domain isa RationalDomain
        # Test particular solution and particular + each basis vector
        test_vecs = Vector{Rational{BigInt}}[sol.particular]
        for v in sol.nullspace_basis
            push!(test_vecs, [sol.particular[j] + v[j] for j in eachindex(sol.particular)])
        end
        for tv_vec in test_vecs
            for eq in eqsys.equations
                eq.equation_kind == :nc_algebra_equation || continue
                diff_sub = substitute_scalar_solution(eq.lhs - eq.rhs, eqsys.unknowns, tv_vec)
                nf = normal_form(eq.system, diff_sub; cert=eq.cert)
                tr_ok = verify_rewrite_trace(eq.system, nf.trace).valid
                if !(nf.status == :SUCCESS && iszero(nf.polynomial) && tr_ok)
                    orig_eq_ok = false
                end
            end
        end
    end
    ver_details[:original_equations_verified] = orig_eq_ok

    all_ok = sv.valid && orig_eq_ok
    final_status = if ext.equivalence_kind == :sufficient_condition_only
        :SUFFICIENT_CONDITION_ONLY
    else
        lres.status
    end
    scope = if ext.equivalence_kind == :sufficient_condition_only
        "Sufficient condition solutions only (no verified ConfluenceCertificate; completeness in presentation NOT certified)."
    elseif ans_sol !== nothing
        ans_sol.completeness_scope
    else
        sol.completeness_scope
    end

    ev = ComputationalEvidence(all_ok ? :independently_checked : :exact_computational;
        dependencies=ext.dependencies,
        limitations=[
            "Layer 4 computational certificate; NOT a SetSemantics KernelChecked theorem.",
            "Scope: $(scope)"
        ])
    return SolveResult(final_status, task, "ExactGaussJordanSolver", ext, linsys, sol, ans_sol,
        nothing, nothing, all_ok, ver_details, scope, lres.reason, ev, metrics)
end

# ---------------------------------------------------------------------------
# 3. General Coordinate Solving, Linear Independence & Basis Extraction
# ---------------------------------------------------------------------------

struct CoordinateSolveResult{D<:CoefficientDomain, C}
    status::Symbol                  # :UNIQUE_COORDINATES, :NON_UNIQUE_COORDINATES, :NOT_IN_SPAN, :UNSUPPORTED
    coordinates::Union{Nothing, Vector{C}}
    solution_space::Union{Nothing, LinearSolutionSpace{D, C}}
    inconsistency_cert::Union{Nothing, InconsistencyCertificate{D, C}}
    residual_normal_form::GeneralNCPoly{D, C}
    confluence_verified::Bool
    verified::Bool
    reason::String
end

"""
    solve_coordinates(target, basis, system; cert=nothing) -> CoordinateSolveResult

Expresses `target` as a linear combination `target = Σ x_i basis[i]` in `system`
by reducing `target` and all `basis[i]` to normal form, building the exact
coordinate linear system over irreducible words, solving via `solve_exact_linear_system`,
and independently verifying the result. Works for ANY basis (not just single generators).
"""
function solve_coordinates(
        target::GeneralNCPoly{D, C},
        basis::Vector{GeneralNCPoly{D, C}},
        system::NCRewriteSystem{D, C};
        cert::Union{Nothing, ConfluenceCertificate} = nothing)::CoordinateSolveResult{D, C} where {D, C}
    d = system.presentation.domain
    cv = verify_confluence_certificate(system, cert)

    t_nf = normal_form(system, target; cert=cert).polynomial
    b_nfs = [normal_form(system, b; cert=cert).polynomial for b in basis]

    # Collect all irreducible words appearing in target or any basis element
    word_set = Set{NCGenWord}(keys(t_nf.terms))
    for bp in b_nfs
        union!(word_set, keys(bp.terms))
    end
    words = sort_words_desc(system.order, collect(word_set))

    m = length(words)
    n = length(basis)
    A = Matrix{C}(undef, m, n)
    bvec = Vector{C}(undef, m)
    for (i, w) in enumerate(words)
        bvec[i] = get(t_nf.terms, w, coeff_zero(d))
        for j in 1:n
            A[i, j] = get(b_nfs[j].terms, w, coeff_zero(d))
        end
    end

    unks = [ScalarUnknown("coord_$(j)", d; scope_id="coords") for j in 1:n]
    linsys = ExactLinearSystem{D, C}(d, A, bvec, unks, ScalarConstraint[], Dict{Symbol, Any}(:m => m, :n => n))
    lres = solve_exact_linear_system(linsys)

    if lres.status == :UNSUPPORTED || lres.status == :RESOURCE_LIMIT
        return CoordinateSolveResult{D, C}(:UNSUPPORTED, nothing, nothing, nothing,
            t_nf, cv.valid, false, lres.reason)
    elseif lres.status == :NO_SOLUTION
        iv = verify_inconsistency_certificate(linsys, lres.inconsistency_cert)
        return CoordinateSolveResult{D, C}(:NOT_IN_SPAN, nothing, nothing, lres.inconsistency_cert,
            t_nf, cv.valid, iv.valid,
            "Target element is not in span(basis) (verified via inconsistency witness).")
    else
        sol = lres.solution_space
        sv = verify_linear_solution_space(linsys, sol)
        st = sol.is_unique ? :UNIQUE_COORDINATES : :NON_UNIQUE_COORDINATES
        return CoordinateSolveResult{D, C}(st, sol.particular, sol, nothing,
            gnc_zero(d), cv.valid, sv.valid,
            sol.is_unique ? "Unique coordinates found and verified." : "Coordinates found (basis is linearly dependent; non-unique).")
    end
end

struct LinearIndependenceResult{D<:CoefficientDomain, C}
    is_independent::Bool
    rank::Int
    dependence_witness::Union{Nothing, Vector{C}}
    pivot_indices::Vector{Int}
    scope::String
    verified::Bool
end

"""
    check_linear_independence(elements, system; cert=nothing) -> LinearIndependenceResult

Checks whether `elements` are linearly independent in `system` via exact
coordinate matrix elimination. Returns a nontrivial kernel witness if dependent.
"""
function check_linear_independence(
        elements::Vector{GeneralNCPoly{D, C}},
        system::NCRewriteSystem{D, C};
        cert::Union{Nothing, ConfluenceCertificate} = nothing)::LinearIndependenceResult{D, C} where {D, C}
    d = system.presentation.domain
    cv = verify_confluence_certificate(system, cert)
    nfs = [normal_form(system, e; cert=cert).polynomial for e in elements]
    word_set = Set{NCGenWord}()
    for p in nfs
        union!(word_set, keys(p.terms))
    end
    words = sort_words_desc(system.order, collect(word_set))
    m = length(words)
    n = length(elements)
    A = Matrix{C}(undef, m, n)
    for (i, w) in enumerate(words), j in 1:n
        A[i, j] = get(nfs[j].terms, w, coeff_zero(d))
    end
    bvec = [coeff_zero(d) for _ in 1:m]
    unks = [ScalarUnknown("c_$(j)", d; scope_id="li") for j in 1:n]
    linsys = ExactLinearSystem{D, C}(d, A, bvec, unks, ScalarConstraint[], Dict{Symbol, Any}())
    lres = solve_exact_linear_system(linsys)
    sol = lres.solution_space
    sv = verify_linear_solution_space(linsys, sol)
    scope = cv.valid ?
        "Presented quotient K⟨X⟩/I (verified ConfluenceCertificate)" :
        "Irreducible normal-form words only (no verified ConfluenceCertificate)"
    witness = isempty(sol.nullspace_basis) ? nothing : sol.nullspace_basis[1]
    return LinearIndependenceResult{D, C}(
        sol.is_unique, sol.rank, witness, sol.pivot_cols, scope, sv.valid)
end

"""
    extract_linear_basis(elements, system; cert=nothing) -> Tuple{Vector{GeneralNCPoly{D, C}}, Vector{Int}}

Extracts a linearly independent subset of `elements` using pivot columns of the
exact coordinate matrix.
"""
function extract_linear_basis(
        elements::Vector{GeneralNCPoly{D, C}},
        system::NCRewriteSystem{D, C};
        cert::Union{Nothing, ConfluenceCertificate} = nothing) where {D, C}
    li = check_linear_independence(elements, system; cert=cert)
    return elements[li.pivot_indices], li.pivot_indices
end

# ---------------------------------------------------------------------------
# 4. General Linear Operator Matrix Representation & Closure Detection
# ---------------------------------------------------------------------------

struct OperatorRepresentationResult{D<:CoefficientDomain, C}
    status::Symbol                  # :CLOSED, :NOT_CLOSED, :UNSUPPORTED
    matrix::Union{Nothing, Matrix{C}}
    basis::Vector{GeneralNCPoly{D, C}}
    images::Vector{GeneralNCPoly{D, C}}
    missing_directions::Vector{GeneralNCPoly{D, C}}
    confluence_verified::Bool
    verified::Bool
    reason::String
end

"""
    linear_operator_representation(L::Function, basis::Vector{GeneralNCPoly{D, C}}, system::NCRewriteSystem{D, C}; cert=nothing) -> OperatorRepresentationResult{D, C}

Computes `L(b_i)` for each `b_i` in `basis`, reduces via `normal_form`, and uses
`solve_coordinates` to determine whether `span(basis)` is closed under `L`:
- If closed: returns `:CLOSED` with exact matrix `M` such that `L(Ψ) = M * Ψ`
  (i.e. `L(b_i) = Σ_j M[i, j] * b_j`), independently verified.
- If NOT closed: returns `:NOT_CLOSED` and preserves all exact outside-span
  images in `missing_directions` — NEVER silently drops higher-order terms.
"""
function linear_operator_representation(
        L::Function,
        basis::Vector{GeneralNCPoly{D, C}},
        system::NCRewriteSystem{D, C};
        cert::Union{Nothing, ConfluenceCertificate} = nothing)::OperatorRepresentationResult{D, C} where {D, C}
    d = system.presentation.domain
    n = length(basis)
    cv = verify_confluence_certificate(system, cert)

    images = GeneralNCPoly{D, C}[]
    for b in basis
        img = L(b)
        nf = normal_form(system, img; cert=cert).polynomial
        push!(images, nf)
    end

    if !coeff_is_field(d)
        return OperatorRepresentationResult{D, C}(:UNSUPPORTED, nothing, copy(basis), images,
            GeneralNCPoly{D, C}[], cv.valid, false,
            "Exact coordinate extraction requires a field; $(coeff_domain_name(d)) is not a field.")
    end

    M = Matrix{C}(undef, n, n)
    missing = GeneralNCPoly{D, C}[]
    all_verified = true

    for i in 1:n
        cres = solve_coordinates(images[i], basis, system; cert=cert)
        if cres.status == :UNIQUE_COORDINATES || cres.status == :NON_UNIQUE_COORDINATES
            for j in 1:n
                M[i, j] = cres.coordinates[j]
            end
            all_verified = all_verified && cres.verified
        elseif cres.status == :NOT_IN_SPAN
            push!(missing, images[i])
        else
            return OperatorRepresentationResult{D, C}(:UNSUPPORTED, nothing, copy(basis), images,
                missing, cv.valid, false, cres.reason)
        end
    end

    if !isempty(missing)
        return OperatorRepresentationResult{D, C}(:NOT_CLOSED, nothing, copy(basis), images,
            missing, cv.valid, true,
            "Operator space is NOT closed under L: $(length(missing)) basis image(s) lie outside span(basis). Higher-order terms preserved.")
    end

    # Independently verify L(b_i) == Σ_j M[i, j] * b_j in `system`
    for i in 1:n
        reconstructed = gnc_zero(d)
        for j in 1:n
            if !coeff_iszero(d, M[i, j])
                reconstructed = reconstructed + gnc_smul(M[i, j], basis[j])
            end
        end
        eq_res = decide_nc_equality(system, images[i], reconstructed; cert=cert)
        if eq_res.decision != :EQUAL
            all_verified = false
        end
    end

    return OperatorRepresentationResult{D, C}(:CLOSED, M, copy(basis), images,
        GeneralNCPoly{D, C}[], cv.valid, all_verified,
        "Operator space is closed under L; exact $(n)×$(n) representation matrix M (L(Ψ) = M*Ψ) constructed and verified.")
end
