# JMC-GEN4C: Normal-Form Qualification, Constraint Extraction & Linear Classification.
#
# Mathematical boundaries:
# - `verify_confluence_certificate` NEVER blindly trusts `cert.is_confluent == true`.
#   It independently checks hashes, unoriented relations, rule termination & monicity,
#   and re-verifies all critical pairs via `check_confluence`.
# - Without a verified `ConfluenceCertificate`, coefficient extraction from irreducible
#   expressions is explicitly tagged `:sufficient_condition_only` — NEVER `:equivalent_in_presentation`.
# - Linear classification strictly separates `unknowns` from `parameters`, rejects
#   nonlinear terms (`x*y`, `x^2`) with `:NONLINEAR_UNSUPPORTED`, and rejects
#   non-central unknowns or unsupported coefficient rings (e.g. Z for field elimination).

# ---------------------------------------------------------------------------
# 1. Independent Confluence Certificate Verification (GEN4C Section 10.2)
# ---------------------------------------------------------------------------

struct ConfluenceVerificationResult
    valid::Bool
    reason::String
    rechecked_pairs::Int
end

"""
    verify_confluence_certificate(system::NCRewriteSystem, cert::Union{Nothing, ConfluenceCertificate}) -> ConfluenceVerificationResult

Independently verifies that `cert` is genuinely valid for `system`:
1. `cert !== nothing && cert.is_confluent`
2. `cert.system_hash == system.system_hash` and `cert.presentation_hash == system.presentation.presentation_hash`
3. `isempty(system.unoriented_relations)` (full presentation is represented)
4. `system.is_terminating` and every rule is monic and strictly order-decreasing under `system.order`
5. Re-runs `check_confluence(system)` so forged `ConfluenceCertificate(true, ...)` objects are rejected.
"""
function verify_confluence_certificate(
        system::NCRewriteSystem{D, C},
        cert::Union{Nothing, ConfluenceCertificate})::ConfluenceVerificationResult where {D, C}
    cert === nothing && return ConfluenceVerificationResult(false, "No ConfluenceCertificate supplied.", 0)
    cert.is_confluent || return ConfluenceVerificationResult(false, "ConfluenceCertificate reports is_confluent=false.", 0)
    if cert.system_hash != system.system_hash
        return ConfluenceVerificationResult(false,
            "Stale ConfluenceCertificate: system_hash mismatch ($(cert.system_hash) != $(system.system_hash)).", 0)
    end
    if cert.presentation_hash != system.presentation.presentation_hash
        return ConfluenceVerificationResult(false,
            "Stale ConfluenceCertificate: presentation_hash mismatch.", 0)
    end
    if !isempty(system.unoriented_relations)
        return ConfluenceVerificationResult(false,
            "Rewrite system has $(length(system.unoriented_relations)) unoriented presentation relation(s).", 0)
    end
    if !system.is_terminating
        return ConfluenceVerificationResult(false, "Rewrite system is not certified terminating.", 0)
    end
    for r in system.rules
        if !r.is_monic || !_is_strictly_decreasing(system.order, r.lhs_word, r.rhs_poly)
            return ConfluenceVerificationResult(false,
                "Rule '$(r.id)' fails monicity or strict order-decreasingness under $(typeof(system.order)).", 0)
        end
    end
    recheck = check_confluence(system)
    if !recheck.is_confluent
        return ConfluenceVerificationResult(false,
            "Independent confluence re-check failed: $(recheck.reason)", recheck.total_critical_pairs)
    end
    return ConfluenceVerificationResult(true,
        "ConfluenceCertificate independently verified ($(recheck.total_critical_pairs) critical pair(s) resolved; full presentation oriented).",
        recheck.total_critical_pairs)
end

# ---------------------------------------------------------------------------
# 2. Scalar Constraints & Extraction Evidence
# ---------------------------------------------------------------------------

struct ScalarConstraint
    poly::ScalarPoly
    source_word::Union{Nothing, NCGenWord}
    source_equation_id::String
end

struct ConstraintExtractionEvidence
    status::Symbol                          # :SUCCESS, :RESOURCE_LIMIT, :INVALID_INPUT
    equation_ids::Vector{String}
    unknowns::Vector{ScalarUnknown}
    parameters::Vector{ScalarParameter}
    ansatz_scope::String
    expanded_polys::Vector{Any}
    reduced_polys::Vector{Any}
    rewrite_traces::Vector{Any}
    traces_verified::Bool
    normal_form_certified::Bool
    confluence_reverified::Bool
    linear_independence_basis::String
    equivalence_kind::Symbol                # :equivalent_in_presentation, :sufficient_condition_only
    constraints::Vector{ScalarConstraint}
    dependencies::Vector{String}
    reason::String
    metrics::Dict{Symbol, Any}
end

"""
    extract_constraints(eqsys::EquationSystem; ansatz=nothing, max_reduction_steps=20_000, max_terms=10_000) -> ConstraintExtractionEvidence

Expands each equation `lhs - rhs = 0`, applies certified noncommutative reduction
for `:nc_algebra_equation`s, independently verifies every rewrite trace and
`ConfluenceCertificate`, and extracts scalar polynomial constraints `p_w(x) = 0`.
"""
function extract_constraints(
        eqsys::EquationSystem;
        ansatz::Union{Nothing, LinearAnsatz} = nothing,
        max_reduction_steps::Int = 20_000,
        max_terms::Int = 10_000)::ConstraintExtractionEvidence
    for u in eqsys.unknowns
        if !u.is_central
            return ConstraintExtractionEvidence(
                :INVALID_INPUT, [e.id for e in eqsys.equations],
                eqsys.unknowns, eqsys.parameters, "", Any[], Any[], Any[],
                false, false, false, "None", :sufficient_condition_only,
                ScalarConstraint[], String[],
                "Unknown '$(u.id)' is not central (is_central=false); scalar coefficient extraction requires central unknowns.",
                Dict{Symbol, Any}())
        end
    end

    eq_ids = String[]
    expanded = Any[]
    reduced = Any[]
    traces = Any[]
    deps = String[]
    constraints = ScalarConstraint[]
    all_traces_verified = true
    all_nf_certified = true
    all_conf_reverified = true
    total_nc_terms = 0
    total_rewrite_steps = 0

    for eq in eqsys.equations
        push!(eq_ids, eq.id)
        append!(deps, eq.dependencies)

        if eq.equation_kind == :scalar_equation
            diff = eq.lhs - eq.rhs
            push!(expanded, diff)
            push!(reduced, diff)
            if !iszero(diff)
                push!(constraints, ScalarConstraint(diff, nothing, eq.id))
            end
        elseif eq.equation_kind == :nc_algebra_equation
            diff = eq.lhs - eq.rhs
            push!(expanded, diff)

            sys = eq.system
            # Verify confluence on the original system (never blindly trust cert.is_confluent)
            cv = verify_confluence_certificate(sys, eq.cert)
            if !cv.valid
                all_nf_certified = false
                all_conf_reverified = false
            end

            # Lift rewrite system to ScalarPolyDomain for reducing expressions with unknowns
            lifted_sys = lift_rewrite_system_to_scalar_poly(sys)
            red = reduce_nc_poly(lifted_sys, diff;
                max_steps=max_reduction_steps, max_terms=max_terms)
            push!(reduced, red.polynomial)
            push!(traces, red.trace)
            total_rewrite_steps += red.metrics[:steps]

            if red.status != :SUCCESS
                return ConstraintExtractionEvidence(
                    :RESOURCE_LIMIT, eq_ids, eqsys.unknowns, eqsys.parameters,
                    ansatz === nothing ? "Direct equation system" : ansatz.scope_description,
                    expanded, reduced, traces, false, false, false,
                    "Reduction did not complete", :sufficient_condition_only,
                    constraints, unique(deps),
                    "Reduction of equation '$(eq.id)' failed with status $(red.status): $(red.reason)",
                    Dict{Symbol, Any}(:rewrite_steps => total_rewrite_steps))
            end

            tv = verify_rewrite_trace(lifted_sys, red.trace)
            if !tv.valid
                all_traces_verified = false
            end

            # Deterministic word ordering for extracted constraints
            words = sort_words_desc(lifted_sys.order, collect(keys(red.polynomial.terms)))
            total_nc_terms += length(words)
            for w in words
                c = red.polynomial.terms[w]
                if !iszero(c)
                    push!(constraints, ScalarConstraint(c, w, eq.id))
                end
            end
        end
    end

    has_nc = any(e -> e.equation_kind == :nc_algebra_equation, eqsys.equations)
    equiv_kind = if !has_nc
        :equivalent_in_presentation
    elseif all_nf_certified && all_conf_reverified && all_traces_verified
        :equivalent_in_presentation
    else
        :sufficient_condition_only
    end

    li_basis = if !has_nc
        "Direct scalar equations over $(coeff_domain_name(eqsys.domain))."
    elseif equiv_kind == :equivalent_in_presentation
        "Irreducible normal words form a linear basis of the presented quotient K⟨X⟩/I via Bergman's Diamond Lemma (independently re-verified)."
    else
        "No verified ConfluenceCertificate; irreducible words are NOT certified linearly independent (sufficient condition only)."
    end

    ansatz_scope = ansatz === nothing ? "Direct equation system" : ansatz.scope_description
    reason = "Extracted $(length(constraints)) scalar constraint(s) from $(length(eqsys.equations)) equation(s) ($(equiv_kind))."

    return ConstraintExtractionEvidence(
        :SUCCESS, eq_ids, eqsys.unknowns, eqsys.parameters, ansatz_scope,
        expanded, reduced, traces, all_traces_verified,
        all_nf_certified, all_conf_reverified, li_basis, equiv_kind,
        constraints, unique(deps), reason,
        Dict{Symbol, Any}(
            :num_equations => length(eqsys.equations),
            :num_constraints => length(constraints),
            :normal_form_monomials => total_nc_terms,
            :rewrite_steps => total_rewrite_steps,
        ))
end

# ---------------------------------------------------------------------------
# 3. Exact Linear System Representation & Automatic Linear Classification
# ---------------------------------------------------------------------------

struct ExactLinearSystem{D<:CoefficientDomain, C}
    domain::D
    A::Matrix{C}
    b::Vector{C}
    unknowns::Vector{ScalarUnknown}
    source_constraints::Vector{ScalarConstraint}
    metrics::Dict{Symbol, Any}
end

struct LinearClassificationResult
    status::Symbol                          # :LINEAR, :NONLINEAR_UNSUPPORTED, :PARAMETRIC_LINEAR, :UNSUPPORTED, :RESOURCE_LIMIT, :INVALID_INPUT
    linear_system::Union{Nothing, ExactLinearSystem}
    parametric_A::Union{Nothing, Matrix{ScalarPoly}}
    parametric_b::Union{Nothing, Vector{ScalarPoly}}
    reason::String
    metrics::Dict{Symbol, Any}
end

"""
    classify_and_extract_linear_system(constraints, unknowns, domain; parameters=ScalarParameter[], max_matrix_entries=250_000) -> LinearClassificationResult

Automatically classifies whether `constraints` form an affine-linear system
`A * x = b` in `unknowns` over `domain`:
- Strictly distinguishes `unknowns` from `parameters`.
- Rejects any monomial with total degree > 1 in `unknowns` (`:NONLINEAR_UNSUPPORTED`).
- Rejects undeclared variables in `ScalarPoly` (`:INVALID_INPUT`).
- If coefficients depend on `parameters`, returns `:PARAMETRIC_LINEAR` with
  `parametric_A`, `parametric_b` (NEVER silently divides by symbolic parameters).
- For `RationalDomain` and `FiniteFieldPrimeDomain`, builds `ExactLinearSystem{D, C}`.
- For `IntegerDomain`, builds `ExactLinearSystem{IntegerDomain, BigInt}` (the solver
  will reject field elimination over Z rather than silently promoting to Q).
"""
function classify_and_extract_linear_system(
        constraints::Vector{ScalarConstraint},
        unknowns::Vector{ScalarUnknown},
        domain::D;
        parameters::Vector{ScalarParameter} = ScalarParameter[],
        max_matrix_entries::Int = 250_000)::LinearClassificationResult where {D<:CoefficientDomain}
    m = length(constraints)
    n = length(unknowns)
    if m * n > max_matrix_entries
        return LinearClassificationResult(:RESOURCE_LIMIT, nothing, nothing, nothing,
            "Matrix size $(m)×$(n) exceeds max_matrix_entries=$(max_matrix_entries).",
            Dict{Symbol, Any}(:m => m, :n => n))
    end

    for u in unknowns
        if !u.is_central
            return LinearClassificationResult(:INVALID_INPUT, nothing, nothing, nothing,
                "Unknown '$(u.id)' is non-central and cannot enter a scalar linear system.",
                Dict{Symbol, Any}(:m => m, :n => n))
        end
    end

    unk_key_to_col = Dict{String, Int}()
    for (j, u) in enumerate(unknowns)
        k = unknown_poly_key(u)
        haskey(unk_key_to_col, k) && return LinearClassificationResult(:INVALID_INPUT, nothing, nothing, nothing,
            "Duplicate unknown key '$(k)'.", Dict{Symbol, Any}(:m => m, :n => n))
        unk_key_to_col[k] = j
    end

    param_keys = Set{String}(param_poly_key(p) for p in parameters)

    pA = [scalar_zero() for _ in 1:m, _ in 1:n]
    pb = [scalar_zero() for _ in 1:m]
    has_parameters = false

    for (i, sc) in enumerate(constraints)
        for (mon, coeff) in sc.poly.terms
            unk_deg = 0
            unk_col = 0
            param_pairs = Pair{String, Int}[]

            for (vname, exp) in mon
                if haskey(unk_key_to_col, vname)
                    unk_deg += exp
                    unk_col = unk_key_to_col[vname]
                elseif vname in param_keys
                    has_parameters = true
                    push!(param_pairs, vname => exp)
                else
                    return LinearClassificationResult(:INVALID_INPUT, nothing, nothing, nothing,
                        "Undeclared variable '$(vname)' in constraint from equation '$(sc.source_equation_id)'.",
                        Dict{Symbol, Any}(:m => m, :n => n))
                end
            end

            if unk_deg > 1
                return LinearClassificationResult(:NONLINEAR_UNSUPPORTED, nothing, nothing, nothing,
                    "Nonlinear term of degree $(unk_deg) in unknowns found in equation '$(sc.source_equation_id)'.",
                    Dict{Symbol, Any}(:m => m, :n => n, :nonlinear_degree => unk_deg))
            end

            pmon = _norm_scalar_monomial(param_pairs)
            pterm = ScalarPoly(Dict{ScalarMonomial, Rational{BigInt}}(pmon => coeff))
            if unk_deg == 1
                pA[i, unk_col] = pA[i, unk_col] + pterm
            else
                # Equation is (Σ a_j x_j) + c = 0  ==>  Σ a_j x_j = -c
                pb[i] = pb[i] - pterm
            end
        end
    end

    if has_parameters || domain isa ScalarPolyDomain
        return LinearClassificationResult(:PARAMETRIC_LINEAR, nothing, pA, pb,
            "Classified as parametric affine-linear system ($(m)×$(n)) over symbolic parameters.",
            Dict{Symbol, Any}(:m => m, :n => n, :has_parameters => has_parameters))
    end

    # Convert constant ScalarPolys into exact coefficients of `domain`
    C = coeff_type(domain)
    A = Matrix{C}(undef, m, n)
    b = Vector{C}(undef, m)
    for i in 1:m
        c_b = get(pb[i].terms, (), Rational{BigInt}(0))
        b[i] = _coerce_rational_to_domain(domain, c_b)
        for j in 1:n
            c_a = get(pA[i, j].terms, (), Rational{BigInt}(0))
            A[i, j] = _coerce_rational_to_domain(domain, c_a)
        end
    end

    sys = ExactLinearSystem{D, C}(domain, A, b, copy(unknowns), copy(constraints),
        Dict{Symbol, Any}(:m => m, :n => n))
    return LinearClassificationResult(:LINEAR, sys, nothing, nothing,
        "Classified as exact affine-linear system ($(m)×$(n)) over $(coeff_domain_name(domain)).",
        Dict{Symbol, Any}(:m => m, :n => n))
end

function _coerce_rational_to_domain(d::RationalDomain, r::Rational{BigInt})
    return r
end

function _coerce_rational_to_domain(d::IntegerDomain, r::Rational{BigInt})
    denominator(r) == 1 || throw(DomainError(r, "Non-integer rational $(r) cannot be coerced into IntegerDomain"))
    return numerator(r)
end

function _coerce_rational_to_domain(d::FiniteFieldPrimeDomain, r::Rational{BigInt})
    num = mod(numerator(r), d.p)
    den = mod(denominator(r), d.p)
    iszero(den) && throw(DomainError(r, "Denominator $(denominator(r)) is 0 mod $(d.p)"))
    return coeff_mul(d, num, coeff_inv(d, den))
end
