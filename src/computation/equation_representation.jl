# JMC-GEN4C: Mathematical Unknowns, Parameters, Equations, Linear Ansätze & Solve Tasks.
#
# Mathematical boundaries:
# - `ScalarUnknown` and `ScalarParameter` have stable mathematical identity
#   `(id, domain, scope_id, role, is_central)` — NEVER `display_name`.
# - Two unknowns with the same `display_name` in different scopes or with different
#   `id`s are distinct mathematical objects and are NEVER merged by name.
# - Unknowns are strictly separated from parameters and from noncommutative generators.
# - `LinearAnsatz` tracks its `basis_status` and `completeness_scope` so solutions
#   over a finite ansatz are NEVER falsely reported as all solutions of an infinite-
#   dimensional algebra.

# ---------------------------------------------------------------------------
# 1. Mathematical Unknowns & Parameters
# ---------------------------------------------------------------------------

const VALID_VARIABLE_ROLES = (:unknown, :parameter)

"""
    ScalarUnknown

Stable mathematical identity for a scalar unknown variable in an equation system.
Equality and hashing depend strictly on `(id, domain, scope_id, is_central)` —
NEVER on `display_name`.
"""
struct ScalarUnknown
    id::String
    display_name::String
    domain::CoefficientDomain
    scope_id::String
    is_central::Bool

    function ScalarUnknown(
            id::String,
            domain::CoefficientDomain;
            display_name::String = id,
            scope_id::String = "default",
            is_central::Bool = true)
        isempty(id) && throw(ArgumentError("ScalarUnknown id must be non-empty"))
        return new(id, display_name, domain, scope_id, is_central)
    end
end

scalar_unknown(id::String, domain::CoefficientDomain; kwargs...) =
    ScalarUnknown(id, domain; kwargs...)

function Base.:(==)(a::ScalarUnknown, b::ScalarUnknown)
    return a.id == b.id &&
           a.domain == b.domain &&
           a.scope_id == b.scope_id &&
           a.is_central == b.is_central
end

function Base.hash(u::ScalarUnknown, h::UInt)
    return hash((:ScalarUnknown, u.id, u.domain, u.scope_id, u.is_central), h)
end

Base.show(io::IO, u::ScalarUnknown) = print(io, u.display_name)

"""
    ScalarParameter

Stable mathematical identity for a fixed symbolic parameter (distinct from a solve unknown).
Equality and hashing depend strictly on `(id, domain, scope_id, is_central)` —
NEVER on `display_name`.
"""
struct ScalarParameter
    id::String
    display_name::String
    domain::CoefficientDomain
    scope_id::String
    is_central::Bool

    function ScalarParameter(
            id::String,
            domain::CoefficientDomain = ScalarPolyDomain();
            display_name::String = id,
            scope_id::String = "default",
            is_central::Bool = true)
        isempty(id) && throw(ArgumentError("ScalarParameter id must be non-empty"))
        return new(id, display_name, domain, scope_id, is_central)
    end
end

scalar_parameter(id::String, domain::CoefficientDomain = ScalarPolyDomain(); kwargs...) =
    ScalarParameter(id, domain; kwargs...)

function Base.:(==)(a::ScalarParameter, b::ScalarParameter)
    return a.id == b.id &&
           a.domain == b.domain &&
           a.scope_id == b.scope_id &&
           a.is_central == b.is_central
end

function Base.hash(p::ScalarParameter, h::UInt)
    return hash((:ScalarParameter, p.id, p.domain, p.scope_id, p.is_central), h)
end

Base.show(io::IO, p::ScalarParameter) = print(io, p.display_name)

# Canonical internal variable keys inside ScalarPoly so unknowns and parameters
# can never collide with each other or with same-display-name variables in other scopes.
unknown_poly_key(u::ScalarUnknown)::String = "__unk::$(u.scope_id)::$(u.id)"
param_poly_key(p::ScalarParameter)::String = "__prm::$(p.scope_id)::$(p.id)"

unknown_scalar_poly(u::ScalarUnknown)::ScalarPoly = scalar_var(unknown_poly_key(u))
param_scalar_poly(p::ScalarParameter)::ScalarPoly = scalar_var(param_poly_key(p))

# ---------------------------------------------------------------------------
# 2. Lifting GeneralNCPoly to ScalarPolyDomain for Parametric / Ansatz Arithmetic
# ---------------------------------------------------------------------------

"""
    lift_nc_poly_to_scalar_poly(p::GeneralNCPoly) -> GeneralNCPoly{ScalarPolyDomain, ScalarPoly}

Lifts a `GeneralNCPoly` over `RationalDomain`, `IntegerDomain`, or `ScalarPolyDomain`
into `GeneralNCPoly{ScalarPolyDomain, ScalarPoly}` so it can be combined with
symbolic parameters or `LinearAnsatz` expressions.
"""
function lift_nc_poly_to_scalar_poly(p::GeneralNCPoly{ScalarPolyDomain, ScalarPoly})
    return p
end

function lift_nc_poly_to_scalar_poly(p::GeneralNCPoly{RationalDomain, Rational{BigInt}})
    dom = ScalarPolyDomain()
    terms = Dict{NCGenWord, ScalarPoly}(w => scalar_const(c) for (w, c) in p.terms)
    return _clean_general_nc_poly(dom, terms)
end

function lift_nc_poly_to_scalar_poly(p::GeneralNCPoly{IntegerDomain, BigInt})
    dom = ScalarPolyDomain()
    terms = Dict{NCGenWord, ScalarPoly}(w => scalar_const(c) for (w, c) in p.terms)
    return _clean_general_nc_poly(dom, terms)
end

function lift_nc_poly_to_scalar_poly(p::GeneralNCPoly{FiniteFieldPrimeDomain, BigInt})
    throw(ArgumentError(
        "Cannot lift FiniteFieldPrimeDomain (F_$(p.domain.p)) polynomial into characteristic-0 ScalarPolyDomain"))
end

"""
    lift_rewrite_system_to_scalar_poly(system::NCRewriteSystem) -> NCRewriteSystem{ScalarPolyDomain, ScalarPoly}

Lifts a terminating `NCRewriteSystem` over `RationalDomain` or `ScalarPolyDomain`
to `ScalarPolyDomain` for reducing expressions containing scalar unknowns/parameters.
"""
function lift_rewrite_system_to_scalar_poly(system::NCRewriteSystem{ScalarPolyDomain, ScalarPoly})
    return system
end

function lift_rewrite_system_to_scalar_poly(system::NCRewriteSystem{RationalDomain, Rational{BigInt}})
    sdom = ScalarPolyDomain()
    lifted_rels = NCRelation{ScalarPolyDomain, ScalarPoly}[
        NCRelation(r.id, r.name, lift_nc_poly_to_scalar_poly(r.poly);
            source_kind=r.source_kind, dependencies=r.dependencies, law=r.law, theorem=r.theorem)
        for r in system.presentation.relations
    ]
    lifted_pres = presented_nc_algebra(
        system.presentation.id,
        system.presentation.name,
        sdom,
        system.presentation.generators,
        lifted_rels;
        theory=system.presentation.theory
    )
    lifted_rules = DirectedNCRule{ScalarPolyDomain, ScalarPoly}[
        DirectedNCRule{ScalarPolyDomain, ScalarPoly}(
            r.id, r.name, r.lhs_word, lift_nc_poly_to_scalar_poly(r.rhs_poly),
            NCRelation(r.source_relation.id, r.source_relation.name,
                lift_nc_poly_to_scalar_poly(r.source_relation.poly);
                source_kind=r.source_relation.source_kind,
                dependencies=r.source_relation.dependencies,
                law=r.source_relation.law,
                theorem=r.source_relation.theorem),
            r.orientation, r.is_monic, r.is_order_decreasing, lifted_pres.presentation_hash)
        for r in system.rules
    ]
    lifted_unoriented = NCRelation{ScalarPolyDomain, ScalarPoly}[
        NCRelation(r.id, r.name, lift_nc_poly_to_scalar_poly(r.poly);
            source_kind=r.source_kind, dependencies=r.dependencies, law=r.law, theorem=r.theorem)
        for r in system.unoriented_relations
    ]
    sh = _compute_system_hash(lifted_pres, lifted_rules)
    return NCRewriteSystem{ScalarPolyDomain, ScalarPoly, typeof(system.order)}(
        lifted_pres, system.order, lifted_rules, lifted_unoriented,
        system.is_terminating, system.termination_basis, sh)
end

# ---------------------------------------------------------------------------
# 3. Finite Linear Ansatz
# ---------------------------------------------------------------------------

const VALID_BASIS_STATUSES = (
    :certified_algebra_basis,
    :certified_subspace_basis,
    :spanning_set,
    :unverified_candidates,
)

"""
    LinearAnsatz{D<:CoefficientDomain, C}

Finite linear parameterization `X = Σ_i x_i b_i` of an unknown element in a
presented noncommutative algebra, where `x_i` are central `ScalarUnknown`s over
coefficient domain `D` and `b_i` are finite expressions in the algebra.
"""
struct LinearAnsatz{D<:CoefficientDomain, C}
    name::String
    domain::D
    unknowns::Vector{ScalarUnknown}
    basis_elements::Vector{GeneralNCPoly{D, C}}
    basis_status::Symbol
    scope_description::String
    expr::GeneralNCPoly{ScalarPolyDomain, ScalarPoly}
    presentation_hash::UInt64

    function LinearAnsatz(
            name::String,
            domain::D,
            unknowns::Vector{ScalarUnknown},
            basis_elements::Vector{GeneralNCPoly{D, C}};
            basis_status::Symbol = :unverified_candidates,
            scope_description::String = "",
            presentation_hash::UInt64 = UInt64(0)) where {D<:CoefficientDomain, C}
        length(unknowns) == length(basis_elements) ||
            throw(ArgumentError("Number of unknowns ($(length(unknowns))) must match number of basis elements ($(length(basis_elements)))"))
        basis_status in VALID_BASIS_STATUSES ||
            throw(ArgumentError("Invalid basis_status: $(basis_status)"))
        length(unique(unknowns)) == length(unknowns) ||
            throw(ArgumentError("Duplicate ScalarUnknown identities in LinearAnsatz '$(name)'"))
        for u in unknowns
            u.is_central || throw(ArgumentError(
                "LinearAnsatz requires central scalar unknowns; '$(u.id)' has is_central=false"))
            u.domain == domain || throw(ArgumentError(
                "Unknown '$(u.id)' domain $(coeff_domain_name(u.domain)) does not match ansatz domain $(coeff_domain_name(domain))"))
        end
        for b in basis_elements
            b.domain == domain || throw(ArgumentError(
                "Basis element domain does not match ansatz domain $(coeff_domain_name(domain))"))
        end

        sdom = ScalarPolyDomain()
        expr = gnc_zero(sdom)
        for (u, b) in zip(unknowns, basis_elements)
            lifted_b = lift_nc_poly_to_scalar_poly(b)
            expr = expr + gnc_smul(unknown_scalar_poly(u), lifted_b)
        end
        sdesc = isempty(scope_description) ?
            "Finite linear ansatz '$(name)' over $(length(basis_elements)) generator expression(s) ($(basis_status))" :
            scope_description
        return new{D, C}(name, domain, copy(unknowns), copy(basis_elements),
            basis_status, sdesc, expr, presentation_hash)
    end
end

function linear_ansatz(
        name::String,
        domain::D,
        unknowns::Vector{ScalarUnknown},
        basis_elements::Vector{GeneralNCPoly{D, C}};
        basis_status::Symbol = :unverified_candidates,
        scope_description::String = "",
        presentation_hash::UInt64 = UInt64(0)) where {D<:CoefficientDomain, C}
    return LinearAnsatz(name, domain, unknowns, basis_elements;
        basis_status=basis_status, scope_description=scope_description,
        presentation_hash=presentation_hash)
end

# Convenience constructor from symbol/string names + rewrite system
function linear_ansatz(
        system::NCRewriteSystem{D, C},
        basis_elements::Vector{GeneralNCPoly{D, C}},
        unknown_ids::Vector{String};
        name::String = "X",
        scope_id::String = system.presentation.id,
        basis_status::Symbol = :unverified_candidates,
        scope_description::String = "") where {D<:CoefficientDomain, C}
    dom = system.presentation.domain
    unks = [ScalarUnknown(uid, dom; display_name=uid, scope_id=scope_id, is_central=true) for uid in unknown_ids]
    return LinearAnsatz(name, dom, unks, basis_elements;
        basis_status=basis_status, scope_description=scope_description,
        presentation_hash=system.presentation.presentation_hash)
end

# ---------------------------------------------------------------------------
# 4. Mathematical Equations, Equation Systems & Solve Tasks
# ---------------------------------------------------------------------------

const VALID_EQUATION_KINDS = (:nc_algebra_equation, :scalar_equation)

"""
    AlgebraicEquation

A mathematical equation `lhs = rhs` with explicit semantic kind, domain,
optional rewrite system & confluence certificate, scope, and dependencies.
"""
struct AlgebraicEquation
    id::String
    name::String
    lhs::Any
    rhs::Any
    equation_kind::Symbol
    domain::CoefficientDomain
    system::Union{Nothing, NCRewriteSystem}
    cert::Union{Nothing, ConfluenceCertificate}
    scope_id::String
    dependencies::Vector{String}

    function AlgebraicEquation(
            id::String,
            name::String,
            lhs::Any,
            rhs::Any,
            equation_kind::Symbol,
            domain::CoefficientDomain;
            system::Union{Nothing, NCRewriteSystem} = nothing,
            cert::Union{Nothing, ConfluenceCertificate} = nothing,
            scope_id::String = "default",
            dependencies::Vector{String} = String[])
        equation_kind in VALID_EQUATION_KINDS ||
            throw(ArgumentError("Invalid equation_kind: $(equation_kind)"))
        if equation_kind == :nc_algebra_equation
            system === nothing && throw(ArgumentError(
                "nc_algebra_equation '$(id)' requires an NCRewriteSystem"))
        end
        return new(id, name, lhs, rhs, equation_kind, domain, system, cert,
            scope_id, copy(dependencies))
    end
end

function nc_equation(
        id::String,
        lhs::GeneralNCPoly{ScalarPolyDomain, ScalarPoly},
        rhs::GeneralNCPoly{ScalarPolyDomain, ScalarPoly},
        system::NCRewriteSystem;
        name::String = id,
        cert::Union{Nothing, ConfluenceCertificate} = nothing,
        domain::CoefficientDomain = system.presentation.domain,
        scope_id::String = system.presentation.id,
        dependencies::Vector{String} = String[])
    return AlgebraicEquation(id, name, lhs, rhs, :nc_algebra_equation, domain;
        system=system, cert=cert, scope_id=scope_id, dependencies=dependencies)
end

function nc_equation(
        id::String,
        lhs::GeneralNCPoly{ScalarPolyDomain, ScalarPoly},
        rhs::GeneralNCPoly{RationalDomain, Rational{BigInt}},
        system::NCRewriteSystem;
        kwargs...)
    return nc_equation(id, lhs, lift_nc_poly_to_scalar_poly(rhs), system; kwargs...)
end

function nc_equation(
        id::String,
        lhs::GeneralNCPoly{RationalDomain, Rational{BigInt}},
        rhs::GeneralNCPoly{ScalarPolyDomain, ScalarPoly},
        system::NCRewriteSystem;
        kwargs...)
    return nc_equation(id, lift_nc_poly_to_scalar_poly(lhs), rhs, system; kwargs...)
end

function scalar_equation(
        id::String,
        lhs::ScalarPoly,
        rhs::ScalarPoly,
        domain::CoefficientDomain = RationalDomain();
        name::String = id,
        scope_id::String = "default",
        dependencies::Vector{String} = String[])
    return AlgebraicEquation(id, name, lhs, rhs, :scalar_equation, domain;
        scope_id=scope_id, dependencies=dependencies)
end

"""
    EquationSystem

A joint system of mathematical equations over declared unknowns and parameters.
"""
struct EquationSystem
    equations::Vector{AlgebraicEquation}
    unknowns::Vector{ScalarUnknown}
    parameters::Vector{ScalarParameter}
    domain::CoefficientDomain
    scope_id::String

    function EquationSystem(
            equations::Vector{AlgebraicEquation},
            unknowns::Vector{ScalarUnknown},
            domain::CoefficientDomain;
            parameters::Vector{ScalarParameter} = ScalarParameter[],
            scope_id::String = "default")
        length(unique(unknowns)) == length(unknowns) ||
            throw(ArgumentError("Duplicate ScalarUnknown identities in EquationSystem"))
        length(unique(parameters)) == length(parameters) ||
            throw(ArgumentError("Duplicate ScalarParameter identities in EquationSystem"))
        return new(copy(equations), copy(unknowns), copy(parameters), domain, scope_id)
    end
end

const VALID_SOLVE_GOALS = (
    :all_solutions,
    :single_solution,
    :consistency_check,
    :centralizer,
    :coordinates,
)

const VALID_SOLVE_STATUSES = (
    :UNIQUE_SOLUTION,
    :PARAMETRIZED_ALL_SOLUTIONS,
    :PARTIAL_SOLUTIONS,
    :NO_SOLUTION,
    :CONDITIONAL_SOLUTION,
    :SUFFICIENT_CONDITION_ONLY,
    :MISSING_EVIDENCE,
    :NONLINEAR_UNSUPPORTED,
    :UNSUPPORTED,
    :UNKNOWN,
    :RESOURCE_LIMIT,
    :INVALID_INPUT,
)

"""
    SolveTask

Unified task description for GEN4C equation solving.
"""
struct SolveTask
    system::EquationSystem
    goal::Symbol
    ansatz::Union{Nothing, LinearAnsatz}
    parameter_assumptions::Dict{ScalarParameter, Symbol}
    require_verification::Bool
    budget::Dict{Symbol, Int}

    function SolveTask(
            system::EquationSystem;
            goal::Symbol = :all_solutions,
            ansatz::Union{Nothing, LinearAnsatz} = nothing,
            parameter_assumptions::Dict{ScalarParameter, Symbol} = Dict{ScalarParameter, Symbol}(),
            require_verification::Bool = true,
            budget::Dict{Symbol, Int} = Dict{Symbol, Int}(
                :max_unknowns => 256,
                :max_equations => 2048,
                :max_matrix_entries => 250_000,
                :max_elimination_steps => 200_000,
                :max_reduction_steps => 20_000,
                :max_terms => 10_000,
            ))
        goal in VALID_SOLVE_GOALS ||
            throw(ArgumentError("Invalid solve goal: $(goal)"))
        return new(system, goal, ansatz, copy(parameter_assumptions),
            require_verification, copy(budget))
    end
end
