# Design-level invariant for v0.3 ADR-0025 (BINDER-DOMAIN-CONTEXT-01/03/05),
# forward-ported from v0.2.2 ADR-0024:
# the binder-local membership fact is formed from the validated (lowered)
# domain, shifted one binder level, and never carries a deferred reduction
# source or stale source syntax into the body environment.
# Run: julia --project=. test/design/fp3b001_validated_binder_context.jl
using Test, SetSemantics
const FPD = SetSemantics

@testset "FP-3B0-01 validated binder-domain local fact invariant" begin
    SETS = DeclaredConstantTerm("fp3b001.design.Sets", SetKind)

    # The helper stays private.
    @test :_binder_local_membership_fact ∉ names(SetSemantics)

    # Helper contract: validated domain -> shift one binder level -> membership
    # fact. The binder variable keeps its nominal identity (never shifted).
    variable = FPD._SurfaceVariableTerm(:v, ObjectKind, SETS)

    ground = SETS
    fact_ground = FPD._binder_local_membership_fact(variable, ground)
    @test fact_ground isa MembershipFormula
    @test fact_ground.element === variable
    @test fact_ground.set == ground
    @test !FPD._contains_deferred_reduction_source(fact_ground)

    open_domain = product_set(BoundVariableTerm(0, SetKind), SETS)
    fact_open = FPD._binder_local_membership_fact(variable, open_domain)
    @test fact_open.set == product_set(BoundVariableTerm(1, SetKind), SETS)
    @test fact_open.set != open_domain
    @test fact_open.element === variable
    @test !FPD._contains_deferred_reduction_source(fact_open)

    # The helper is not a validator: its input is already the lowered domain.
    # A canonical domain passes through unchanged modulo the +1 shift, with no
    # deferred reduction source introduced.
    L = DeclaredConstantTerm("fp3b001.design.L", SetKind)
    J = formal_total_map("fp3b001.design.J", L, SETS; result_kind=SetKind)
    l = ParameterTerm("fp3b001.design.l", ObjectKind)
    ctx = FormationContext(membership_formula(l, L))
    Jl = map_apply_term(J, l; context=ctx)
    fact_map = FPD._binder_local_membership_fact(variable, Jl)
    @test fact_map.set == Jl
    @test !FPD._contains_deferred_reduction_source(fact_map)

    # BINDER-DOMAIN-CONTEXT-01 observable consequence: the canonical body of a
    # nested binder over a deferred source domain carries the validated domain,
    # not the source recipe.
    nested = forall_in(L; name=:same) do index, c
        value = map_apply_term(J, index; context=c)
        forall_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end
    @test nested isa ForAllInFormula
    @test !FPD._contains_deferred_reduction_source(nested)
    lowered = substitute_bound(nested.body, l)
    @test lowered.domain == Jl
    @test lowered.body.set == Jl

    # Context progress (BINDER-DOMAIN-CONTEXT-03): re-deriving current facts
    # from the constructed body environment terminates; canonicalization is
    # idempotent on the result.
    @test canonicalize(nested) == nested

    # Phase separation (BINDER-DOMAIN-CONTEXT-05): builder-time contexts keep
    # their source-language facts; the repair governs only lowering time.
    built = Ref{Any}(nothing)
    forall_in(L; name=:b) do x, c
        built[] = c
        BottomFormula()
    end
    builder_fact = built[].facts[end]
    @test builder_fact isa MembershipFormula
    @test builder_fact.element isa FPD._SurfaceVariableTerm
    @test builder_fact.set == L
end
