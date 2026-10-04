# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API.
# Existing API audit only; no prototype types repair production behavior.
# Post-forward-port re-audit: the v0.2.1 -> v0.3 semantic forward-port repaired
# the binder source defects this audit originally documented. Assertions B3-B6
# and the canonical-membership case below previously encoded the pre-repair
# behavior (premature canonical publication / eager construction-time throw).
# They now audit the repaired contract: session-local deferred representations
# that reject at the canonicalization/portability/digest boundaries, and the
# formerly broken public ladder lowering to its advertised target. Historical
# diagnosis is preserved in docs/V0.3_Campaign3B0_Binder_Audit.md; this file
# records the post-repair observation contract only.
using Test, SetSemantics

observe_binder(f) = try f() catch e; e end

@testset "3B0-B production binder reduction ladder" begin
    I = DeclaredConstantTerm("3B0.B.I", SetKind)
    U = DeclaredConstantTerm("3B0.B.U", SetKind)
    Sets = DeclaredConstantTerm("3B0.B.Sets", SetKind) # bounded diagnostic only
    b0 = BoundVariableTerm(0, SetKind)
    b1 = BoundVariableTerm(1, SetKind)
    x0 = BoundVariableTerm(0, ObjectKind)
    @test SetSemantics._is_core_formation_domain(b0) # B1
    raw = exists_in(Sets; kind=SetKind) do u, c
        forall_in(u; context=c) do x
            membership_formula(x,u)
        end
    end
    expected = SetSemantics._make_exists_in(Sets,SetKind,
        SetSemantics._make_forall_in(b0,ObjectKind,MembershipFormula(x0,b1)))
    @test raw == expected # B2, independent hand-built IR
    @test is_closed(raw) && is_portable(raw)
    observations = Any[]
    outer = exists_in(Sets; kind=SetKind) do u, c
        family = set_family(I,u; context=c) do _
            empty_set(u)
        end
        push!(observations, family)
        # B3 post-repair: captured builder result is a session-local lexical
        # closure retaining the exact nominal surface, not immediate canonical IR.
        @test family isa SetSemantics._ScopedSetFamily
        @test family.ambient isa SetSemantics._SurfaceVariableTerm
        @test family.body.ambient isa SetSemantics._SurfaceVariableTerm
        @test !is_portable(family)
        p = ParameterTerm("3B0.B.p",ObjectKind)
        value = family_value(family,p; context=FormationContext(membership_formula(p,I)))
        # B4 post-repair: the family value defers instead of leaking the outer
        # nominal into premature canonical IR; it lowers in the owning traversal.
        @test value isa SetSemantics._ScopedFamilyValue
        @test !is_portable(value)
        @test_throws ArgumentError canonicalize(value)
        union = indexed_union(family)
        # B5 post-repair: the indexed union stays a deferred scoped recipe.
        @test union isa SetSemantics._ScopedIndexedSet
        @test !is_portable(union)
        # Public helper mixes canonical ambient b0 with active nominal u.
        attempt = observe_binder() do
            forall_in(u; context=c) do x, xc
                set_membership_formula(x,union; context=xc)
            end
        end
        push!(observations,attempt)
        # B6 post-repair: the boundary moved from an eager construction-time
        # ArgumentError to a session-local deferred formula that still rejects
        # at every canonical boundary (formation firewall preserved).
        @test attempt isa SetSemantics._SurfaceForAllInFormula
        @test !is_portable(attempt)
        @test_throws ArgumentError canonicalize(attempt)
        @test_throws ArgumentError semantic_digest(attempt)
        membership_formula(u,Sets)
    end
    @test is_closed(outer)
    # B7 desired target is well-formed independently of helpers.
    target = SetSemantics._make_exists_in(Sets,SetKind,
        SetSemantics._make_forall_in(b0,ObjectKind,
            SetSemantics._make_exists_in(I,ObjectKind,BottomFormula())))
    @test is_closed(target) && is_portable(target)
    # B7 post-repair: the previously broken public ladder now lowers to the
    # advertised target. Pre-forward-port this was @test_broken (the documented
    # SOURCE_DEFECT_REVIEW_REQUIRED case); the repaired builders complete it.
    public_target = observe_binder() do
        exists_in(Sets; kind=SetKind) do u, c
            family = set_family(I,u; context=c) do _; empty_set(u) end
            forall_in(u; context=c) do x, xc
                set_membership_formula(x,indexed_union(family); context=xc)
            end
        end
    end
    @test public_target == target
    @test is_closed(public_target) && is_portable(public_target)
    declared = forall_in(U) do x, xc
        family = set_family(I,U; context=xc) do _
            empty_set(U)
        end
        set_membership_formula(x,indexed_union(family); context=xc)
    end
    @test declared == SetSemantics._make_forall_in(U,ObjectKind,
        SetSemantics._make_exists_in(I,ObjectKind,BottomFormula())) # B8
    # Canonical local carrier without surface mixing: with no current evidence
    # for the index in the family domain, the repaired contract retains the
    # membership as a session-local deferred formula (stored requirement is not
    # current evidence) instead of erasing the source to Bottom. Traversal-
    # supplied context above (B8) still performs the reduction.
    canonical_family = FormalSetFamily(I,ObjectKind,b0,ObjectKind,
        empty_set(b1),SetSemantics._SET_CALCULUS_SEAL)
    canonical_member = set_membership_formula(x0,
        shift_bound_variables(indexed_union(canonical_family),1);
        context=FormationContext(MembershipFormula(x0,b1)))
    @test canonical_member isa SetSemantics._ScopedMembershipFormula
    @test !is_portable(canonical_member)
    @test_throws ArgumentError canonicalize(canonical_member)

    shadowed = forall_in(Sets; kind=SetKind,name=:same) do a, ca
        forall_in(Sets; kind=SetKind,name=:same,context=ca) do b, cb
            @test a != b
            forall_in(a; name=:same,context=cb) do x
                AndFormula(membership_formula(x,a),membership_formula(b,Sets))
            end
        end
    end
    @test shadowed == SetSemantics._make_forall_in(Sets,SetKind,
        SetSemantics._make_forall_in(Sets,SetKind,
            SetSemantics._make_forall_in(b1,ObjectKind,
                AndFormula(MembershipFormula(x0,BoundVariableTerm(2,SetKind)),
                    MembershipFormula(b1,Sets)))))
    wrong = SetSemantics._make_forall_in(Sets,SetKind,
        SetSemantics._make_forall_in(Sets,SetKind,
            SetSemantics._make_forall_in(b0,ObjectKind,
                AndFormula(MembershipFormula(x0,b1),MembershipFormula(b1,Sets)))))
    @test shadowed != wrong
    escaped = Ref{Any}()
    forall_in(I) do i
        escaped[] = i
        BottomFormula()
    end
    @test_throws ArgumentError canonicalize(membership_formula(escaped[],I))
    leaked_surface = forall_in(I) do _
        membership_formula(escaped[],I)
    end
    @test !is_portable(leaked_surface)
    @test_throws ArgumentError canonicalize(leaked_surface)
    other = DeclaredConstantTerm("3B0.B.foreign",SetKind)
    family = set_family(I,U) do _; empty_set(U) end
    p = ParameterTerm("3B0.B.p",ObjectKind)
    @test_throws ArgumentError family_value(family,p;
        context=FormationContext(membership_formula(p,other)))
    @test_throws ArgumentError set_membership_formula(p,indexed_union(family);
        context=FormationContext(membership_formula(p,other)))
    f = formal_total_map("3B0.B.f",I,Sets;result_kind=SetKind)
    fi = map_apply_term(f,p;context=FormationContext(membership_formula(p,I)))
    @test !SetSemantics._is_core_formation_domain(fi)
    @test_throws ArgumentError set_family(I,fi) do _; empty_set(U) end
    # Raw FormalTerm syntax carries no theory admission: wrong-theory checks
    # must occur at the admission layer, not be invented for this helper.
    @test length(declarations(TheorySnapshot())) == 0
end
