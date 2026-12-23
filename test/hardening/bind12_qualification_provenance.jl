using Test, SetSemantics

const B12 = SetSemantics
const B12_D = DeclaredConstantTerm("bind12.test.domain", SetKind)
const B12_I = DeclaredConstantTerm("bind12.test.index-domain", SetKind)
const B12_E = DeclaredConstantTerm("bind12.test.other-domain", SetKind)

@testset "V03-BIND-12 transformed membership requirement stays deferred" begin
    replacement = ParameterTerm("bind12.test.unqualified", ObjectKind)
    required = membership_formula(replacement, B12_D)
    saved = Ref{Any}()
    captured = Ref{Any}()
    source_facts = Ref{Any}()

    forall_in(B12_D; name=:a) do a, context
        captured[] = a
        source_facts[] = context.facts
        saved[] = set_membership_formula(a, empty_set(B12_D); context)
        @test membership_formula(a, B12_D) in context.facts
        BottomFormula()
    end

    @test saved[] isa B12._ScopedMembershipFormula
    @test length(B12._recipe_captures(saved[])) == 1
    @test !(required in source_facts[])
    @test fieldnames(typeof(replacement)) == (:semantic_id, :kind)
    @test_throws ArgumentError set_membership_formula(replacement, empty_set(B12_D))

    transformed = substitute_term(saved[], captured[], replacement)
    @test transformed isa B12._ScopedMembershipFormula
    if transformed isa B12._ScopedMembershipFormula
        @test isempty(B12._recipe_captures(transformed))
        @test transformed.qualification == required
    else
        # Keep mutation failures as ordinary assertion failures: the mutant
        # intentionally publishes a different canonical result here.
        @test false
    end
    @test B12._normalize_scoped_recipe(transformed) isa B12._ScopedMembershipFormula
    @test !is_portable(transformed)
    @test_throws ArgumentError canonicalize(transformed)
    @test_throws ArgumentError semantic_digest(transformed)
    @test canonicalize(transformed; context=FormationContext(required)) == BottomFormula()

    active = forall_in(B12_D; name=:replacement) do p, context
        result = substitute_term(saved[], captured[], p)
        @test length(B12._recipe_captures(result)) == 1
        result
    end
    @test active isa ForAllInFormula
    @test active.body == BottomFormula()
    @test is_portable(active)

    map = formal_total_map("bind12.test.map", B12_E, B12_D)
    q = ParameterTerm("bind12.test.map-argument", ObjectKind)
    map_q = apply_term(map, q;
        context=FormationContext(membership_formula(q, B12_E)))
    # BIND-13 contract correction: construction context installs no permanent
    # structural authority. Substitution is syntax; resupply the leaf premise.
    @test isempty(B12.formation_context(map_q).facts)
    structural = substitute_term(saved[], captured[], map_q)
    @test structural isa B12._ScopedMembershipFormula
    @test !is_portable(structural)
    @test_throws ArgumentError canonicalize(structural)
    @test canonicalize(structural;
        context=FormationContext(membership_formula(q, B12_E))) == BottomFormula()

    wrong_context = FormationContext(membership_formula(replacement, B12_E))
    @test_throws ArgumentError canonicalize(transformed; context=wrong_context)

    foreign = Ref{Any}()
    wrong_domain = try
        forall_in(B12_E; name=:a) do p, context
            foreign[] = p
            @test p.identity !== captured[].identity
            @test_throws ArgumentError set_membership_formula(p, empty_set(B12_D);
                context)
            substitute_term(saved[], captured[], p)
        end
    catch error
        error
    end
    @test wrong_domain isa ArgumentError
    @test_throws ArgumentError substitute_term(saved[], captured[],
        ParameterTerm("bind12.test.wrong-kind", SetKind))
end

@testset "V03-BIND-12 family index requirement stays deferred" begin
    replacement = ParameterTerm("bind12.test.unqualified-index", ObjectKind)
    required = membership_formula(replacement, B12_I)
    family = set_family(B12_I, B12_D) do _, _
        empty_set(B12_D)
    end
    saved = Ref{Any}()
    captured = Ref{Any}()
    source_facts = Ref{Any}()

    forall_in(B12_I; name=:i) do i, context
        captured[] = i
        source_facts[] = context.facts
        saved[] = family_value(family, i; context)
        @test membership_formula(i, B12_I) in context.facts
        BottomFormula()
    end

    @test saved[] isa B12._ScopedFamilyValue
    @test length(B12._recipe_captures(saved[])) == 1
    @test !(required in source_facts[])
    @test_throws ArgumentError family_value(family, replacement)

    transformed = substitute_term(saved[], captured[], replacement)
    @test transformed isa B12._ScopedFamilyValue
    @test isempty(B12._recipe_captures(transformed))
    @test !is_portable(transformed)
    @test_throws ArgumentError canonicalize(transformed)
    @test canonicalize(transformed; context=FormationContext(required)) ==
        empty_set(B12_D)
    @test family_value(family, replacement; context=FormationContext(required)) ==
        empty_set(B12_D)

    active_family = set_family(B12_I, B12_I) do _, _
        empty_set(B12_I)
    end
    active_saved = Ref{Any}()
    active_capture = Ref{Any}()
    forall_in(B12_I) do i, context
        active_capture[] = i
        active_saved[] = family_value(active_family, i; context)
        BottomFormula()
    end
    active = forall_in(B12_I) do i, context
        value = substitute_term(active_saved[], active_capture[], i)
        set_membership_formula(i, value; context)
    end
    @test active isa ForAllInFormula
    @test active.body == BottomFormula()
    @test is_portable(active)

    map = formal_total_map("bind12.test.index-map", B12_E, B12_I)
    q = ParameterTerm("bind12.test.index-map-argument", ObjectKind)
    map_q = apply_term(map, q;
        context=FormationContext(membership_formula(q, B12_E)))
    structural = substitute_term(saved[], captured[], map_q)
    # BIND-13: constant bodies cannot erase an unqualified structural index.
    @test structural isa B12._ScopedFamilyValue
    @test_throws ArgumentError canonicalize(structural)
    @test canonicalize(structural;
        context=FormationContext(membership_formula(q, B12_E))) == empty_set(B12_D)

    wrong_domain = try
        forall_in(B12_E; name=:i) do p, _
            substitute_term(saved[], captured[], p)
        end
    catch error
        error
    end
    @test wrong_domain isa ArgumentError
end
