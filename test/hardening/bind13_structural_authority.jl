using Test, SetSemantics

@testset "BIND-13 contextual map and pair derivation" begin
    D = DeclaredConstantTerm("bind13.owner.D", SetKind)
    T = DeclaredConstantTerm("bind13.owner.T", SetKind)
    U = DeclaredConstantTerm("bind13.owner.U", SetKind)
    p = ParameterTerm("bind13.owner.p", ObjectKind)
    q = ParameterTerm("bind13.owner.q", ObjectKind)
    f = formal_total_map("bind13.owner.f", D, T)
    g = formal_total_map("bind13.owner.g", T, U)
    ctx = FormationContext(membership_formula(p, D), membership_formula(q, T))
    app = apply_term(f, p; context=ctx)
    product = product_set(T, T)
    pair = pair_term(product, app, q; context=ctx)
    # The oracle is leaf premises, independent of structural provider output.
    @test isempty(formation_context(app).facts)
    @test isempty(formation_context(pair).facts)
    for (term, target) in ((app, T), (pair, product))
        @test_throws ArgumentError canonicalize(term)
        @test_throws ArgumentError set_membership_formula(term, empty_set(target))
        @test set_membership_formula(term, empty_set(target); context=ctx) == BottomFormula()
        @test_throws ArgumentError set_membership_formula(term, empty_set(target);
            context=FormationContext(membership_formula(term, target)))
        @test set_membership_formula(term, empty_set(target); context=ctx) == BottomFormula()
    end
    @test_throws ArgumentError apply_term(g, app)
    nested = apply_term(g, app; context=ctx)
    @test set_membership_formula(nested, empty_set(U); context=ctx) == BottomFormula()
    @test_throws ArgumentError set_membership_formula(nested, empty_set(U))
    @test_throws ArgumentError pair_term(product, app, q;
        context=FormationContext(membership_formula(q, T)))
    @test_throws ArgumentError pair_term(product, q, app;
        context=FormationContext(membership_formula(q, T)))
    @test_throws ArgumentError set_membership_formula(app, empty_set(T);
        context=FormationContext(membership_formula(p, U)))
    deep = p
    endomap = formal_total_map("bind13.owner.endo", D, D)
    for _ in 1:16
        deep = apply_term(endomap, deep; context=ctx)
    end
    @test set_membership_formula(deep, empty_set(D); context=ctx) == BottomFormula()
    @test_throws ArgumentError set_membership_formula(deep, empty_set(D))

    family = set_family(T, U) do _, _
        empty_set(U)
    end
    @test family_value(family, app; context=ctx) == empty_set(U)
    @test_throws ArgumentError family_value(family, app)
    @test_throws ArgumentError singleton_set(T, app)
    @test singleton_set(T, app; context=ctx) isa SingletonSetTerm
    @test_throws ArgumentError finite_set(T, q, app;
        context=FormationContext(membership_formula(q, T)))
    @test finite_set(T, q, app; context=ctx) isa FiniteSetTerm
    @test_throws ArgumentError map_apply_term(identity_map(T), app)
    @test map_apply_term(identity_map(T), app; context=ctx) == app
    relation = formal_relation("bind13.owner.relation", T, T)
    @test_throws ArgumentError relation_holds_formula(relation, app, q;
        context=FormationContext(membership_formula(q, T)))
    @test relation_holds_formula(relation, app, q; context=ctx) isa RelationFormula
    @test_throws ArgumentError map_fiber_set(g, app)
    @test map_fiber_set(g, nested; context=ctx) isa FormalTerm
    for term in (app, pair, nested)
        io = IOBuffer()
        SetSemantics._wformal(io, term)
        bytes = take!(io)
        decoded = SetSemantics._rformal(SetSemantics._reader(bytes, ReplayLimits()))
        @test decoded == term
        @test hash(decoded) == hash(term)
        @test semantic_digest(decoded) == semantic_digest(term)
        for stored in (decoded, deepcopy(term), Ref(term)[], (term,)[1],
                [term][1], Dict(:term => term)[:term], (term=term,).term)
            target = term isa PairTerm ? product : term == nested ? U : T
            @test_throws ArgumentError set_membership_formula(stored, empty_set(target))
            @test set_membership_formula(stored, empty_set(target); context=ctx) == BottomFormula()
        end
    end
    stale = substitute_term(app, p, q)
    @test_throws ArgumentError set_membership_formula(stale, empty_set(T); context=ctx)
    @test set_membership_formula(stale, empty_set(T);
        context=FormationContext(membership_formula(q, D))) == BottomFormula()
    bv = BoundVariableTerm(0, ObjectKind)
    bvctx = FormationContext(membership_formula(bv, D))
    bvapp = apply_term(f, bv; context=bvctx)
    shifted = shift_bound_variables(bvapp, 1)
    @test_throws ArgumentError set_membership_formula(shifted, empty_set(T); context=bvctx)
    shifted_context = FormationContext(
        shift_bound_variables(membership_formula(bv, D), 1))
    shifted_membership = set_membership_formula(shifted, empty_set(T);
        context=shifted_context)
    @test shifted_membership isa SetSemantics._ScopedMembershipFormula
    @test_throws ArgumentError canonicalize(shifted_membership;
        context=shifted_context)
    active = forall_in(D) do x, xctx
        set_membership_formula(apply_term(f, x; context=xctx), empty_set(T); context=xctx)
    end
    @test active.body == BottomFormula()

    # Existing enumerator hypotheses can establish a leaf, never a stale outer
    # representative's prerequisites. This route uses no proof-to-formation lift.
    endoapp = apply_term(endomap, p; context=ctx)
    leafenum = finite_set(D, p, endoapp; context=ctx)
    @test finite_presentation_formula(D, leafenum) isa AndFormula
    staleenum = finite_set(T, app; context=ctx)
    @test_throws ArgumentError finite_presentation_formula(T, staleenum)
    @test_throws ArgumentError finite_presentation_formula(empty_set(T), staleenum)
    @test_throws ArgumentError certify_structural_finite_set(TheorySnapshot(), staleenum)
end
