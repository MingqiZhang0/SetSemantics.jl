using Test, SetSemantics

@testset "V03-BIND-14 contextual reduction / source retention" begin
    Universe = DeclaredConstantTerm("bind14.owner.Universe", SetKind)
    D = DeclaredConstantTerm("bind14.owner.D", SetKind)
    S = DeclaredConstantTerm("bind14.owner.S", SetKind)
    T = DeclaredConstantTerm("bind14.owner.T", SetKind)
    U = DeclaredConstantTerm("bind14.owner.U", SetKind)
    p = ParameterTerm("bind14.owner.p", ObjectKind)
    q = ParameterTerm("bind14.owner.q", ObjectKind)

    # The valid ground identity path keeps the established canonical term.
    ground_context = FormationContext(membership_formula(p, D))
    @test map_apply_term(identity_map(D), p; context=ground_context) == p
    @test semantic_digest(map_apply_term(identity_map(D), p;
        context=ground_context)) == semantic_digest(p)
    @test_throws ArgumentError map_apply_term(identity_map(D), p)

    captured_app = Ref{Any}()
    saved_context = Ref{Any}()
    live_identity = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:x, context=a_context) do x, x_context
            app = map_apply_term(identity_map(A), x; context=x_context)
            captured_app[] = app
            saved_context[] = x_context
            set_membership_formula(app, empty_set(A); context=x_context)
        end
    end
    @test captured_app[] isa SetSemantics._ScopedMapApplication
    @test live_identity isa ForAllInFormula
    @test live_identity.body isa ForAllInFormula
    @test live_identity.body.body == BottomFormula()
    @test SetSemantics._has_contextual_source_dependencies(captured_app[])
    @test !is_portable(captured_app[])
    @test portability(captured_app[]) === SessionLocal
    @test_throws ArgumentError canonicalize(captured_app[]; context=saved_context[])
    expired_membership = set_membership_formula(captured_app[], empty_set(T))
    @test expired_membership isa SetSemantics._ScopedMembershipFormula
    @test_throws ArgumentError canonicalize(expired_membership;
        context=saved_context[])

    # A same-name or different-name binder cannot take ownership of old source.
    old_owner_same_name = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        context = extend_formation_context(a_context, membership_formula(p, A))
        app = map_apply_term(identity_map(A), p; context)
        captured_app[] = app
        saved_context[] = context
        BottomFormula()
    end
    old_app = captured_app[]
    same_name_foreign = forall_in(Universe; name=:A, kind=SetKind) do _, _
        set_membership_formula(old_app, empty_set(D))
    end
    different_name_foreign = forall_in(Universe; name=:B, kind=SetKind) do _, _
        set_membership_formula(old_app, empty_set(D))
    end
    @test old_owner_same_name isa ForAllInFormula
    @test_throws ArgumentError canonicalize(same_name_foreign;
        context=saved_context[])
    @test_throws ArgumentError canonicalize(different_name_foreign;
        context=saved_context[])

    # Full-target preimage retains the producer until actual source validation.
    captured_preimage = Ref{Any}()
    live_preimage = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:x, context=a_context) do x, x_context
            producer = identity_map(A)
            preimage = map_preimage_set(producer, A; context=x_context)
            captured_preimage[] = preimage
            set_membership_formula(x, preimage; context=x_context)
        end
    end
    @test captured_preimage[] isa SetSemantics._ScopedFullTargetPreimage
    @test live_preimage isa ForAllInFormula
    @test live_preimage.body isa ForAllInFormula
    @test live_preimage.body.body == SetSemantics._phase_g_top_formula()

    partial = formal_map("bind14.owner.partial", S, D, T)
    partial_full = map_preimage_set(partial, T)
    expected_full = ComprehensionSetTerm(D, ObjectKind,
        SetSemantics._phase_g_top_formula(), SetSemantics._SET_CALCULUS_SEAL)
    @test partial_full == expected_full
    @test SetSemantics._phase_f_ambient(partial_full) == D
    @test SetSemantics._phase_f_ambient(map_preimage_set(
        compose_maps(formal_total_map("bind14.owner.after", T, U),
            partial), U)) == D
    nonfull = map_preimage_set(partial, empty_set(T))
    @test nonfull isa ComprehensionSetTerm
    @test SetSemantics._phase_f_ambient(nonfull) == D
    @test nonfull.body == BottomFormula()
    changed_full_condition = SetSemantics._ScopedFullTargetPreimage(
        partial, empty_set(T))
    @test canonicalize(changed_full_condition) == nonfull
    bytes(node) = (io = IOBuffer(); SetSemantics._wformal(io, node); take!(io))
    @test bytes(partial_full) == bytes(expected_full)
    @test semantic_digest(partial_full) == semantic_digest(expected_full)

    # EmptySet membership reduces only after the complete source is checked.
    @test set_membership_formula(p, empty_set(D);
        context=ground_context) == BottomFormula()
    @test_throws ArgumentError set_membership_formula(p, empty_set(D))
    live_empty = forall_in(D; name=:x) do x, x_context
        set_membership_formula(x, empty_set(D); context=x_context)
    end
    @test live_empty isa ForAllInFormula
    @test live_empty.body == BottomFormula()

    # Open BV coordinates are source dependencies, with zero-based kinds.
    bv0 = BoundVariableTerm(0, ObjectKind)
    bv_context = FormationContext(membership_formula(bv0, D))
    open_app = map_apply_term(identity_map(D), bv0; context=bv_context)
    open_membership = set_membership_formula(bv0, empty_set(D);
        context=bv_context)
    @test open_app isa SetSemantics._ScopedMapApplication
    @test open_membership isa SetSemantics._ScopedMembershipFormula
    @test SetSemantics._open_bound_dependencies(open_app) ==
        ((:bound, 0, ObjectKind),)
    @test_throws ArgumentError canonicalize(open_app; context=bv_context)
    @test_throws ArgumentError canonicalize(open_membership; context=bv_context)

    bv_set = BoundVariableTerm(0, SetKind)
    open_preimage = map_preimage_set(
        formal_total_map("bind14.owner.open-preimage", bv_set, bv_set), bv_set)
    @test open_preimage isa SetSemantics._ScopedFullTargetPreimage
    @test SetSemantics._open_bound_dependencies(open_preimage) ==
        ((:bound, 0, SetKind),)
    @test_throws ArgumentError canonicalize(open_preimage;
        context=FormationContext(membership_formula(bv_set, Universe)))
    live_open_preimage = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:x, context=a_context) do x, x_context
            set_membership_formula(x, shift_bound_variables(open_preimage, 1);
                context=x_context)
        end
    end
    @test live_open_preimage isa ForAllInFormula
    @test live_open_preimage.body isa ForAllInFormula
    @test live_open_preimage.body.body == SetSemantics._phase_g_top_formula()

    live_bv_app = forall_in(D; name=:x) do _, x_context
        SetSemantics._ScopedMembershipFormula(
            map_apply_term(identity_map(D), BoundVariableTerm(0, ObjectKind);
                context=FormationContext(membership_formula(
                    BoundVariableTerm(0, ObjectKind), D))),
            empty_set(D), membership_formula(BoundVariableTerm(0, ObjectKind), D))
    end
    @test live_bv_app isa ForAllInFormula
    @test live_bv_app.body == BottomFormula()

    shifted_live_bv = shift_bound_variables(open_app, 1)
    nested_live_bv = forall_in(D; name=:x) do _, x_context
        forall_in(D; name=:y, context=x_context) do _, y_context
            set_membership_formula(shifted_live_bv, empty_set(D);
                context=y_context)
        end
    end
    @test nested_live_bv isa ForAllInFormula
    @test nested_live_bv.body isa ForAllInFormula
    @test nested_live_bv.body.body == BottomFormula()

    @test_throws ArgumentError forall_in(Universe; name=:A, kind=SetKind) do _, _
        wrong = BoundVariableTerm(0, ObjectKind)
        context = FormationContext(membership_formula(wrong, D))
        set_membership_formula(map_apply_term(identity_map(D), wrong; context),
            empty_set(D); context)
    end
    local_bv_source = comprehension_set(D) do x, x_context
        forall_in(D; context=x_context) do _, _
            membership_formula(x, D)
        end
    end
    @test local_bv_source isa ComprehensionSetTerm
    @test !SetSemantics._has_open_bound_dependencies(local_bv_source)

    # A family's own index binder is subtracted while an enclosing BV stays open.
    open_family = set_family(D, D) do _, _
        empty_set(BoundVariableTerm(1, SetKind))
    end
    open_family_union = indexed_union(open_family)
    @test open_family isa SetSemantics._ScopedSetFamily
    @test SetSemantics._open_bound_dependencies(open_family_union) ==
        ((:bound, 0, SetKind),)
    @test_throws ArgumentError canonicalize(open_family_union)

    # Image/range builders can carry live applications through nested binders.
    live_range = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:x, context=a_context) do x, x_context
            set_membership_formula(x, map_range_set(identity_map(A));
                context=x_context)
        end
    end
    @test live_range isa ForAllInFormula
    @test live_range.body isa ForAllInFormula
    @test live_range.body.body isa ExistsInFormula
    live_relation_range = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        relation = formal_relation("bind14.owner.live-relation", A, A)
        range = relation_range_set(relation; context=a_context)
        forall_in(A; name=:y, context=a_context) do y, y_context
            set_membership_formula(y, range; context=y_context)
        end
    end
    @test live_relation_range isa ForAllInFormula
    @test live_relation_range.body isa ForAllInFormula

    # Transformation and copying rebuild source, never certify it.
    transform_context = Ref{Any}()
    transform_app = Ref{Any}()
    transform_owner = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        context = extend_formation_context(a_context, membership_formula(p, A))
        transform_context[] = context
        transform_app[] = map_apply_term(identity_map(A), p; context)
        BottomFormula()
    end
    source = captured_app[]
    substituted_term = substitute_term(source, p, q)
    substituted_parameter = substitute_parameter(source, p, q)
    @test substituted_term isa SetSemantics._ScopedMapApplication
    @test substituted_parameter isa SetSemantics._ScopedMapApplication
    @test substituted_term.requirement.element == q
    @test substituted_parameter.requirement.element == q
    @test copy(source) == source
    @test deepcopy(source) == source
    @test (source,)[1] == source
    @test Dict(:source => source)[:source] == source
    shifted = shift_bound_variables(open_app, 1)
    @test shifted isa SetSemantics._ScopedMapApplication
    @test shifted.argument == BoundVariableTerm(1, ObjectKind)
    @test_throws ArgumentError canonicalize(shifted; context=bv_context)
    substituted_bound = substitute_bound(open_app, p)
    @test substituted_bound isa SetSemantics._ScopedMapApplication
    @test substituted_bound.argument == p
    @test substitute_term(captured_preimage[], p, q) isa
        SetSemantics._ScopedFullTargetPreimage
    @test substitute_term(open_membership, p, q) isa
        SetSemantics._ScopedMembershipFormula

    # The wrappers stay outside portable bytes, digest identity, and the kernel.
    for source_node in (open_app, captured_preimage[], open_membership)
        @test !is_portable(source_node)
        @test portability(source_node) === SessionLocal
        @test_throws ArgumentError SetSemantics._wformal(IOBuffer(), source_node)
        @test_throws ArgumentError semantic_digest(source_node)
        if source_node isa FormalTerm
            @test_throws ArgumentError SetSemantics._check_scoped_term(source_node, ())
        else
            @test_throws ArgumentError SetSemantics._check_scoped_formula(source_node, ())
        end
    end
    @test_throws ArgumentError SetSemantics._ScopedMapApplication(
        identity_map(D), p, membership_formula(p, T), ObjectKind)
    @test_throws ArgumentError SetSemantics._ScopedMapApplication(
        identity_map(D), p, membership_formula(q, D), ObjectKind)

    # A saved formation fact does not supply a missing nominal frame.
    @test_throws ArgumentError canonicalize(source; context=transform_context[])
    @test transform_app[] isa SetSemantics._ScopedMapApplication
    @test transform_owner isa ForAllInFormula

    @test_throws ArgumentError forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:x, context=a_context) do x, x_context
            app = map_apply_term(identity_map(A), x; context=x_context)
            substituted = substitute_term(app, x, p)
            set_membership_formula(substituted, empty_set(A); context=x_context)
        end
    end

    set_result = Ref{Any}()
    set_kind_map = forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:X, kind=SetKind, context=a_context) do X, x_context
            set_result[] = map_apply_term(identity_map(A; element_kind=SetKind),
                X; context=x_context)
            BottomFormula()
        end
    end
    @test set_kind_map isa ForAllInFormula
    @test set_result[] isa SetSemantics._ScopedMapApplication
    @test formal_kind(set_result[]) === SetKind
    @test_throws ArgumentError SetSemantics._require_formation_domain(set_result[])
end
