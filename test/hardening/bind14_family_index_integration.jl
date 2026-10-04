using Test, SetSemantics

const IV02101_D = ParameterTerm("iv02101.owner.D", SetKind)
const IV02101_E = ParameterTerm("iv02101.owner.E", SetKind)
const IV02101_C = ParameterTerm("iv02101.owner.C", SetKind)
const IV02101_U = ParameterTerm("iv02101.owner.U", SetKind)
const IV02101_WRONG = ParameterTerm("iv02101.owner.Wrong", SetKind)
const IV02101_POINT = ParameterTerm("iv02101.owner.p", ObjectKind)
const IV02101_INDEX_MAP = formal_total_map(
    "iv02101.owner.index-map", IV02101_E, IV02101_D)
const IV02101_OUTER_MAP = formal_total_map(
    "iv02101.owner.outer-map", IV02101_D, IV02101_C)
const IV02101_FAMILY = set_family(IV02101_D, IV02101_U;
        index_kind=ObjectKind, element_kind=ObjectKind) do _, _
    empty_set(IV02101_U)
end
const IV02101_NESTED_FAMILY = set_family(IV02101_C, IV02101_U;
        index_kind=ObjectKind, element_kind=ObjectKind) do _, _
    empty_set(IV02101_U)
end

function _iv02101_attempt(thunk::Function)
    try
        return thunk()
    catch error
        return error
    end
end

function _iv02101_structural_family_domain(facts::FormationContext;
        family=IV02101_FAMILY, index_map=IV02101_INDEX_MAP,
        point=IV02101_POINT)
    return forall_in(IV02101_E; kind=ObjectKind, context=facts) do index, current
        application = map_apply_term(index_map, index; context=current)
        retained_value = family_value(family, application; context=current)
        transformed = substitute_term(retained_value, index, point)
        forall_in(transformed; kind=ObjectKind, context=current) do _, _
            BottomFormula()
        end
    end
end

function _iv02101_nested_family_domain(facts::FormationContext)
    return forall_in(IV02101_E; kind=ObjectKind, context=facts) do index, current
        inner = map_apply_term(IV02101_INDEX_MAP, index; context=current)
        outer = map_apply_term(IV02101_OUTER_MAP, inner; context=current)
        retained_value = family_value(IV02101_NESTED_FAMILY, outer;
            context=current)
        transformed = substitute_term(retained_value, index, IV02101_POINT)
        forall_in(transformed; kind=ObjectKind, context=current) do _, _
            BottomFormula()
        end
    end
end

function _iv02101_live_family_formula(captured)
    parent = FormationContext(membership_formula(IV02101_POINT, IV02101_U))
    return forall_in(IV02101_E; kind=ObjectKind, context=parent) do index, current
        application = map_apply_term(IV02101_INDEX_MAP, index; context=current)
        value = family_value(IV02101_FAMILY, application; context=current)
        captured[] = value
        set_membership_formula(IV02101_POINT, value; context=current)
    end
end

function _iv02101_scoped_family_formula(captured)
    parent = FormationContext(membership_formula(IV02101_POINT, IV02101_E))
    return forall_in(IV02101_E; kind=ObjectKind, context=parent) do index, current
        dependent_family = set_family(IV02101_D, IV02101_E;
                index_kind=ObjectKind, element_kind=ObjectKind) do _, _
            singleton_set(IV02101_E, index; context=current)
        end
        application = map_apply_term(IV02101_INDEX_MAP, index; context=current)
        value = family_value(dependent_family, application; context=current)
        captured[] = value
        set_membership_formula(index, value; context=current)
    end
end

function _iv02101_expired_family_value()
    source = Ref{Any}(nothing)
    saved_context = Ref{Any}(nothing)
    enclosing = forall_in(IV02101_E; name=:iv02101_expired,
            kind=ObjectKind) do index, current
        application = map_apply_term(IV02101_INDEX_MAP, index; context=current)
        source[] = family_value(IV02101_FAMILY, application; context=current)
        saved_context[] = current
        BottomFormula()
    end
    return (source=source[], saved_context=saved_context[], enclosing=enclosing)
end

function _iv02101_foreign_formula(source, name::Symbol)
    parent = FormationContext(membership_formula(IV02101_POINT, IV02101_U))
    return forall_in(IV02101_E; name, kind=ObjectKind, context=parent) do _, current
        set_membership_formula(IV02101_POINT, source; context=current)
    end
end

@testset "IV-021-01 deferred structural family index" begin
    wrong = FormationContext(membership_formula(IV02101_POINT, IV02101_WRONG))
    exact = FormationContext(membership_formula(IV02101_POINT, IV02101_E))

    @test_throws ArgumentError _iv02101_structural_family_domain(wrong)

    valid = _iv02101_attempt(() -> _iv02101_structural_family_domain(exact))
    @test !(valid isa Exception)
    if !(valid isa Exception)
        @test valid isa FormalFormula
        @test is_portable(valid)
    end

    direct = _iv02101_attempt(() -> forall_in(IV02101_E;
            kind=ObjectKind) do index, _
        MembershipFormula(map_apply_term(IV02101_INDEX_MAP, index), IV02101_D)
    end)
    @test !(direct isa Exception)
    if !(direct isa Exception)
        @test direct isa FormalFormula
        @test is_portable(direct)
    end
end

@testset "IV-021-01 current structural evidence is rederived" begin
    @test_throws ArgumentError _iv02101_structural_family_domain(
        FormationContext())
    wrong = FormationContext(membership_formula(IV02101_POINT, IV02101_WRONG))
    @test_throws ArgumentError _iv02101_structural_family_domain(wrong)

    point_context = FormationContext(
        membership_formula(IV02101_POINT, IV02101_E))
    outer_application = map_apply_term(IV02101_INDEX_MAP, IV02101_POINT;
        context=point_context)
    outer_only_result = FormationContext(
        membership_formula(outer_application, IV02101_D))
    @test_throws ArgumentError _iv02101_structural_family_domain(
        outer_only_result)

    exact = FormationContext(membership_formula(IV02101_POINT, IV02101_E))
    nested = _iv02101_attempt(() -> _iv02101_nested_family_domain(exact))
    @test !(nested isa Exception)
    if !(nested isa Exception)
        @test nested isa FormalFormula
        @test is_portable(nested)
    end
    @test_throws ArgumentError _iv02101_nested_family_domain(
        FormationContext(membership_formula(IV02101_POINT, IV02101_WRONG)))
end

@testset "IV-021-01 family values lower in the owning traversal" begin
    captured = Ref{Any}(nothing)
    live = _iv02101_attempt(() -> _iv02101_live_family_formula(captured))
    @test !(live isa Exception)
    if !(live isa Exception)
        @test captured[] isa FormalTerm
        @test !is_portable(captured[])
        @test live isa FormalFormula
        @test is_portable(live)
    end

    scoped_capture = Ref{Any}(nothing)
    scoped = _iv02101_attempt(() -> _iv02101_scoped_family_formula(scoped_capture))
    @test !(scoped isa Exception)
    if !(scoped isa Exception)
        @test scoped_capture[] isa FormalTerm
        @test !is_portable(scoped_capture[])
        @test scoped isa FormalFormula
        @test is_portable(scoped)
    end
end

@testset "IV-021-01 retention does not certify or restore lexical ownership" begin
    escaped = _iv02101_attempt(_iv02101_expired_family_value)
    @test !(escaped isa Exception)
    if !(escaped isa Exception)
        source = escaped.source
        saved = escaped.saved_context
        @test source isa FormalTerm
        @test !is_portable(source)
        @test_throws ArgumentError canonicalize(source)
        @test_throws ArgumentError canonicalize(source; context=saved)
        @test_throws ArgumentError semantic_digest(source)

        shallow = copy(source)
        deep = deepcopy(source)
        @test !is_portable(shallow)
        @test !is_portable(deep)
        @test_throws ArgumentError canonicalize(shallow; context=saved)
        @test_throws ArgumentError canonicalize(deep; context=saved)

        embedded = _iv02101_attempt(() -> set_membership_formula(
            IV02101_POINT, source;
            context=extend_formation_context(saved,
                membership_formula(IV02101_POINT, IV02101_U))))
        @test !(embedded isa Exception)
        if !(embedded isa Exception)
            @test !is_portable(embedded)
            @test_throws ArgumentError canonicalize(embedded; context=saved)
            @test_throws ArgumentError semantic_digest(embedded)
            @test_throws ArgumentError declare_conjecture(TheorySnapshot(),
                "iv02101.unresolved-family", "unresolved family value", embedded)
        end

        for name in (:iv02101_expired, :iv02101_foreign)
            foreign = _iv02101_attempt(() ->
                _iv02101_foreign_formula(source, name))
            @test !(foreign isa Exception)
            if !(foreign isa Exception)
                @test_throws ArgumentError canonicalize(foreign)
            end
        end
    end
end

@testset "IV-021-01 deferred BV and kind boundaries" begin
    open_application = _iv02101_attempt(() -> map_apply_term(
        IV02101_INDEX_MAP, BoundVariableTerm(0, ObjectKind)))
    @test !(open_application isa Exception)
    if !(open_application isa Exception)
        @test !is_portable(open_application)
        open_value = _iv02101_attempt(() -> family_value(
            IV02101_FAMILY, open_application))
        @test !(open_value isa Exception)
        if !(open_value isa Exception)
            @test formal_kind(open_value) === SetKind
            @test !is_portable(open_value)
            @test_throws ArgumentError canonicalize(open_value)
            @test_throws ArgumentError semantic_digest(open_value)
        end
    end

    @test_throws ArgumentError map_apply_term(IV02101_INDEX_MAP,
        BoundVariableTerm(0, SetKind))

    wrong_kind_family = set_family(IV02101_D, IV02101_U;
            index_kind=SetKind, element_kind=ObjectKind) do _, _
        empty_set(IV02101_U)
    end
    point_context = FormationContext(
        membership_formula(IV02101_POINT, IV02101_E))
    application = map_apply_term(IV02101_INDEX_MAP, IV02101_POINT;
        context=point_context)
    @test_throws ArgumentError family_value(wrong_kind_family, application;
        context=point_context)
end

@testset "IV-021-01 ground family value compatibility" begin
    point = ParameterTerm("iv02101.compat.pD", ObjectKind)
    context = FormationContext(membership_formula(point, IV02101_D))
    value = family_value(IV02101_FAMILY, point; context)
    expected = empty_set(IV02101_U)
    @test value == expected
    @test is_portable(value)
    @test semantic_digest(value) == semantic_digest(expected)
end