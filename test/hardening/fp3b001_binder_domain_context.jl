using Test, SetSemantics
const FP = SetSemantics

# FP-3B0-01 binder-domain context-cycle owner (v0.3 ADR-0025; forward-ported
# from v0.2.2 ADR-0024 after independent verification 942d60c and sealed
# v0.2.2 release).
# A binder-local membership fact must be built from the validated (lowered)
# domain, shifted one binder level — never from the stale source domain.
# Mutants that restore the stale source re-enter the context cycle and crash
# with StackOverflowError; every potentially crashing construction is routed
# through _fp_observe so a mutant dies as an ordinary assertion failure.

_fp_observe(thunk::Function) = try
    thunk()
catch error
    error isa StackOverflowError ? :context_cycle : error
end

const FP_L = DeclaredConstantTerm("fp3b001.owner.L", SetKind)
const FP_SETS = DeclaredConstantTerm("fp3b001.owner.Sets", SetKind)
const FP_J = formal_total_map("fp3b001.owner.J", FP_L, FP_SETS;
    result_kind=SetKind)
const FP_F1 = formal_total_map("fp3b001.owner.f1", FP_L, FP_SETS;
    result_kind=ObjectKind)
const FP_G1 = formal_total_map("fp3b001.owner.g1", FP_SETS, FP_SETS;
    result_kind=SetKind)
# Verification-derived BV fixtures (independent verification 942d60c, result
# R2): probe maps whose domains are open bound variables. FP_HC/FP_HF require
# the shifted validated local fact (BV1); the _WRONG variants require the
# unshifted stale-source position (BV0) and must be rejected.
const FP_HC = formal_total_map("fp3b001.owner.hc",
    BoundVariableTerm(1, SetKind), FP_L; argument_kind=SetKind)
const FP_HC_WRONG = formal_total_map("fp3b001.owner.hc_wrong",
    BoundVariableTerm(0, SetKind), FP_L; argument_kind=SetKind)
const FP_HF = formal_total_map("fp3b001.owner.hf",
    BoundVariableTerm(1, SetKind), FP_SETS;
    argument_kind=SetKind, result_kind=SetKind)
const FP_HF_WRONG = formal_total_map("fp3b001.owner.hf_wrong",
    BoundVariableTerm(0, SetKind), FP_SETS;
    argument_kind=SetKind, result_kind=SetKind)

@testset "FP-3B0-01 nested forall over deferred map domain" begin
    l = ParameterTerm("fp3b001.owner.l", ObjectKind)
    ctx = FormationContext(membership_formula(l, FP_L))
    Jl = map_apply_term(FP_J, l; context=ctx)
    bv = BoundVariableTerm(0, ObjectKind)

    nested = _fp_observe(() -> forall_in(FP_L; name=:same) do index, c
        value = map_apply_term(FP_J, index; context=c)
        forall_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)
    @test nested !== :context_cycle
    @test nested isa ForAllInFormula
    if nested isa ForAllInFormula
        @test nested.domain == FP_L
        lowered = substitute_bound(nested.body, l)
        @test lowered isa ForAllInFormula
        @test lowered.domain == Jl
        @test lowered.body.element == bv
        @test lowered.body.set == Jl
        @test is_closed(nested) && is_portable(nested)
        @test canonicalize(nested) == nested
    end
end

@testset "FP-3B0-01 nested exists over deferred map domain" begin
    l = ParameterTerm("fp3b001.owner.l", ObjectKind)
    ctx = FormationContext(membership_formula(l, FP_L))
    Jl = map_apply_term(FP_J, l; context=ctx)
    bv = BoundVariableTerm(0, ObjectKind)

    nested = _fp_observe(() -> forall_in(FP_L; name=:same) do index, c
        value = map_apply_term(FP_J, index; context=c)
        exists_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)
    @test nested !== :context_cycle
    @test nested isa ForAllInFormula
    if nested isa ForAllInFormula
        lowered = substitute_bound(nested.body, l)
        @test lowered isa ExistsInFormula
        @test lowered.domain == Jl
        @test lowered.body.element == bv
        @test lowered.body.set == Jl
        @test is_closed(nested) && is_portable(nested)
        @test canonicalize(nested) == nested
    end
end

@testset "FP-3B0-01 deferred comprehension as binder domain" begin
    nested = _fp_observe(() -> forall_in(FP_L; name=:a) do x, c
        comp = comprehension_set(FP_SETS; context=c) do s, sc
            membership_formula(map_apply_term(FP_F1, x; context=sc), FP_SETS)
        end
        @test comp isa FP._ScopedComprehension
        forall_in(comp; name=:b, context=c) do i
            membership_formula(i, comp)
        end
    end)
    @test nested !== :context_cycle
    @test nested isa ForAllInFormula
    if nested isa ForAllInFormula
        @test nested.body.domain isa ComprehensionSetTerm
        @test is_closed(nested) && is_portable(nested)
        @test canonicalize(nested) == nested
    end
end

@testset "FP-3B0-01 set family over deferred recipe index set" begin
    nested = _fp_observe(() -> forall_in(FP_SETS; kind=SetKind, name=:s) do s, c
        comp = comprehension_set(FP_SETS; context=c) do x, xc
            membership_formula(x, s)
        end
        @test comp isa FP._ScopedComprehension
        family = set_family(comp, FP_SETS; context=c) do i, ic
            empty_set(FP_SETS)
        end
        @test family isa FP._ScopedSetFamily
        forall_in(indexed_union(family); context=c) do y, yc
            membership_formula(y, FP_SETS)
        end
    end)
    @test nested !== :context_cycle
    @test nested isa ForAllInFormula
    if nested isa ForAllInFormula
        inner = nested.body
        @test inner.domain isa IndexedUnionSetTerm
        @test inner.domain.family isa FormalSetFamily
        @test inner.domain.family.index_set isa ComprehensionSetTerm
        @test is_closed(nested) && is_portable(nested)
        @test canonicalize(nested) == nested
    end
end

@testset "FP-3B0-01 comprehension BV ambient uses shifted validated domain" begin
    # Verification-derived row (independent result R2
    # LEGAL_DISTINGUISHING_INPUT_FOUND): a comprehension whose ambient carries
    # open bound variables separates the shifted validated local fact e ∈ BV1
    # from the stale-source fact e ∈ BV0 on legal public reachable inputs.
    # Nominal-only ambients cannot distinguish the two constructions.
    comp_with = probe_map -> comprehension_set(BoundVariableTerm(0, SetKind);
            name=:e, element_kind=SetKind) do e, ec
        membership_formula(map_apply_term(probe_map, e; context=ec), FP_L)
    end
    positive = _fp_observe(() -> forall_in(FP_SETS; kind=SetKind, name=:a) do A, c
        comp = comp_with(FP_HC)
        @test comp isa FP._ScopedComprehension
        forall_in(comp; kind=SetKind, name=:y, context=c) do y
            membership_formula(A, FP_SETS)
        end
    end)
    @test positive !== :context_cycle
    @test positive isa ForAllInFormula
    if positive isa ForAllInFormula
        inner = positive.body
        @test inner isa ForAllInFormula
        @test inner.domain isa ComprehensionSetTerm
        if inner.domain isa ComprehensionSetTerm
            @test inner.domain.ambient == BoundVariableTerm(0, SetKind)
            application = inner.domain.body.element
            @test application isa MapApplicationTerm
            if application isa MapApplicationTerm
                # The recorded qualification is the shifted validated local
                # fact e ∈ BV1; the stale-source e ∈ BV0 is absent.
                @test application.qualification ==
                    membership_formula(BoundVariableTerm(0, SetKind),
                        BoundVariableTerm(1, SetKind))
                @test application.qualification !=
                    membership_formula(BoundVariableTerm(0, SetKind),
                        BoundVariableTerm(0, SetKind))
            end
        end
        @test is_closed(positive) && is_portable(positive)
        @test canonicalize(positive) == positive
    end
    # Wrong-direction control: a body requiring the stale-source fact e ∈ BV0
    # must be rejected — the shifted validated domain grants no such fact.
    wrong_direction = _fp_observe(() -> forall_in(FP_SETS; kind=SetKind, name=:a) do A, c
        comp = comp_with(FP_HC_WRONG)
        forall_in(comp; kind=SetKind, name=:y, context=c) do y
            membership_formula(A, FP_SETS)
        end
    end)
    @test wrong_direction !== :context_cycle
    @test wrong_direction isa Exception
end

@testset "FP-3B0-01 family BV index ambient uses shifted validated domain" begin
    # Verification-derived row (independent result R2): a family whose index
    # set is a comprehension with an open-BV ambient separates the shifted
    # validated local fact i ∈ BV1 from the stale-source i ∈ BV0 on legal
    # public reachable inputs.
    comp_bv = comprehension_set(BoundVariableTerm(0, SetKind); name=:e,
        element_kind=SetKind) do e
        membership_formula(e, BoundVariableTerm(0, SetKind))
    end
    @test comp_bv isa FP._ScopedComprehension
    family_with = probe_map -> _fp_observe(() -> forall_in(FP_SETS;
            kind=SetKind, name=:a) do A, c
        family = set_family(comp_bv, FP_SETS; name=:i, index_kind=SetKind,
            element_kind=SetKind, context=c) do i, ic
            map_apply_term(probe_map, i; context=ic)
        end
        @test family isa FP._ScopedSetFamily
        forall_in(indexed_union(family); kind=SetKind, name=:y, context=c) do y
            membership_formula(A, FP_SETS)
        end
    end)
    positive = family_with(FP_HF)
    @test positive !== :context_cycle
    @test positive isa ForAllInFormula
    if positive isa ForAllInFormula
        inner = positive.body
        @test inner.domain isa IndexedUnionSetTerm
        if inner.domain isa IndexedUnionSetTerm
            @test inner.domain.family isa FormalSetFamily
            @test inner.domain.family.index_set isa ComprehensionSetTerm
            if inner.domain.family.index_set isa ComprehensionSetTerm
                @test inner.domain.family.index_set.ambient ==
                    BoundVariableTerm(0, SetKind)
            end
            application = inner.domain.family.body
            @test application isa MapApplicationTerm
            if application isa MapApplicationTerm
                # The recorded qualification is the shifted validated local
                # fact i ∈ BV1; the stale-source i ∈ BV0 is absent.
                @test application.qualification ==
                    membership_formula(BoundVariableTerm(0, SetKind),
                        BoundVariableTerm(1, SetKind))
                @test application.qualification !=
                    membership_formula(BoundVariableTerm(0, SetKind),
                        BoundVariableTerm(0, SetKind))
            end
        end
        @test is_closed(positive) && is_portable(positive)
        @test canonicalize(positive) == positive
    end
    # Wrong-direction control: a body requiring the stale-source fact i ∈ BV0
    # must be rejected.
    wrong_direction = family_with(FP_HF_WRONG)
    @test wrong_direction !== :context_cycle
    @test wrong_direction isa Exception
end

@testset "FP-3B0-01 expired source stays rejected" begin
    expired = Ref{Any}(nothing)
    saved_context = Ref{Any}(nothing)
    forall_in(FP_L; name=:fp_expired) do index, c
        expired[] = map_apply_term(FP_J, index; context=c)
        saved_context[] = c
        membership_formula(index, FP_L)
    end
    source = expired[]
    @test source isa FP._ScopedMapApplication
    @test !is_portable(source)
    @test_throws ArgumentError canonicalize(source)
    @test_throws ArgumentError canonicalize(source; context=saved_context[])
    @test_throws ArgumentError semantic_digest(source)

    shallow = copy(source)
    deep = deepcopy(source)
    @test_throws ArgumentError canonicalize(shallow)
    @test_throws ArgumentError canonicalize(deep)
    @test_throws ArgumentError canonicalize(deep; context=saved_context[])

    boxed = [source]
    late = forall_in(boxed[1]; name=:q) do i
        membership_formula(i, boxed[1])
    end
    @test late isa FP._SurfaceForAllInFormula
    @test_throws ArgumentError canonicalize(late)
    @test_throws ArgumentError canonicalize(late; context=saved_context[])

    constant_body = forall_in(boxed[1]; name=:q) do i
        BottomFormula()
    end
    @test constant_body isa FP._SurfaceForAllInFormula
    @test_throws ArgumentError canonicalize(constant_body)
end

@testset "FP-3B0-01 foreign binder ownership unchanged" begin
    foreign_var = Ref{Any}(nothing)
    expired_source = Ref{Any}(nothing)
    saved_context = Ref{Any}(nothing)
    forall_in(FP_L; name=:same) do x, c
        foreign_var[] = x
        expired_source[] = map_apply_term(FP_J, x; context=c)
        saved_context[] = c
        membership_formula(x, FP_L)
    end
    for name in (:same, :different)
        foreign = forall_in(FP_L; name) do y, c
            membership_formula(foreign_var[], FP_L)
        end
        @test foreign isa FP._SurfaceForAllInFormula
        @test !is_closed(foreign)
        @test_throws ArgumentError canonicalize(foreign)
    end

    # A saved FormationContext does not restore expired lexical ownership.
    reused = forall_in(FP_L; name=:other, context=saved_context[]) do y
        membership_formula(y, FP_L)
    end
    @test reused isa FP._SurfaceForAllInFormula
    # The new formula is genuinely closed on its own, but the saved context
    # still carries expired facts and cannot re-enter them.
    @test canonicalize(reused) isa ForAllInFormula
    @test_throws ArgumentError canonicalize(reused; context=saved_context[])

    uses_expired = forall_in(FP_L; name=:other, context=saved_context[]) do y
        set_membership_formula(y, expired_source[]; context=saved_context[])
    end
    @test uses_expired isa FP._SurfaceForAllInFormula
    @test !is_closed(uses_expired)
    @test_throws ArgumentError canonicalize(uses_expired)
    @test_throws ArgumentError canonicalize(uses_expired; context=saved_context[])
end

@testset "FP-3B0-01 open and owned bound-variable contracts preserved" begin
    open_root = _fp_observe(() -> canonicalize(
        MembershipFormula(BoundVariableTerm(0, ObjectKind), FP_L)))
    @test open_root !== :context_cycle
    @test open_root isa MembershipFormula

    ground = forall_in(FP_L; name=:a) do x, c
        forall_in(FP_SETS; name=:b, context=c) do y
            membership_formula(y, FP_SETS)
        end
    end
    @test ground isa ForAllInFormula
    @test canonicalize(ground) == ground
    @test is_portable(ground)
end

@testset "FP-3B0-01 nested structural map domain" begin
    nested = _fp_observe(() -> forall_in(FP_L; name=:a) do x, c
        inner = map_apply_term(FP_F1, x; context=c)
        value = map_apply_term(FP_G1, inner; context=c)
        forall_in(value; name=:b, context=c) do i
            membership_formula(i, value)
        end
    end)
    @test nested !== :context_cycle
    @test nested isa ForAllInFormula
    if nested isa ForAllInFormula
        @test nested.body.domain isa MapApplicationTerm
        @test is_closed(nested) && is_portable(nested)
    end
end

@testset "FP-3B0-01 constant body still validates the domain first" begin
    constant = _fp_observe(() -> forall_in(FP_L; name=:a) do x, c
        value = map_apply_term(FP_J, x; context=c)
        forall_in(value; name=:b, context=c) do i
            membership_formula(x, FP_L)
        end
    end)
    @test constant !== :context_cycle
    @test constant isa ForAllInFormula
    if constant isa ForAllInFormula
        @test is_portable(constant)
    end
end

@testset "FP-3B0-01 copy and container do not launder authority" begin
    copied = _fp_observe(() -> forall_in(FP_L; name=:same) do x, c
        value = map_apply_term(FP_J, x; context=c)
        forall_in(deepcopy(value); name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)
    @test copied !== :context_cycle
    @test copied isa ForAllInFormula
    if copied isa ForAllInFormula
        @test is_portable(copied)
    end

    boxed = _fp_observe(() -> forall_in(FP_L; name=:same) do x, c
        cell = [map_apply_term(FP_J, x; context=c)]
        forall_in(cell[1]; name=:same, context=c) do i
            membership_formula(i, cell[1])
        end
    end)
    @test boxed !== :context_cycle
    @test boxed isa ForAllInFormula
    if boxed isa ForAllInFormula
        @test is_portable(boxed)
    end
end

@testset "FP-3B0-01 capture elimination normalization lifecycle" begin
    captured = Ref{Any}(nothing)
    variable = Ref{Any}(nothing)
    forall_in(FP_SETS; kind=SetKind, name=:z) do z, zc
        recipe = comprehension_set(FP_SETS; context=zc) do x, xc
            membership_formula(x, z)
        end
        @test recipe isa FP._ScopedComprehension
        @test length(FP._recipe_captures(recipe)) == 1
        @test !is_portable(recipe)
        captured[] = recipe
        variable[] = z
        membership_formula(z, FP_SETS)
    end
    replacement = DeclaredConstantTerm("fp3b001.owner.replacement", SetKind)
    after = substitute_term(captured[], variable[], replacement)
    @test length(FP._recipe_captures(after)) == 0
    @test !FP._has_free_surface_variables(after)
    @test after isa ComprehensionSetTerm
    @test is_portable(after)
    @test canonicalize(after) == after
end

@testset "FP-3B0-01 ground canonical compatibility with v0.2.1" begin
    # Digests pinned to the v0.2.1 release baseline (production source of the
    # design base 8ac7887 is byte-identical to release commit 49d1316).
    L = DeclaredConstantTerm("FP3B001.C.L", SetKind)
    Sets = DeclaredConstantTerm("FP3B001.C.Sets", SetKind)
    J = formal_total_map("FP3B001.C.J", L, Sets; result_kind=SetKind)

    c1 = forall_in(L; name=:a) do x, c
        forall_in(Sets; name=:b, context=c) do y
            membership_formula(y, Sets)
        end
    end
    @test c1 isa ForAllInFormula
    @test String(semantic_digest(c1)) ==
        "adf1779db1474a831e3b89a7f0752e28b29c791b2dc724417b63d3df0151b173"

    l = ParameterTerm("FP3B001.C.l", ObjectKind)
    ctx = FormationContext(membership_formula(l, L))
    Jl = map_apply_term(J, l; context=ctx)
    c2 = forall_in(Jl; context=ctx) do i
        membership_formula(i, Jl)
    end
    @test c2 isa ForAllInFormula
    @test String(semantic_digest(c2)) ==
        "1f3e81585c32debc06e25b6710a7c4ba0d0f16fc92ecaf2f3f5d70752bff7dd7"
    c2b = exists_in(Jl; context=ctx) do i
        membership_formula(i, Jl)
    end
    @test c2b isa ExistsInFormula
    @test String(semantic_digest(c2b)) ==
        "c735cdff526d1a5fcbc947cb94207a0db68579ecd8877ce5778a6093b51f32ae"

    c3 = comprehension_set(Sets) do s
        membership_formula(s, Sets)
    end
    @test c3 isa ComprehensionSetTerm
    @test String(semantic_digest(c3)) ==
        "52a7220f89ba6cdaf922dd4a21fc067dfcd0b61bc49b4737a64d3ef876d551d1"

    c4 = set_family(L, Sets) do i, ic
        map_apply_term(J, i; context=ic)
    end
    @test c4 isa FormalSetFamily
    @test String(semantic_digest(c4)) ==
        "f0aaec5277bc964b2bb260d4d35ba0815c0abe8d9aaf926c66dee313cfe473cd"

    c5 = forall_in(L; name=:a) do x, c
        exists_in(Sets; name=:b, context=c) do y
            membership_formula(y, Sets)
        end
    end
    @test c5 isa ForAllInFormula
    @test String(semantic_digest(c5)) ==
        "2ee251514e7566e6f6e41b1a069a07ea35ea3844ae4b1e64a77b2b19ba8db0cb"
end

@testset "FP-3B0-01 formation firewall preserved" begin
    as_ambient = _fp_observe(() -> forall_in(FP_L; name=:a) do x, c
        value = map_apply_term(FP_J, x; context=c)
        comprehension_set(value; context=c) do i
            membership_formula(i, value)
        end
        membership_formula(x, FP_L)
    end)
    @test as_ambient isa ArgumentError

    as_index_set = _fp_observe(() -> forall_in(FP_L; name=:a) do x, c
        value = map_apply_term(FP_J, x; context=c)
        set_family(value, FP_SETS; context=c) do i, ic
            map_apply_term(FP_J, x; context=ic)
        end
        membership_formula(x, FP_L)
    end)
    @test as_index_set isa ArgumentError
end
