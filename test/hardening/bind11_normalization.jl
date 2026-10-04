using Test, SetSemantics

const B11 = SetSemantics
const B11_D = DeclaredConstantTerm("binder.bind11.D", SetKind)
const B11_I = DeclaredConstantTerm("binder.bind11.I", SetKind)
const B11_P = ParameterTerm("binder.bind11.p", ObjectKind)
const B11_R = ParameterTerm("binder.bind11.r", ObjectKind)
const B11_S = ParameterTerm("binder.bind11.s", ObjectKind)
const B11_T = ParameterTerm("binder.bind11.t", ObjectKind)
const B11_Q = ParameterTerm("binder.bind11.q", ObjectKind)
const B11_CTX = FormationContext(
    membership_formula(B11_P, B11_D), membership_formula(B11_R, B11_D),
    membership_formula(B11_S, B11_D), membership_formula(B11_T, B11_D),
    membership_formula(B11_Q, B11_D))

b11_bytes(node) = (io=IOBuffer(); B11._wformal(io, node); take!(io))
b11_capture_count(node) = node isa B11._ScopedRecipeSet ?
    length(B11._recipe_captures(node)) : 0
b11_equal_in(left, right) = element_equality_formula(B11_D, left, right;
    formation_context=B11_CTX)

@testset "V03-BIND-11 capture elimination restores comprehension semantics" begin
    captured = Ref{Any}()
    actual = Ref{Any}()
    forall_in(B11_D; name=:captured) do z, zctx
        recipe = comprehension_set(B11_D; context=zctx) do x, xctx
            element_equality_formula(B11_D, x, z; formation_context=xctx)
        end
        @test recipe isa B11._ScopedComprehension
        @test length(B11._recipe_captures(recipe)) == 1
        @test !is_portable(recipe)
        @test B11._scoped_recipe_normalization(recipe).state === :captured
        captured[] = recipe

        after = substitute_term(recipe, z, B11_P)
        @test b11_capture_count(after) == 0
        @test !B11._has_free_surface_variables(after)
        @test formal_kind(after) === SetKind
        deferred = B11._scoped_recipe_normalization(after)
        @test deferred.state === :deferred
        @test deferred.value === after
        @test B11._scoped_recipe_normalization(after; context=B11_CTX).state ===
            :normalized

        membership = set_membership_formula(B11_Q, after; context=B11_CTX)
        @test !(membership isa MembershipFormula)
        actual[] = canonicalize(membership; context=B11_CTX)
        BottomFormula()
    end

    oracle = b11_equal_in(B11_Q, B11_P)
    @test actual[] isa ElementEqualityFormula
    @test actual[] == oracle
    @test b11_bytes(actual[]) == b11_bytes(oracle)
    @test semantic_digest(actual[]) == semantic_digest(oracle)
    @test is_portable(actual[])
    @test canonicalize(actual[]; context=B11_CTX) == actual[]

    function reuse_foreign(recipe, name)
        forall_in(B11_D; name) do foreign, context
            set_membership_formula(foreign, recipe; context)
        end
    end
    for name in (:captured, :renamed)
        foreign = reuse_foreign(captured[], name)
        @test !is_portable(foreign)
        @test !is_closed(foreign)
        @test_throws ArgumentError canonicalize(foreign)
    end
end

@testset "V03-BIND-11 N-to-zero transformation lifecycle" begin
    two = Ref{Any}()
    forall_in(B11_D; name=:a) do a, actx
        forall_in(B11_D; name=:b, context=actx) do b, bctx
            recipe = comprehension_set(B11_D; context=bctx) do x, xctx
                AndFormula(
                    element_equality_formula(B11_D, x, a; formation_context=xctx),
                    element_equality_formula(B11_D, x, b; formation_context=xctx))
            end
            two[] = (recipe=recipe, a=a, b=b)
            BottomFormula()
        end
    end
    recipe, a, b = two[].recipe, two[].a, two[].b
    @test b11_capture_count(recipe) == 2
    @test b11_capture_count(shift_bound_variables(recipe, 2)) == 2
    @test b11_capture_count(substitute_parameter(recipe, "binder.absent",
        B11_P)) == 2
    @test b11_capture_count(substitute_bound(recipe, B11_P)) == 2

    after_a = substitute_term(recipe, a, B11_P)
    @test b11_capture_count(after_a) == 1
    @test B11._scoped_recipe_normalization(after_a).state === :captured
    after_ab = substitute_term(after_a, b, B11_R)
    @test b11_capture_count(after_ab) == 0
    @test B11._scoped_recipe_normalization(after_ab).state === :deferred

    after_b = substitute_term(recipe, b, B11_R)
    @test b11_capture_count(after_b) == 1
    after_ba = substitute_term(after_b, a, B11_P)
    @test b11_capture_count(after_ba) == 0

    expected = AndFormula(b11_equal_in(B11_Q, B11_P),
        b11_equal_in(B11_Q, B11_R))
    forward = canonicalize(set_membership_formula(B11_Q, after_ab;
        context=B11_CTX); context=B11_CTX)
    reverse = canonicalize(set_membership_formula(B11_Q, after_ba;
        context=B11_CTX); context=B11_CTX)
    @test forward == expected
    @test reverse == expected
    @test b11_bytes(forward) == b11_bytes(reverse)
    @test b11_bytes(forward) == b11_bytes(expected)
    @test semantic_digest(forward) == semantic_digest(expected)

    three = Ref{Any}()
    forall_in(B11_D; name=:a) do a3, a3ctx
        forall_in(B11_D; name=:b, context=a3ctx) do b3, b3ctx
            forall_in(B11_D; name=:c, context=b3ctx) do c3, c3ctx
                recipe3 = comprehension_set(B11_D; context=c3ctx) do x, xctx
                    AndFormula(
                        element_equality_formula(B11_D, x, a3; formation_context=xctx),
                        AndFormula(
                            element_equality_formula(B11_D, x, b3; formation_context=xctx),
                            element_equality_formula(B11_D, x, c3; formation_context=xctx)))
                end
                three[] = (recipe=recipe3, a=a3, b=b3, c=c3)
                BottomFormula()
            end
        end
    end
    @test b11_capture_count(three[].recipe) == 3
    t2 = substitute_term(three[].recipe, three[].a, B11_P)
    @test b11_capture_count(t2) == 2
    t1 = substitute_term(t2, three[].b, B11_R)
    @test b11_capture_count(t1) == 1
    t0 = substitute_term(t1, three[].c, B11_S)
    @test b11_capture_count(t0) == 0
    expected3 = AndFormula(b11_equal_in(B11_Q, B11_P),
        AndFormula(b11_equal_in(B11_Q, B11_R), b11_equal_in(B11_Q, B11_S)))
    actual3 = canonicalize(set_membership_formula(B11_Q, t0;
        context=B11_CTX); context=B11_CTX)
    @test actual3 == expected3
    @test b11_bytes(actual3) == b11_bytes(expected3)

    capture_free = comprehension_set(B11_D) do x, xctx
        membership_formula(x, B11_D)
    end
    @test capture_free isa ComprehensionSetTerm
    @test b11_capture_count(capture_free) == 0
    @test is_portable(capture_free)

    invalid = B11._ScopedComprehension(empty_set(B11_D), ObjectKind,
        B11._SurfaceVariableTerm(:invalid, ObjectKind, B11_D), BottomFormula())
    @test_throws ArgumentError B11._scoped_recipe_normalization(invalid)

    quantified = forall_in(B11_D) do x, _
        membership_formula(x, B11_D)
    end
    instantiated = instantiate_bound(quantified, B11_P)
    @test instantiated == membership_formula(B11_P, B11_D)
end

@testset "V03-BIND-11 transformation walkers preserve provenance and BV controls" begin
    saved = Ref{Any}()
    forall_in(B11_D; name=:capture) do z, zctx
        recipe = comprehension_set(B11_D; context=zctx) do x, xctx
            AndFormula(membership_formula(BoundVariableTerm(1, ObjectKind), B11_D),
                AndFormula(
                    element_equality_formula(B11_D, x, z; formation_context=xctx),
                    membership_formula(B11_T, B11_D)))
        end
        parameterized = substitute_parameter(recipe, "binder.bind11.t", B11_R)
        shifted = shift_bound_variables(recipe, 2)
        instantiated = substitute_bound(recipe, B11_P)
        @test parameterized isa B11._ScopedComprehension
        @test b11_capture_count(parameterized) == 1
        @test !is_portable(parameterized)
        @test parameterized.body.right.right.element == B11_R
        @test shifted isa B11._ScopedComprehension
        @test b11_capture_count(shifted) == 1
        @test shifted.body.left.element == BoundVariableTerm(3, ObjectKind)
        @test instantiated isa B11._ScopedComprehension
        @test b11_capture_count(instantiated) == 1
        @test instantiated.body.left.element == B11_P
        saved[] = (recipe=recipe, parameterized=parameterized,
            shifted=shifted, instantiated=instantiated)
        BottomFormula()
    end
    @test B11._recipe_captures(saved[].recipe) ==
        B11._recipe_captures(saved[].parameterized)
    @test instantiate_bound(forall_in(B11_D) do x, _
        membership_formula(BoundVariableTerm(0, ObjectKind), B11_D)
    end, B11_P) == membership_formula(B11_P, B11_D)
end

@testset "V03-BIND-11 indexed union/intersection keep their operators" begin
    outcomes = Ref{Any}()
    forall_in(B11_D; name=:capture) do z, zctx
        family = set_family(B11_I, B11_D; context=zctx) do _, index_context
            singleton_set(B11_D, z; context=index_context)
        end
        @test family isa B11._ScopedSetFamily
        @test length(B11._recipe_captures(family)) == 1
        union0 = substitute_term(indexed_union(family), z, B11_P)
        intersection0 = substitute_term(indexed_intersection(family), z, B11_P)
        @test b11_capture_count(union0) == 0
        @test b11_capture_count(intersection0) == 0

        union_membership = set_membership_formula(B11_Q, union0; context=B11_CTX)
        intersection_membership = set_membership_formula(B11_Q, intersection0;
            context=B11_CTX)
        outcomes[] = (union=canonicalize(union_membership; context=B11_CTX),
            intersection=canonicalize(intersection_membership; context=B11_CTX))
        BottomFormula()
    end
    equality = b11_equal_in(B11_Q, B11_P)
    expected_union = B11._make_exists_in(B11_I, ObjectKind, equality)
    expected_intersection = B11._make_forall_in(B11_I, ObjectKind, equality)
    @test outcomes[].union isa ExistsInFormula
    @test outcomes[].intersection isa ForAllInFormula
    @test outcomes[].union == expected_union
    @test outcomes[].intersection == expected_intersection
    @test b11_bytes(outcomes[].union) == b11_bytes(expected_union)
    @test b11_bytes(outcomes[].intersection) == b11_bytes(expected_intersection)
    @test is_portable(outcomes[].union)
    @test is_portable(outcomes[].intersection)
end

@testset "V03-BIND-11 compound consumers recognize zero-capture recipes" begin
    capture_free = Ref{Any}()
    forall_in(B11_D; name=:capture) do z, zctx
        recipe = comprehension_set(B11_D; context=zctx) do x, xctx
            element_equality_formula(B11_D, x, z; formation_context=xctx)
        end
        capture_free[] = substitute_term(recipe, z, B11_P)
        BottomFormula()
    end
    set = capture_free[]
    @test b11_capture_count(set) == 0
    @test !is_portable(set)

    results = (
        set_inclusion_formula(set, set, B11_D; context=B11_CTX),
        set_extensional_equivalence_formula(set, set, B11_D; context=B11_CTX),
        set_respectfulness_formula(set, B11_D; context=B11_CTX),
        comprehension_respectfulness_formula(set; context=B11_CTX),
        formal_subset_formula(set, B11_D; context=B11_CTX),
        proper_subset_formula(set, set, B11_D; context=B11_CTX),
        disjoint_formula(set, set, B11_D; context=B11_CTX),
        nonempty_formula(set, B11_D; context=B11_CTX),
        forall_in_set(set, B11_D; context=B11_CTX) do x, xctx
            set_membership_formula(x, set; context=xctx)
        end,
        exists_in_set(set, B11_D; context=B11_CTX) do x, xctx
            set_membership_formula(x, set; context=xctx)
        end)
    @test all(result -> is_portable(canonicalize(result; context=B11_CTX)), results)
end

@testset "V03-BIND-11 family_value normalizes after argument capture elimination" begin
    actual = Ref{Any}()
    saved_value = Ref{Any}()
    forall_in(B11_D; name=:outer) do z, zctx
        family = set_family(B11_D, B11_D; context=zctx) do _, index_context
            singleton_set(B11_D, z; context=index_context)
        end
        forall_in(B11_D; name=:argument, context=zctx) do index, index_context
            value = family_value(family, index; context=index_context)
            @test value isa B11._ScopedFamilyValue
            @test length(B11._recipe_captures(value)) == 2
            one_left = substitute_term(value, z, B11_P)
            @test b11_capture_count(one_left) == 1
            zero = substitute_term(one_left, index, B11_R)
            @test b11_capture_count(zero) == 0
            @test !is_portable(zero)
            saved_value[] = zero
            membership = set_membership_formula(B11_Q, zero; context=B11_CTX)
            actual[] = canonicalize(membership; context=B11_CTX)
            BottomFormula()
        end
        BottomFormula()
    end

    oracle = b11_equal_in(B11_Q, B11_P)
    @test actual[] == oracle
    @test b11_bytes(actual[]) == b11_bytes(oracle)
    normalized = B11._normalize_scoped_recipe(saved_value[]; context=B11_CTX)
    @test normalized isa SingletonSetTerm
    @test is_portable(normalized)
    @test family_value(set_family(B11_D, B11_D) do i, index_context
        singleton_set(B11_D, i; context=index_context)
    end, B11_P; context=FormationContext(membership_formula(B11_P, B11_D))) isa SingletonSetTerm
end

@testset "V03-BIND-11 family consumers normalize zero-capture children" begin
    results = Ref{Any}()
    forall_in(B11_D; name=:capture) do z, zctx
        family = set_family(B11_I, B11_D; context=zctx) do _, index_context
            singleton_set(B11_D, z; context=index_context)
        end
        indexed = substitute_term(indexed_union(family), z, B11_P)
        @test b11_capture_count(indexed) == 0
        family0 = indexed.family
        subset = set_family_subset_formula(family0; context=B11_CTX)
        respect = set_family_respectfulness_formula(family0; context=B11_CTX)
        results[] = (canonicalize(subset; context=B11_CTX),
            canonicalize(respect; context=B11_CTX))
        BottomFormula()
    end
    @test all(is_portable, results[])
end

@testset "V03-BIND-11 delegated map and relation recipes normalize after substitution" begin
    map_results = Ref{Any}()
    forall_in(B11_D; name=:captured_value) do z, zctx
        idmap = identity_map(B11_D)
        subset = singleton_set(B11_D, z; context=zctx)
        recipes = (
            map_preimage_set(idmap, subset; context=zctx),
            map_image_set(idmap, subset; context=zctx),
            map_fiber_set(idmap, z; context=zctx))
        normalized = Base.map(each -> begin
            @test length(B11._recipe_captures(each)) == 1
            result = substitute_term(each, z, B11_P)
            @test b11_capture_count(result) == 0
            membership = set_membership_formula(B11_Q, result; context=B11_CTX)
            @test !(membership isa MembershipFormula)
            canonicalize(membership; context=B11_CTX)
        end, recipes)
        map_results[] = normalized
        BottomFormula()
    end
    @test map_results[][1] == b11_equal_in(B11_Q, B11_P)
    @test all(is_portable, map_results[])

    domain_parameter = ParameterTerm("binder.bind11.core-domain", SetKind)
    domain_context = FormationContext(membership_formula(B11_Q, domain_parameter))
    relation_results = Ref{Any}()
    forall_in(B11_I; kind=SetKind) do carrier, carrier_context
        map_range = map_range_set(identity_map(carrier); context=carrier_context)
        relation = identity_relation(carrier)
        relation_domain = relation_domain_set(relation; context=carrier_context)
        relation_range = relation_range_set(relation; context=carrier_context)
        recipes = (map_range, relation_domain, relation_range)
        actual = Base.map(each -> begin
            @test length(B11._recipe_captures(each)) == 1
            result = substitute_term(each, carrier, domain_parameter)
            @test b11_capture_count(result) == 0
            canonicalize(set_membership_formula(B11_Q, result;
                context=domain_context); context=domain_context)
        end, recipes)
        relation_results[] = actual
        BottomFormula()
    end
    @test all(is_portable, relation_results[])
    @test all(result -> result isa ExistsInFormula, relation_results[])
end

@testset "V03-BIND-11 recursively normalizes nested recipe children" begin
    captured = Ref{Any}()
    actual = Ref{Any}()
    forall_in(B11_D; name=:outer) do z, zctx
        inner = comprehension_set(B11_D; context=zctx) do x, xctx
            element_equality_formula(B11_D, x, z; formation_context=xctx)
        end
        family = set_family(B11_I, B11_D; context=zctx) do _, _
            inner
        end
        indexed = indexed_union(family)
        after = substitute_term(indexed, z, B11_P)
        @test after isa B11._ScopedIndexedSet
        @test b11_capture_count(after) == 0
        @test after.family.body isa B11._ScopedComprehension

        normalized = B11._normalize_scoped_recipe(after; context=B11_CTX)
        @test normalized isa IndexedUnionSetTerm
        @test normalized.family.body isa ComprehensionSetTerm
        membership = set_membership_formula(B11_Q, after; context=B11_CTX)
        actual[] = canonicalize(membership; context=B11_CTX)
        captured[] = (after=after, normalized=normalized)
        BottomFormula()
    end
    expected = B11._make_exists_in(B11_I, ObjectKind,
        b11_equal_in(B11_Q, B11_P))
    @test actual[] == expected
    @test b11_bytes(actual[]) == b11_bytes(expected)
    @test !(captured[].normalized.family.body isa B11._ScopedRecipeSet)
end

@testset "V03-BIND-11 canonical wire and digest stay on existing IR" begin
    actual = b11_equal_in(B11_Q, B11_P)
    bytes = b11_bytes(actual)
    decoded = B11._rformal(B11._reader(bytes, ReplayLimits()))
    @test typeof(decoded) === typeof(actual)
    @test decoded == actual
    @test b11_bytes(decoded) == bytes
    @test semantic_digest(decoded) == semantic_digest(actual)
    @test !(decoded isa B11._ScopedRecipeSet)
    @test B11._scoped_recipe_normalization(actual).state === :canonical
    @test PORTABLE_FORMAT_VERSION == 1
    mktemp() do path, io
        write(io, bytes)
        close(io)
        code = "using SetSemantics; b=read(ARGS[1]); " *
            "x=SetSemantics._rformal(SetSemantics._reader(b, ReplayLimits())); " *
            "o=IOBuffer(); SetSemantics._wformal(o,x); " *
            "@assert take!(o)==b && is_portable(x)"
        command = `$(Base.julia_cmd()) --compile=min -O0 --compiled-modules=no --project=$(dirname(dirname(@__DIR__))) --startup-file=no -e $code $path`
        @test success(command)
    end
end
