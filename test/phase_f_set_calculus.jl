using Test
using SetSemantics
const PF = SetSemantics

@testset "Phase F bounded formal set calculus" begin
    X = ParameterTerm("phase-f-X", SetKind)
    I = ParameterTerm("phase-f-I", SetKind)
    A = ParameterTerm("phase-f-A", SetKind)
    B = ParameterTerm("phase-f-B", SetKind)
    x = ParameterTerm("phase-f-x", ObjectKind)
    a = ParameterTerm("phase-f-a", ObjectKind)
    ctx = FormationContext(membership_formula(x, X), membership_formula(a, X))

    E = empty_set(X)
    @test (@inferred formal_kind(E)) === SetKind
    @test (@inferred portability(E)) === Portable
    @test (@inferred empty_set(X)) isa EmptySetTerm
    S = singleton_set(X, a; context=ctx)
    T = finite_set(X, a, a; context=ctx)
    C = comprehension_set(X) do y, local_ctx
        membership_formula(y, X)
    end
    PX = power_set(X)
    U = union_set(X, A, B)
    V = intersection_set(X, A, B)
    D = difference_set(X, A, B)
    K = complement_set(X, A)
    Y = symmetric_difference_set(X, A, B)

    declared_domain = DeclaredConstantTerm("phase-f-declared-domain", SetKind)
    product_domain = product_set(X, I)
    @test PF._is_core_formation_domain(X)
    @test PF._is_core_formation_domain(declared_domain)
    @test PF._is_core_formation_domain(product_domain)
    @test !PF._is_core_formation_domain(U)
    @test !PF._is_core_formation_domain(E)
    @test !PF._is_core_formation_domain(PX)
    @test_throws ArgumentError PF._require_formation_domain(U)
    @test_throws ArgumentError PF._require_formation_domain(E)
    @test_throws ArgumentError PF._require_formation_domain(PX)

    @test_throws ArgumentError empty_set(U)
    @test_throws ArgumentError singleton_set(U, a; context=ctx)
    @test_throws ArgumentError finite_set(U, a; context=ctx)
    @test_throws ArgumentError comprehension_set(U, y -> BottomFormula())
    @test_throws ArgumentError union_set(U, A, B)
    @test_throws ArgumentError intersection_set(U, A, B)
    @test_throws ArgumentError complement_set(U, A)
    @test_throws ArgumentError power_set(U)

    @test_throws ArgumentError set_inclusion_formula(A, B, U)
    @test_throws ArgumentError set_respectfulness_formula(A, U)
    @test_throws ArgumentError set_extensional_equivalence_formula(A, B, U)
    @test_throws ArgumentError formal_subset_formula(A, U)
    @test_throws ArgumentError proper_subset_formula(A, B, U)
    @test_throws ArgumentError disjoint_formula(A, B, U)
    @test_throws ArgumentError nonempty_formula(A, U)

    nested_union = union_set(X, U, C)
    nested_intersection = intersection_set(X, nested_union, B)
    nested_complement = complement_set(X, nested_intersection)
    @test nested_union isa UnionSetTerm
    @test nested_intersection isa IntersectionSetTerm
    @test nested_complement isa ComplementSetTerm
    @test set_membership_formula(x, nested_complement; context=ctx) isa ImpliesFormula

    @test all(formal_kind(term) === SetKind for term in
        (E, S, T, C, PX, U, V, D, K, Y))
    @test set_membership_formula(x, E; context=ctx) isa BottomFormula
    @test set_membership_formula(x, S; context=ctx) isa ElementEqualityFormula
    @test set_membership_formula(x, T; context=ctx) isa OrFormula
    @test set_membership_formula(x, C; context=ctx) == membership_formula(x, X)
    @test_throws ArgumentError set_membership_formula(x, PX)
    @test set_membership_formula(A, PX) isa AndFormula
    @test formal_kind(runtime_membership_formula(:runtime_subset, PX).element) === SetKind
    @test set_membership_formula(x, U; context=ctx) isa OrFormula
    @test set_membership_formula(x, V; context=ctx) isa AndFormula
    @test set_membership_formula(x, D; context=ctx) isa AndFormula
    @test set_membership_formula(x, K; context=ctx) isa ImpliesFormula
    @test set_membership_formula(x, Y; context=ctx) isa OrFormula
    @test finite_set(X) == E
    @test T.elements == (a, a)
    @test T != finite_set(X, a; context=ctx)
    @test U != union_set(X, B, A)
    @test semantic_digest(U) != semantic_digest(union_set(X, B, A))
    @test_throws ArgumentError singleton_set(X, a)
    @test_throws MethodError complement_set(A)
    @test_throws ArgumentError empty_set(x)
    @test_throws ArgumentError singleton_set(X, x; context=FormationContext(
        membership_formula(x, I)))

    @test set_inclusion_formula(A, B, X) isa ForAllInFormula
    @test set_respectfulness_formula(A, X) isa ForAllInFormula
    @test comprehension_respectfulness_formula(C) isa ForAllInFormula
    @test formal_subset_formula(A, X) isa AndFormula
    @test formal_subset_formula(A, X).right == subset_formula(A, X)
    @test set_membership_formula(A, PX).right == subset_formula(A, X)
    @test set_extensional_equivalence_formula(A, B, X) isa ForAllInFormula
    @test proper_subset_formula(A, B, X) isa AndFormula
    @test disjoint_formula(A, B, X) isa ForAllInFormula
    @test nonempty_formula(A, X) isa ExistsInFormula
    @test powerset_element_equivalence_formula(A, B, PX) ==
        set_extensional_equivalence_formula(A, B, X)
    q_all = forall_in_set(E, X) do y, local_ctx
        membership_formula(y, X)
    end
    @test q_all isa ForAllInFormula
    q_exists = exists_in_set(E, X) do y, local_ctx
        membership_formula(y, X)
    end
    @test q_exists isa ExistsInFormula

    forall_builder_context = Ref{Any}(nothing)
    forall_core_equality = Ref{Any}(nothing)
    q_union_forall = forall_in_set(U) do y, local_ctx
        forall_builder_context[] = local_ctx
        @test PF._has_formation_fact(local_ctx.facts, membership_formula(y, X))
        @test !PF._has_formation_fact(local_ctx.facts, membership_formula(y, U))
        @test_throws ArgumentError element_equality_formula(U, y, y;
            formation_context=local_ctx)
        forall_core_equality[] = element_equality_formula(X, y, y;
            formation_context=local_ctx)
        forall_core_equality[]
    end
    @test forall_builder_context[] isa FormationContext
    @test forall_core_equality[] isa ElementEqualityFormula
    @test q_union_forall.domain == X
    @test q_union_forall.body isa ImpliesFormula
    @test q_union_forall.body.antecedent isa OrFormula
    @test q_union_forall.body.consequent isa ElementEqualityFormula

    exists_builder_context = Ref{Any}(nothing)
    q_union_exists = exists_in_set(U) do y, local_ctx
        exists_builder_context[] = local_ctx
        @test PF._has_formation_fact(local_ctx.facts, membership_formula(y, X))
        @test !PF._has_formation_fact(local_ctx.facts, membership_formula(y, U))
        @test_throws ArgumentError element_equality_formula(U, y, y;
            formation_context=local_ctx)
        element_equality_formula(X, y, y; formation_context=local_ctx)
    end
    @test exists_builder_context[] isa FormationContext
    @test q_union_exists.domain == X
    @test q_union_exists.body isa AndFormula
    @test q_union_exists.body.left isa OrFormula

    explicit_union_forall = forall_in_set(U, X) do y, local_ctx
        membership_formula(y, X)
    end
    explicit_union_exists = exists_in_set(U, X) do y, local_ctx
        membership_formula(y, X)
    end
    @test explicit_union_forall.domain == X
    @test explicit_union_forall.body.antecedent isa OrFormula
    @test explicit_union_exists.domain == X
    @test explicit_union_exists.body.left isa OrFormula

    empty_builder_context = Ref{Any}(nothing)
    q_empty_forall = forall_in_set(E) do y, local_ctx
        empty_builder_context[] = local_ctx
        membership_formula(y, I)
    end
    @test q_empty_forall.domain == X
    @test length(empty_builder_context[].facts) == 1
    @test empty_builder_context[].facts[1].set == X
    @test empty_builder_context[].facts[1].element isa PF._SurfaceVariableTerm
    @test q_empty_forall.body.antecedent isa BottomFormula

    comprehension_builder_context = Ref{Any}(nothing)
    semantic_comprehension = comprehension_set(X) do y, local_ctx
        comprehension_builder_context[] = local_ctx
        set_membership_formula(y, U; context=local_ctx)
    end
    comprehension_context = comprehension_builder_context[]
    @test length(comprehension_context.facts) == 1
    @test comprehension_context.facts[1].set == X
    @test comprehension_context.facts[1].element isa PF._SurfaceVariableTerm
    q_comprehension = forall_in_set(semantic_comprehension) do y, local_ctx
        membership_formula(y, X)
    end
    @test q_comprehension.domain == X
    @test q_comprehension.body.antecedent isa OrFormula

    @test_throws ArgumentError exists_in_set(PX) do y
        membership_formula(y, PX)
    end
    @test forall_in_set(I) do y
        membership_formula(y, I)
    end isa ForAllInFormula
    @test_throws ArgumentError forall_in_set(PX) do y
        membership_formula(y, PX)
    end

    calls = Ref(0)
    comp = comprehension_set(X) do y, local_ctx
        calls[] += 1
        membership_formula(y, X)
    end
    @test calls[] == 1
    set_membership_formula(x, comp; context=ctx)
    @test calls[] == 1
    comp2 = comprehension_set(X; name=:banana) do y, local_ctx
        membership_formula(y, X)
    end
    @test semantic_digest(comp) == semantic_digest(comp2)
    @test PF._check_bound_term_kinds(comp, ()) === nothing
    @test_throws ArgumentError ComprehensionSetTerm(X, ObjectKind,
        membership_formula(BoundVariableTerm(0, SetKind), X),
        PF._SET_CALCULUS_SEAL)

    family_calls = Ref(0)
    F = set_family(I, X) do i, local_ctx
        family_calls[] += 1
        empty_set(X)
    end
    @test family_calls[] == 1
    @test is_portable(F)
    @test family_value(F, ParameterTerm("phase-f-i", ObjectKind);
        context=FormationContext(membership_formula(
            ParameterTerm("phase-f-i", ObjectKind), I))) == empty_set(X)
    @test family_calls[] == 1
    F2 = set_family(I, X; name=:other) do i, local_ctx
        empty_set(X)
    end
    @test semantic_digest(F) == semantic_digest(F2)
    @test set_family_subset_formula(F) isa ForAllInFormula
    @test set_family_respectfulness_formula(F) isa ForAllInFormula
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1),), 1);
        goal=set_family_respectfulness_formula(F)))
    IU = indexed_union(F)
    II = indexed_intersection(F)
    @test set_membership_formula(x, IU; context=ctx) isa ExistsInFormula
    @test set_membership_formula(x, II; context=ctx) isa ForAllInFormula
    @test semantic_digest(IU) != semantic_digest(II)
    empty_indices = empty_set(I)
    empty_family = set_family(empty_indices, X) do i, local_ctx
        empty_set(X)
    end
    @test set_family_subset_formula(empty_family).domain == I
    @test set_family_subset_formula(empty_family).body.antecedent isa BottomFormula
    @test set_family_respectfulness_formula(empty_family).domain == I
    empty_union_membership = set_membership_formula(x,
        indexed_union(empty_family); context=ctx)
    empty_intersection_membership = set_membership_formula(x,
        indexed_intersection(empty_family); context=ctx)
    @test empty_union_membership isa ExistsInFormula
    @test empty_intersection_membership isa ForAllInFormula
    @test empty_intersection_membership.domain == I
    @test empty_union_membership.domain == I
    @test empty_union_membership.body.left isa BottomFormula
    @test empty_intersection_membership.body.antecedent isa BottomFormula
    @test indexed_intersection(empty_family).family.ambient == X

    i0 = ParameterTerm("phase-f-singleton-index", ObjectKind)
    i0_context = FormationContext(membership_formula(i0, I))
    singleton_indices = singleton_set(I, i0; context=i0_context)
    family_builder_context = Ref{Any}(nothing)
    family_builder_index = Ref{Any}(nothing)
    dependent_family = set_family(singleton_indices, X;
            context=i0_context) do i, index_context
        family_builder_context[] = index_context
        family_builder_index[] = i
        comprehension_set(X; context=index_context) do y, body_context
            element_equality_formula(I, i, i; formation_context=body_context)
        end
    end
    @test PF._is_core_formation_domain(PF._semantic_domain(
        dependent_family.index_set, ObjectKind).formation_domain)
    @test PF._semantic_domain(dependent_family.index_set,
        ObjectKind).formation_domain == I
    @test PF._has_formation_fact(family_builder_context[].facts,
        membership_formula(family_builder_index[], I))
    @test !PF._has_formation_fact(family_builder_context[].facts,
        membership_formula(family_builder_index[], singleton_indices))
    @test dependent_family.body isa ComprehensionSetTerm
    @test dependent_family.body.body isa ElementEqualityFormula
    @test dependent_family.body.body.context == I
    @test dependent_family.body.body.left == BoundVariableTerm(1, ObjectKind)
    @test PF._validate_canonical_formations(dependent_family.body,
        FormationContext(membership_formula(BoundVariableTerm(0, ObjectKind), I))) ===
            dependent_family.body

    family_index_value = ParameterTerm("phase-f-family-index-value", ObjectKind)
    family_index_context = FormationContext(
        # BIND-13: the family input is also checked in the current environment.
        membership_formula(family_index_value, I), membership_formula(i0, I))
    dependent_value = family_value(dependent_family, family_index_value;
        context=family_index_context)
    @test dependent_value isa ComprehensionSetTerm
    @test_throws ArgumentError family_value(dependent_family, family_index_value;
        context=FormationContext(membership_formula(family_index_value,
            singleton_indices)))

    dependent_subset = set_family_subset_formula(dependent_family;
        context=i0_context)
    @test dependent_subset isa ForAllInFormula
    @test dependent_subset.domain == I
    @test dependent_subset.body isa ImpliesFormula
    @test dependent_subset.body.antecedent isa ElementEqualityFormula
    @test dependent_subset.body.antecedent.context == I
    @test PF._validate_canonical_formations(dependent_subset, i0_context) ===
        dependent_subset

    dependent_respectfulness = set_family_respectfulness_formula(
        dependent_family; context=i0_context)
    @test dependent_respectfulness.domain == I
    @test dependent_respectfulness.body isa ImpliesFormula
    @test dependent_respectfulness.body.antecedent isa ElementEqualityFormula
    @test dependent_respectfulness.body.antecedent.context == I
    @test dependent_respectfulness.body.consequent isa ForAllInFormula
    @test dependent_respectfulness.body.consequent.domain == I
    dependent_pair_condition = dependent_respectfulness.body.consequent.body.consequent
    @test dependent_pair_condition isa ImpliesFormula
    @test dependent_pair_condition.antecedent isa ElementEqualityFormula
    @test dependent_pair_condition.antecedent.context == I
    @test PF._validate_canonical_formations(dependent_respectfulness,
        i0_context) === dependent_respectfulness

    dependent_union = indexed_union(dependent_family)
    dependent_intersection = indexed_intersection(dependent_family)
    # BIND-13: resupply the family index-set prerequisite to each consumer.
    dependent_formula_context = FormationContext((ctx.facts..., i0_context.facts...))
    dependent_union_membership = set_membership_formula(x, dependent_union;
        context=dependent_formula_context)
    dependent_intersection_membership = set_membership_formula(x,
        dependent_intersection; context=dependent_formula_context)
    @test dependent_union_membership isa ExistsInFormula
    @test dependent_union_membership.domain == I
    @test dependent_union_membership.body isa AndFormula
    @test dependent_union_membership.body.left isa ElementEqualityFormula
    @test dependent_union_membership.body.left.context == I
    @test dependent_union_membership.body.right isa ElementEqualityFormula
    @test dependent_union_membership.body.right.context == I
    @test dependent_intersection_membership isa ForAllInFormula
    @test dependent_intersection_membership.domain == I
    @test dependent_intersection_membership.body isa ImpliesFormula
    @test dependent_intersection_membership.body.antecedent isa ElementEqualityFormula
    @test dependent_intersection_membership.body.antecedent.context == I
    @test dependent_intersection_membership.body.consequent isa ElementEqualityFormula
    @test dependent_intersection_membership.body.consequent.context == I
    dependent_formula_context = FormationContext((ctx.facts...,
        i0_context.facts...))
    @test PF._validate_canonical_formations(dependent_union_membership,
        dependent_formula_context) === dependent_union_membership
    @test PF._validate_canonical_formations(dependent_intersection_membership,
        dependent_formula_context) === dependent_intersection_membership

    empty_dependent_family = set_family(empty_indices, X) do i, index_context
        comprehension_set(X; context=index_context) do y, body_context
            element_equality_formula(I, i, i; formation_context=body_context)
        end
    end
    @test empty_dependent_family.body isa ComprehensionSetTerm
    @test empty_dependent_family.body.body isa ElementEqualityFormula
    @test family_value(empty_dependent_family, family_index_value;
        context=family_index_context) isa ComprehensionSetTerm
    empty_dependent_subset = set_family_subset_formula(empty_dependent_family)
    @test empty_dependent_subset.domain == I
    @test empty_dependent_subset.body.antecedent isa BottomFormula
    empty_dependent_respectfulness =
        set_family_respectfulness_formula(empty_dependent_family)
    @test empty_dependent_respectfulness.domain == I
    @test empty_dependent_respectfulness.body.antecedent isa BottomFormula
    empty_dependent_union_membership = set_membership_formula(x,
        indexed_union(empty_dependent_family); context=ctx)
    empty_dependent_intersection_membership = set_membership_formula(x,
        indexed_intersection(empty_dependent_family); context=ctx)
    @test empty_dependent_union_membership.domain == I
    @test empty_dependent_union_membership.body.left isa BottomFormula
    @test empty_dependent_intersection_membership.domain == I
    @test empty_dependent_intersection_membership.body.antecedent isa BottomFormula

    for term in (E, S, T, C, PX, U, V, D, K, Y, IU, II)
        @test is_portable(term)
        io = IOBuffer()
        PF._wformal(io, term)
        bytes = take!(io)
        decoded = PF._rformal(PF._reader(bytes, ReplayLimits()))
        @test decoded == term
        @test semantic_digest(decoded) == semantic_digest(term)
        @test 19 <= Int(bytes[1]) <= 30
        @test_throws Exception PF._rformal(PF._reader(bytes[1:end-1],
            ReplayLimits()))
    end
    runtime_element = RuntimeConstantTerm(1)
    local_set = finite_set(X, runtime_element;
        context=FormationContext(membership_formula(runtime_element, X)))
    @test !is_portable(local_set)
    @test_throws MethodError SingletonSetTerm(X, a, ObjectKind,
        membership_formula(a, X), SetKind)
    @test_throws ArgumentError SingletonSetTerm(X, a, ObjectKind,
        membership_formula(a, I), PF._SET_CALCULUS_SEAL)

    ghost = DeclaredConstantTerm("phase-f-hidden-ghost", SetKind)
    hidden = union_set(X, A, power_set(ghost))
    @test "phase-f-hidden-ghost" in declaration_ids(hidden)
    @test_throws ArgumentError PF._check_signature_symbols!(TheorySnapshot(), hidden)
    interpretation = RuntimeInterpretation(TheorySnapshot())
    env = Dict("phase-f-X" => nothing, "phase-f-A" => nothing)
    @test_throws RuntimeBindingTheoryError PF._validate_runtime_tree!(
        interpretation, hidden, env, ())
    hidden_comp = ComprehensionSetTerm(X, ObjectKind,
        membership_formula(BoundVariableTerm(0, ObjectKind), ghost),
        PF._SET_CALCULUS_SEAL)
    hidden_family = FormalSetFamily(I, ObjectKind, X, ObjectKind, ghost,
        PF._SET_CALCULUS_SEAL)
    for node in (hidden_comp, power_set(ghost), indexed_union(hidden_family))
        @test "phase-f-hidden-ghost" in declaration_ids(node)
        @test_throws ArgumentError PF._check_signature_symbols!(TheorySnapshot(), node)
    end

    malformed = IOBuffer()
    PF._wbyte(malformed, 22)
    PF._wformal(malformed, X)
    PF._wkind(malformed, ObjectKind)
    PF._wformal(malformed, membership_formula(BoundVariableTerm(0, SetKind), X))
    @test_throws ArgumentError PF._rformal(PF._reader(take!(malformed), ReplayLimits()))
    zero_finite = IOBuffer()
    PF._wbyte(zero_finite, 21)
    PF._wformal(zero_finite, X)
    PF._wkind(zero_finite, ObjectKind)
    PF._wu32(zero_finite, 0)
    @test_throws ArgumentError PF._rformal(PF._reader(take!(zero_finite),
        ReplayLimits()))
    bad_singleton = IOBuffer()
    PF._wbyte(bad_singleton, 20)
    PF._wformal(bad_singleton, X)
    PF._wformal(bad_singleton, a)
    PF._wkind(bad_singleton, ObjectKind)
    PF._wformal(bad_singleton, membership_formula(a, I))
    @test_throws ArgumentError PF._rformal(PF._reader(take!(bad_singleton),
        ReplayLimits()))
    cross_tag = IOBuffer()
    PF._wformal(cross_tag, S)
    cross_bytes = take!(cross_tag)
    cross_bytes[1] = 23 # The tag changes the decoded syntax
    @test PF._rformal(PF._reader(cross_bytes, ReplayLimits())) != S
    for tag in (19, 23)
        hostile = IOBuffer()
        PF._wbyte(hostile, tag)
        PF._wformal(hostile, x) # SetKind ambient/base required
        PF._wkind(hostile, ObjectKind)
        @test_throws ArgumentError PF._rformal(PF._reader(take!(hostile),
            ReplayLimits()))
    end
    for tag in (24, 25, 26, 28)
        hostile = IOBuffer()
        PF._wbyte(hostile, tag)
        PF._wformal(hostile, X)
        PF._wformal(hostile, x) # SetKind left operand required
        PF._wformal(hostile, B)
        PF._wkind(hostile, ObjectKind)
        @test_throws ArgumentError PF._rformal(PF._reader(take!(hostile),
            ReplayLimits()))
    end
    hostile_complement = IOBuffer()
    PF._wbyte(hostile_complement, 27)
    PF._wformal(hostile_complement, X)
    PF._wformal(hostile_complement, x)
    PF._wkind(hostile_complement, ObjectKind)
    @test_throws ArgumentError PF._rformal(PF._reader(take!(hostile_complement),
        ReplayLimits()))
    for tag in (29, 30)
        hostile = IOBuffer()
        PF._wbyte(hostile, tag)
        PF._wformal(hostile, I)
        PF._wkind(hostile, ObjectKind)
        PF._wformal(hostile, X)
        PF._wkind(hostile, ObjectKind)
        PF._wformal(hostile, x) # SetKind family body required
        @test_throws ArgumentError PF._rformal(PF._reader(take!(hostile),
            ReplayLimits()))
    end

    local_power = power_set(RuntimeConstantTerm(:runtime_set, SetKind))
    local_formula = membership_formula(x, local_power)
    identity_goal = implies_formula(local_formula, local_formula)
    identity_proof = ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(local_formula, 1)), 2)
    @test proof_accepted(check_certificate(identity_proof; goal=identity_goal))
    @test_throws ArgumentError checked_proof(TheorySnapshot(), identity_goal,
        (), identity_proof)

    nested_one = comprehension_set(X; name=:first) do y, local_ctx
        forall_in(X; name=:second, context=local_ctx) do z, inner_ctx
            element_equality_formula(X, y, z; formation_context=inner_ctx)
        end
    end
    nested_two = comprehension_set(X; name=:banana) do y, local_ctx
        forall_in(X; name=:banana, context=local_ctx) do z, inner_ctx
            element_equality_formula(X, y, z; formation_context=inner_ctx)
        end
    end
    @test semantic_digest(nested_one) == semantic_digest(nested_two)
    @test set_membership_formula(a, nested_one; context=ctx) isa ForAllInFormula

    singleton_family = set_family(X, X; name=:first) do i, local_ctx
        singleton_set(X, i; context=local_ctx)
    end
    renamed_family = set_family(X, X; name=:banana) do i, local_ctx
        singleton_set(X, i; context=local_ctx)
    end
    @test semantic_digest(singleton_family) == semantic_digest(renamed_family)
    @test family_value(singleton_family, a; context=ctx) == S
    @test set_membership_formula(x, indexed_union(singleton_family);
        context=ctx) isa ExistsInFormula

    captured_one = forall_in(X; name=:outer) do outer, outer_ctx
        family = set_family(X, X; name=:inner, context=outer_ctx) do inner, inner_ctx
            singleton_set(X, outer; context=inner_ctx)
        end
        set_membership_formula(outer, indexed_union(family); context=outer_ctx)
    end
    captured_two = forall_in(X; name=:banana) do outer, outer_ctx
        family = set_family(X, X; name=:banana, context=outer_ctx) do inner, inner_ctx
            singleton_set(X, outer; context=inner_ctx)
        end
        set_membership_formula(outer, indexed_union(family); context=outer_ctx)
    end
    @test semantic_digest(captured_one) == semantic_digest(captured_two)
end

@testset "Phase F constructive set laws are kernel checked" begin
    X = ParameterTerm("phase-f-law-X", SetKind)
    A = ParameterTerm("phase-f-law-A", SetKind)
    B = ParameterTerm("phase-f-law-B", SetKind)
    eigen = ParameterTerm("phase-f-eigen", ObjectKind)
    P = membership_formula(eigen, A)
    Q = membership_formula(eigen, B)
    pq, qp = or_formula(P, Q), or_formula(Q, P)
    target = set_extensional_equivalence_formula(union_set(X, A, B),
        union_set(X, B, A), X)
    nodes = (HypothesisNode(2), HypothesisNode(3), OrIntroRightNode(Q, 2),
        HypothesisNode(3), OrIntroLeftNode(4, P), OrElimNode(1, 3, 5),
        ImplicationIntroNode(pq, 6), HypothesisNode(2), HypothesisNode(3),
        OrIntroRightNode(P, 9), HypothesisNode(3), OrIntroLeftNode(11, Q),
        OrElimNode(8, 10, 12), ImplicationIntroNode(qp, 13),
        AndIntroNode(7, 14), ForAllIntroNode(target, eigen, 15))
    proof = ProofCertificate(nodes, 16)
    @test proof_accepted(check_certificate(proof; goal=target))
    root = TheorySnapshot()
    theory, theorem = declare_theorem_schema(root, "phase-f-union-comm",
        "Union commutativity", (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-A", SetKind),
            SchemaParameter("phase-f-law-B", SetKind)), target, (), proof)
    @test verification_class(theorem) === KernelChecked
    decoded = replay_bundle(encode_bundle(TheoryBundle(theory)))
    @test theory_digest(decoded.theory) == theory_digest(theory)

    pq_and, qp_and = and_formula(P, Q), and_formula(Q, P)
    intersection_target = set_extensional_equivalence_formula(
        intersection_set(X, A, B), intersection_set(X, B, A), X)
    intersection_nodes = (HypothesisNode(2), AndElimRightNode(1),
        AndElimLeftNode(1), AndIntroNode(2, 3),
        ImplicationIntroNode(pq_and, 4), HypothesisNode(2),
        AndElimRightNode(6), AndElimLeftNode(6), AndIntroNode(7, 8),
        ImplicationIntroNode(qp_and, 9), AndIntroNode(5, 10),
        ForAllIntroNode(intersection_target, eigen, 11))
    intersection_proof = ProofCertificate(intersection_nodes, 12)
    @test proof_accepted(check_certificate(intersection_proof;
        goal=intersection_target))
    theory2, intersection_theorem = declare_theorem_schema(theory,
        "phase-f-intersection-comm", "Intersection commutativity",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-A", SetKind),
            SchemaParameter("phase-f-law-B", SetKind)), intersection_target,
        (), intersection_proof)
    @test verification_class(intersection_theorem) === KernelChecked
    @test theory_digest(replay_bundle(encode_bundle(TheoryBundle(theory2))).theory) ==
        theory_digest(theory2)

    C = ParameterTerm("phase-f-law-C", SetKind)
    R = membership_formula(eigen, C)
    left_set = intersection_set(X, intersection_set(X, A, B), C)
    right_set = intersection_set(X, A, intersection_set(X, B, C))
    assoc_target = set_extensional_equivalence_formula(left_set, right_set, X)
    left_formula = and_formula(and_formula(P, Q), R)
    right_formula = and_formula(P, and_formula(Q, R))
    assoc_nodes = (HypothesisNode(2), AndElimLeftNode(1),
        AndElimLeftNode(2), AndElimRightNode(2), AndElimRightNode(1),
        AndIntroNode(4, 5), AndIntroNode(3, 6),
        ImplicationIntroNode(left_formula, 7), HypothesisNode(2),
        AndElimLeftNode(9), AndElimRightNode(9), AndElimLeftNode(11),
        AndElimRightNode(11), AndIntroNode(10, 12), AndIntroNode(14, 13),
        ImplicationIntroNode(right_formula, 15), AndIntroNode(8, 16),
        ForAllIntroNode(assoc_target, eigen, 17))
    assoc_proof = ProofCertificate(assoc_nodes, 18)
    @test proof_accepted(check_certificate(assoc_proof; goal=assoc_target))
    theory3, assoc_theorem = declare_theorem_schema(theory2,
        "phase-f-intersection-assoc", "Intersection associativity",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-A", SetKind),
            SchemaParameter("phase-f-law-B", SetKind),
            SchemaParameter("phase-f-law-C", SetKind)), assoc_target, (), assoc_proof)
    @test verification_class(assoc_theorem) === KernelChecked
    @test theory_digest(replay_bundle(encode_bundle(TheoryBundle(theory3))).theory) ==
        theory_digest(theory3)

    dist_left = intersection_set(X, A, union_set(X, B, C))
    dist_right = union_set(X, intersection_set(X, A, B),
        intersection_set(X, A, C))
    dist_target = set_extensional_equivalence_formula(dist_left, dist_right, X)
    L = and_formula(P, or_formula(Q, R))
    M = or_formula(and_formula(P, Q), and_formula(P, R))
    dist_nodes = (HypothesisNode(2), AndElimLeftNode(1),
        AndElimRightNode(1), HypothesisNode(3), AndIntroNode(2, 4),
        OrIntroLeftNode(5, and_formula(P, R)), HypothesisNode(3),
        AndIntroNode(2, 7), OrIntroRightNode(and_formula(P, Q), 8),
        OrElimNode(3, 6, 9), ImplicationIntroNode(L, 10),
        HypothesisNode(2), HypothesisNode(3), AndElimLeftNode(13),
        AndElimRightNode(13), OrIntroLeftNode(15, R), AndIntroNode(14, 16),
        HypothesisNode(3), AndElimLeftNode(18), AndElimRightNode(18),
        OrIntroRightNode(Q, 20), AndIntroNode(19, 21),
        OrElimNode(12, 17, 22), ImplicationIntroNode(M, 23),
        AndIntroNode(11, 24), ForAllIntroNode(dist_target, eigen, 25))
    dist_proof = ProofCertificate(dist_nodes, 26)
    @test proof_accepted(check_certificate(dist_proof; goal=dist_target))
    theory4, dist_theorem = declare_theorem_schema(theory3,
        "phase-f-intersection-distributes-union", "Distributivity",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-A", SetKind),
            SchemaParameter("phase-f-law-B", SetKind),
            SchemaParameter("phase-f-law-C", SetKind)), dist_target, (), dist_proof)
    @test verification_class(dist_theorem) === KernelChecked
    @test theory_digest(replay_bundle(encode_bundle(TheoryBundle(theory4))).theory) ==
        theory_digest(theory4)

    empty_target = set_extensional_equivalence_formula(
        union_set(X, A, empty_set(X)), A, X)
    left_empty = or_formula(P, BottomFormula())
    empty_nodes = (HypothesisNode(2), HypothesisNode(3),
        HypothesisNode(3), FalseElimNode(3, P), OrElimNode(1, 2, 4),
        ImplicationIntroNode(left_empty, 5), HypothesisNode(2),
        OrIntroLeftNode(7, BottomFormula()), ImplicationIntroNode(P, 8),
        AndIntroNode(6, 9), ForAllIntroNode(empty_target, eigen, 10))
    empty_proof = ProofCertificate(empty_nodes, 11)
    @test proof_accepted(check_certificate(empty_proof; goal=empty_target))
    theory5, empty_theorem = declare_theorem_schema(theory4,
        "phase-f-union-empty-right", "Union with empty set",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-A", SetKind)), empty_target, (), empty_proof)
    @test verification_class(empty_theorem) === KernelChecked

    ambient_target = set_extensional_equivalence_formula(
        intersection_set(X, A, X), A, X)
    member_x = membership_formula(eigen, X)
    left_ambient = and_formula(P, member_x)
    ambient_nodes = (HypothesisNode(2), AndElimLeftNode(1),
        ImplicationIntroNode(left_ambient, 2), HypothesisNode(2),
        HypothesisNode(1), AndIntroNode(4, 5),
        ImplicationIntroNode(P, 6), AndIntroNode(3, 7),
        ForAllIntroNode(ambient_target, eigen, 8))
    ambient_proof = ProofCertificate(ambient_nodes, 9)
    @test proof_accepted(check_certificate(ambient_proof; goal=ambient_target))
    theory6, ambient_theorem = declare_theorem_schema(theory5,
        "phase-f-intersection-ambient-right", "Intersection with ambient",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-A", SetKind)), ambient_target, (),
        ambient_proof)
    @test verification_class(ambient_theorem) === KernelChecked
    @test theory_digest(replay_bundle(encode_bundle(TheoryBundle(theory6))).theory) ==
        theory_digest(theory6)

    index_ambient = ParameterTerm("phase-f-law-I", SetKind)
    empty_family = set_family(empty_set(index_ambient), X) do i
        empty_set(X)
    end
    indexed_empty = indexed_union(empty_family)
    indexed_full = indexed_intersection(empty_family)
    empty_union_target = set_extensional_equivalence_formula(indexed_empty,
        empty_set(X), X)
    union_member = set_membership_formula(eigen, indexed_empty;
        context=FormationContext(membership_formula(eigen, X)))
    index_eigen = ParameterTerm("phase-f-index-eigen", ObjectKind)
    union_nodes = (HypothesisNode(2), HypothesisNode(4),
        AndElimLeftNode(2), ExistsElimNode(1, index_eigen, 3),
        ImplicationIntroNode(union_member, 4), HypothesisNode(2),
        FalseElimNode(6, union_member),
        ImplicationIntroNode(BottomFormula(), 7), AndIntroNode(5, 8),
        ForAllIntroNode(empty_union_target, eigen, 9))
    union_proof = ProofCertificate(union_nodes, 10)
    @test proof_accepted(check_certificate(union_proof;
        goal=empty_union_target))
    theory7, empty_union_theorem = declare_theorem_schema(theory6,
        "phase-f-indexed-union-empty", "Empty indexed union",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-I", SetKind)),
        empty_union_target, (), union_proof)
    @test verification_class(empty_union_theorem) === KernelChecked

    empty_intersection_target = set_extensional_equivalence_formula(indexed_full,
        X, X)
    intersection_member = set_membership_formula(eigen, indexed_full;
        context=FormationContext(membership_formula(eigen, X)))
    member_x = membership_formula(eigen, X)
    intersection_nodes = (HypothesisNode(1),
        ImplicationIntroNode(intersection_member, 1), HypothesisNode(4),
        ImplicationIntroNode(BottomFormula(), 3),
        ForAllIntroNode(intersection_member, index_eigen, 4),
        ImplicationIntroNode(member_x, 5), AndIntroNode(2, 6),
        ForAllIntroNode(empty_intersection_target, eigen, 7))
    intersection_proof = ProofCertificate(intersection_nodes, 8)
    @test proof_accepted(check_certificate(intersection_proof;
        goal=empty_intersection_target))
    theory8, empty_intersection_theorem = declare_theorem_schema(theory7,
        "phase-f-indexed-intersection-empty", "Empty indexed intersection",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-I", SetKind)),
        empty_intersection_target, (), intersection_proof)
    @test verification_class(empty_intersection_theorem) === KernelChecked
    @test theory_digest(replay_bundle(encode_bundle(TheoryBundle(theory8))).theory) ==
        theory_digest(theory8)

    dependent_empty_family = set_family(empty_set(index_ambient), X) do i, index_context
        comprehension_set(X; context=index_context) do y, body_context
            element_equality_formula(index_ambient, i, i;
                formation_context=body_context)
        end
    end
    dependent_indexed_union = indexed_union(dependent_empty_family)
    dependent_reflexivity = set_extensional_equivalence_formula(
        dependent_indexed_union, dependent_indexed_union, X)
    dependent_eigen = ParameterTerm("phase-f-dependent-eigen", ObjectKind)
    dependent_eigen_body = substitute_bound(dependent_reflexivity.body,
        dependent_eigen)
    dependent_membership = dependent_eigen_body.left.antecedent
    dependent_proof = ProofCertificate((HypothesisNode(2),
        ImplicationIntroNode(dependent_membership, 1),
        AndIntroNode(2, 2),
        ForAllIntroNode(dependent_reflexivity, dependent_eigen, 3)), 4)
    @test proof_accepted(check_certificate(dependent_proof;
        goal=dependent_reflexivity))
    theory9, dependent_theorem = declare_theorem_schema(theory8,
        "phase-f-dependent-family-reflexive",
        "Reflexivity for a dependent indexed union",
        (SchemaParameter("phase-f-law-X", SetKind),
            SchemaParameter("phase-f-law-I", SetKind)),
        dependent_reflexivity, (), dependent_proof)
    @test verification_class(dependent_theorem) === KernelChecked
    @test is_portable(dependent_theorem)
    @test is_portable(statement(dependent_theorem))
    @test theory_digest(replay_bundle(
        encode_bundle(TheoryBundle(theory9))).theory) == theory_digest(theory9)

    mktempdir() do directory
        artifact_path = joinpath(directory, "phase-f-dependent.bundle")
        write(artifact_path, encode_bundle(TheoryBundle(theory9)))
        expected_theory = string(theory_digest(theory9))
        expected_identity = semantic_id(dependent_theorem)
        expected_statement = string(semantic_digest(statement(dependent_theorem)))
        script = "using SetSemantics; result = replay_bundle(read(ARGS[1])); " *
            "string(theory_digest(result.theory)) == ARGS[2] || error(\"theory replay mismatch\"); " *
            "theorem = lookup(result.theory, ARGS[3]); " *
            "semantic_id(theorem) == ARGS[3] || error(\"theorem identity mismatch\"); " *
            "string(semantic_digest(statement(theorem))) == ARGS[4] || error(\"statement digest mismatch\")"
        command = `$(Base.julia_cmd()) --project=$(dirname(@__DIR__)) --startup-file=no -e $script $artifact_path $expected_theory $expected_identity $expected_statement`
        stdout_path = joinpath(directory, "fresh-replay.stdout")
        stderr_path = joinpath(directory, "fresh-replay.stderr")
        child_success = false
        open(stdout_path, "w") do stdout_file
            open(stderr_path, "w") do stderr_file
                child = run(pipeline(addenv(command,
                    "JULIA_PKG_PRECOMPILE_AUTO" => "0");
                    stdout=stdout_file, stderr=stderr_file); wait=false)
                wait(child)
                child_success = success(child)
            end
        end
        if !child_success
            println("Fresh Phase F replay stdout: ", read(stdout_path, String))
            println("Fresh Phase F replay stderr: ", read(stderr_path, String))
        end
        @test child_success
    end

    mutated_bundle = encode_bundle(TheoryBundle(theory8))
    mutated_bundle[end] = xor(mutated_bundle[end], 0x01)
    @test_throws Exception replay_bundle(mutated_bundle)
    if haskey(ENV, "PHASE_F_BUNDLE_PATH")
        write(ENV["PHASE_F_BUNDLE_PATH"], encode_bundle(TheoryBundle(theory9)))
    end
end
