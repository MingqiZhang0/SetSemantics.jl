@testset "Phase A hardening: IR identity, kinds, and nesting" begin
    object = DeclaredConstantTerm("hardening.A.object", ObjectKind)
    set = DeclaredConstantTerm("hardening.A.set", SetKind)
    domain = DeclaredConstantTerm("hardening.A.domain", SetKind)
    map_target = DeclaredConstantTerm("hardening.A.map-target", SetKind)
    map = formal_map("hardening.A.map", set, domain, map_target)
    relation = formal_relation("hardening.A.relation", set, map_target)
    product = product_set(set, map_target)
    parameter = ParameterTerm("hardening.A.parameter", ObjectKind)
    set_parameter = ParameterTerm("hardening.A.set-parameter", SetKind)

    @test formal_kind(object) === ObjectKind
    @test formal_kind(set) === SetKind
    @test formal_kind(parameter) === ObjectKind
    @test formal_kind(set_parameter) === SetKind
    @test formal_kind(map) === MapKind
    @test formal_kind(relation) === RelationKind
    @test formal_kind(product) === SetKind
    @test formal_kind(BoundVariableTerm(0, ObjectKind)) === ObjectKind
    @test formal_kind(BoundVariableTerm(0, SetKind)) === SetKind

    portable_terms = (object, set, parameter, set_parameter, map, relation,
        product, BoundVariableTerm(3, ObjectKind),
        BoundVariableTerm(1, SetKind))
    @test all(is_portable, portable_terms)
    @test all(term -> portability(term) === Portable, portable_terms)
    @test all(term -> semantic_digest(term) == semantic_digest(term),
        portable_terms)
    @test length(unique(semantic_digest.(portable_terms))) ==
        length(portable_terms)
    @test !is_portable(RuntimeConstantTerm(:local, ObjectKind))
    @test portability(RuntimeConstantTerm(:local, ObjectKind)) === SessionLocal

    same_id_parameter = ParameterTerm("shared-id", ObjectKind)
    same_id_constant = DeclaredConstantTerm("shared-id", ObjectKind)
    @test same_id_parameter != same_id_constant
    @test semantic_digest(same_id_parameter) != semantic_digest(same_id_constant)
    @test ParameterTerm("same-id", ObjectKind) ==
        ParameterTerm("same-id", ObjectKind)
    @test DeclaredConstantTerm("same-id", SetKind) ==
        DeclaredConstantTerm("same-id", SetKind)
    @test ParameterTerm("same-id", ObjectKind) !=
        ParameterTerm("same-id", SetKind)
    @test BoundVariableTerm(0, ObjectKind) != BoundVariableTerm(1, ObjectKind)
    @test BoundVariableTerm(0, ObjectKind) != BoundVariableTerm(0, SetKind)
    @test_throws ArgumentError ParameterTerm("formula-sort", FormulaKind)
    @test_throws ArgumentError DeclaredConstantTerm("formula-sort", FormulaKind)

    map_variants = (
        map,
        formal_map("hardening.A.map-alt-id", set, domain, map_target),
        formal_map("hardening.A.map", domain, domain, map_target),
        formal_map("hardening.A.map", set, set, map_target),
        formal_map("hardening.A.map", set, domain, set),
        formal_map("hardening.A.set-map", set, domain, map_target;
            argument_kind=SetKind, result_kind=SetKind))
    @test length(unique(semantic_digest.(map_variants))) == length(map_variants)
    @test all(term -> formal_kind(term) === MapKind, map_variants)
    @test_throws ArgumentError formal_map("bad-sort", set, set, set;
        argument_kind=FormulaKind)
    @test_throws ArgumentError formal_total_map("bad-result-sort", set, set;
        result_kind=FormulaKind)

    predicate = membership_formula(object, set)
    formulas = (
        BottomFormula(), predicate, subset_formula(set, map_target),
        and_formula(predicate, predicate), or_formula(predicate, predicate),
        implies_formula(predicate, predicate), not_formula(predicate),
        iff_formula(predicate, predicate))
    @test all(formula -> formula isa FormalFormula, formulas)
    @test all(formula -> is_portable(formula), formulas)
    @test formulas[1] isa BottomFormula
    @test formulas[2] isa MembershipFormula
    @test formulas[3] isa SubsetFormula
    @test formulas[4] isa AndFormula
    @test formulas[5] isa OrFormula
    @test formulas[6] isa ImpliesFormula
    @test formulas[7] isa ImpliesFormula
    @test formulas[8] isa AndFormula
    @test and_formula(predicate, subset_formula(set, map_target)) !=
        and_formula(subset_formula(set, map_target), predicate)
    @test semantic_digest(and_formula(predicate, subset_formula(set, map_target))) !=
        semantic_digest(and_formula(subset_formula(set, map_target), predicate))
    @test semantic_digest(formulas[4]) != semantic_digest(formulas[5])
    @test semantic_digest(formulas[6]) != semantic_digest(formulas[7])
    @test formulas[7] == not_formula(predicate)
    @test formulas[8] == iff_formula(predicate, predicate)

    universal = forall_in(set; name=:outer) do outer
        forall_in(set; name=:inner) do inner
            implies_formula(membership_formula(outer, set),
                and_formula(membership_formula(inner, set),
                    element_equality_formula(set, outer, outer)))
        end
    end
    renamed = forall_in(set; name=:renamed_outer) do outer
        forall_in(set; name=:renamed_inner) do inner
            implies_formula(membership_formula(outer, set),
                and_formula(membership_formula(inner, set),
                    element_equality_formula(set, outer, outer)))
        end
    end
    @test is_closed(universal)
    @test isempty(free_variables(universal))
    @test canonicalize(universal) == universal
    @test canonicalize(universal) == canonicalize(canonicalize(universal))
    @test universal == renamed
    @test hash(universal) == hash(renamed)
    @test semantic_digest(universal) == semantic_digest(renamed)
    @test !is_portable(MembershipFormula(RuntimeConstantTerm(:local, ObjectKind), set))

    deep_left = BottomFormula()
    deep_right = BottomFormula()
    for depth in 1:10
        kind = isodd(depth) ? ObjectKind : SetKind
        binder_domain = isodd(depth) ? set : map_target
        deep_left = forall_in(binder_domain; kind=kind,
                name=Symbol("left_", depth)) do value
            and_formula(membership_formula(value, binder_domain), deep_left)
        end
        deep_right = forall_in(binder_domain; kind=kind,
                name=Symbol("right_", depth)) do value
            and_formula(membership_formula(value, binder_domain), deep_right)
        end
    end
    @test deep_left == deep_right
    @test is_closed(deep_left)
    @test isempty(free_variables(deep_left))
    @test semantic_digest(deep_left) == semantic_digest(deep_right)
    @test is_portable(deep_left)

    dangling = membership_formula(BoundVariableTerm(0, ObjectKind), set)
    @test !is_closed(dangling)
    @test !isempty(free_variables(dangling))
    @test canonicalize(dangling) == dangling
    @test semantic_digest(dangling) == semantic_digest(canonicalize(dangling))
    @test_throws ArgumentError BoundVariableTerm(-1, ObjectKind)
    @test product_set(set, map_target) != product_set(map_target, set)
    @test semantic_digest(product_set(set, map_target)) !=
        semantic_digest(product_set(map_target, set))
    @test_throws ArgumentError formal_relation("bad-sort", set, map_target;
        left_kind=FormulaKind)
    @test_throws ArgumentError forall_in(set; kind=FormulaKind) do _
        predicate
    end
    malformed_binder_body = membership_formula(
        BoundVariableTerm(0, SetKind), set)
    @test_throws ArgumentError SetSemantics._make_forall_in(set,
        ObjectKind, malformed_binder_body)
end
