@testset "Phase F deterministic set-term generation and domain firewall" begin
    domain = DeclaredConstantTerm("hardening.F.core-domain", SetKind)
    point = ParameterTerm("hardening.F.point", ObjectKind)
    second_point = ParameterTerm("hardening.F.second-point", ObjectKind)
    context = FormationContext(membership_formula(point, domain),
        membership_formula(second_point, domain))

    @test PF._is_core_formation_domain(domain)
    product_domain = product_set(domain, domain)
    nested_product_domain = product_set(product_domain, domain)
    @test PF._is_core_formation_domain(product_domain)
    @test PF._is_core_formation_domain(nested_product_domain)
    @test formal_kind(product_domain) === SetKind
    @test formal_kind(nested_product_domain) === SetKind
    @test PF._is_core_formation_domain(product_set(empty_set(domain), domain))
    @test PF._is_core_formation_domain(product_set(power_set(domain), domain))

    function generated_subset(index::Int)
        element = ParameterTerm("hardening.F.element.$index", ObjectKind)
        element_two = ParameterTerm("hardening.F.element-two.$index", ObjectKind)
        local_context = FormationContext(membership_formula(element, domain),
            membership_formula(element_two, domain))
        empty = empty_set(domain)
        singleton = singleton_set(domain, element; context=local_context)
        finite = finite_set(domain, element, element_two;
            context=local_context)
        comprehension = comprehension_set(domain; context=local_context) do bound, bound_context
            or_formula(membership_formula(bound, domain),
                element_equality_formula(domain, bound, element;
                    formation_context=bound_context))
        end
        current = isodd(index) ? singleton : finite
        for depth in 1:(1 + index % 4)
            other = mod(index + depth, 7) == 0 ? empty :
                isodd(depth + index) ? singleton : finite
            selector = mod(index + depth, 5)
            current = selector == 0 ? union_set(domain, current, other) :
                selector == 1 ? intersection_set(domain, current, other) :
                selector == 2 ? difference_set(domain, current, other) :
                selector == 3 ? symmetric_difference_set(domain, current, other) :
                    complement_set(domain, current)
        end
        return element, element_two, local_context, current
    end

    digests = SemanticDigest[]
    for index in 1:72
        element, element_two, local_context, subset = generated_subset(index)
        membership = set_membership_formula(element, subset; context=local_context)
        reconstructed = set_membership_formula(element, subset;
            context=local_context)
        push!(digests, semantic_digest(subset))

        @test formal_kind(subset) === SetKind
        @test is_portable(subset)
        @test semantic_digest(subset) == semantic_digest(subset)
        @test membership isa FormalFormula
        @test is_portable(membership)
        @test semantic_digest(canonicalize(membership; context=local_context)) ==
            semantic_digest(membership)
        @test reconstructed == membership
        @test !PF._is_core_formation_domain(subset)
        @test_throws ArgumentError empty_set(subset)
        @test PF._is_core_formation_domain(product_set(subset, domain))
        @test_throws ArgumentError empty_set(subset)
        @test element_two != element
    end
    @test length(digests) == 72
    @test length(unique(digests)) == 72

    # A semantic subset may occur as a logical argument, but not as a binder
    # domain or a product factor requiring structural formation.
    bounded = comprehension_set(domain) do bound, bound_context
        membership_formula(bound, domain)
    end
    @test set_membership_formula(point, bounded; context) ==
        membership_formula(point, domain)
    @test forall_in(_ -> BottomFormula(), bounded) isa ForAllInFormula
    @test exists_in(_ -> BottomFormula(), bounded) isa ExistsInFormula
    @test PF._is_core_formation_domain(product_set(bounded, product_domain))
    @test PF._is_core_formation_domain(product_set(domain, product_domain))
    @test PF._is_core_formation_domain(product_set(product_domain, product_domain))
    @test !PF._is_core_formation_domain(power_set(domain))
    @test forall_in(_ -> BottomFormula(), power_set(domain);
        kind=SetKind) isa ForAllInFormula
    @test exists_in(_ -> BottomFormula(), power_set(domain);
        kind=SetKind) isa ExistsInFormula
    @test_throws ArgumentError empty_set(bounded)
    @test_throws ArgumentError empty_set(power_set(domain))
    @test_throws ArgumentError formal_map("hardening.F.bad-map", bounded,
        domain, domain)
    @test_throws ArgumentError formal_relation("hardening.F.bad-relation",
        bounded, domain)
end
