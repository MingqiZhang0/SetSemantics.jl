using Test
using SetSemantics

# Convert construction errors into ordinary assertion failures so mutation
# attribution distinguishes this semantic regression from a broken test setup.
_audit_construct(builder) = try
    builder()
catch error
    error
end

@testset "External audit compound substitution boundaries" begin
    A = DeclaredConstantTerm("external.audit.A", SetKind)
    f = formal_total_map("external.audit.f", A, A)
    S = comprehension_set(A) do z, c
        forall_in(A; context=c) do _, _
            membership_formula(z, A)
        end
    end
    actual = _audit_construct() do
        forall_in(A; name=:same) do x, c
            set_membership_formula(apply_term(f, x; context=c), S; context=c)
        end
    end
    bv1 = BoundVariableTerm(1, ObjectKind)
    fx1 = apply_term(f, bv1; context=FormationContext(membership_formula(bv1,A)))
    expected = SetSemantics._make_forall_in(A, ObjectKind,
        SetSemantics._make_forall_in(A, ObjectKind, membership_formula(fx1,A)))
    @test actual == expected
    @test actual isa FormalFormula && is_closed(actual)

    # Two equally named surface binders have distinct identities. The pair's
    # components must occupy indices 2 and 1 below the comprehension quantifier.
    product = product_set(A,A)
    pairs = comprehension_set(product) do z, c
        exists_in(A; context=c) do _, _
            membership_formula(z, product)
        end
    end
    paired = _audit_construct() do
        forall_in(A; name=:same) do x, cx
            forall_in(A; name=:same, context=cx) do y, cy
                pair = pair_term(product,x,y; context=cy)
                set_membership_formula(pair,pairs; context=cy)
            end
        end
    end
    bv2 = BoundVariableTerm(2, ObjectKind)
    expected_pair = pair_term(product,bv2,bv1;
        context=FormationContext(membership_formula(bv2,A),membership_formula(bv1,A)))
    pair_expected = SetSemantics._make_forall_in(A,ObjectKind,
        SetSemantics._make_forall_in(A,ObjectKind,
            SetSemantics._make_exists_in(A,ObjectKind,membership_formula(expected_pair,product))))
    @test paired == pair_expected
    @test paired isa FormalFormula && is_closed(paired)

    family = set_family(A,A) do i, c
        comprehension_set(A; context=c) do _, cz
            forall_in(A; context=cz) do _, _
                membership_formula(i,A)
            end
        end
    end
    valued = _audit_construct() do
        forall_in(A) do x, c
            value = family_value(family,apply_term(f,x; context=c); context=c)
            membership_formula(x,value)
        end
    end
    fx2 = apply_term(f,bv2; context=FormationContext(membership_formula(bv2,A)))
    expected_value = ComprehensionSetTerm(A,ObjectKind,
        SetSemantics._make_forall_in(A,ObjectKind,membership_formula(fx2,A)),
        SetSemantics._SET_CALCULUS_SEAL)
    value_expected = SetSemantics._make_forall_in(A,ObjectKind,
        membership_formula(BoundVariableTerm(0,ObjectKind),expected_value))
    @test valued == value_expected
    @test valued isa FormalFormula && is_closed(valued)

    # Parameter and already canonical replacements retain their ordinary path.
    p = ParameterTerm("external.audit.p",ObjectKind)
    cp = FormationContext(membership_formula(p,A))
    fp = apply_term(f,p; context=cp)
    @test set_membership_formula(fp,S; context=cp) ==
        SetSemantics._make_forall_in(A,ObjectKind,membership_formula(fp,A))
    @test substitute_bound(S.body,bv1) ==
        SetSemantics._make_forall_in(A,ObjectKind,membership_formula(bv2,A))

    # The internal contextual substitution boundary must resolve a nominal
    # source against its exact owner frame before compound lowering proceeds.
    surface = SetSemantics._SurfaceVariableTerm(:source, ObjectKind, A)
    surface_context = FormationContext(membership_formula(surface, A))
    @test SetSemantics._lower_substitution_replacement(surface,
        surface_context) == BoundVariableTerm(0, ObjectKind)
end
