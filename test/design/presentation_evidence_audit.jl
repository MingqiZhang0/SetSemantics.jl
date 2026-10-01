# EXPERIMENTAL / NON-PRODUCTION: Campaign 3A evidence-shape falsification.
# Standalone; no support API, no private helpers, no new authority, no integration
# into product qualification. Raw declarations below are diagnostic syntax only.
using Test
using SetSemantics

@testset "Campaign 3A evidence shapes and non-promotion" begin
    I = DeclaredConstantTerm("design.index", SetKind)
    S = DeclaredConstantTerm("design.semantic", SetKind)
    U = DeclaredConstantTerm("design.carrier", SetKind)
    Sets = DeclaredConstantTerm("design.value_sets", SetKind)
    f = formal_total_map("design.family", I, Sets; result_kind=SetKind)

    coverage = forall_in(S) do x
        membership_formula(x, U)
    end
    relative = set_inclusion_formula(S, U, U)
    @test coverage isa ForAllInFormula
    @test coverage.domain == S
    @test coverage.body == MembershipFormula(BoundVariableTerm(0, ObjectKind), U)
    @test relative.domain == U
    @test relative != coverage

    # Relative inclusion is provable with no coverage premise: x is already in U.
    x = ParameterTerm("design.x", ObjectKind)
    memberS = membership_formula(x, S)
    relative_cert = ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(memberS, 1), ForAllIntroNode(relative, x, 2)), 3)
    @test proof_accepted(check_certificate(relative_cert; goal=relative))
    @test !proof_accepted(check_certificate(relative_cert; goal=coverage))
    @test !proof_accepted(check_certificate(ProofCertificate((HypothesisNode(1),), 1);
        context=ProofContext((subset_formula(S, U), memberS)),
        goal=membership_formula(x, U)))

    # Independent finite mathematical oracle, never used as formal evidence.
    semantic, carrier = Set((1, 2)), Set((1,))
    @test all(y -> !(y in semantic) || y in carrier, carrier)
    @test !issubset(semantic, carrier)

    # The exact family coverage proposition is expressible using raw bounded
    # logical binders, even when its inner domain is a semantic map result.
    family_coverage = forall_in(I) do i, ic
        value = map_apply_term(f, i; context=ic)
        forall_in(value; context=ic) do y
            membership_formula(y, U)
        end
    end
    @test is_closed(family_coverage) && is_portable(family_coverage)
    @test family_coverage.body isa ForAllInFormula
    @test family_coverage.body.domain isa MapApplicationTerm
    @test family_coverage.body.body == membership_formula(BoundVariableTerm(0, ObjectKind), U)
    conditional = ImpliesFormula(family_coverage, family_coverage)
    @test proof_accepted(check_certificate(ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(family_coverage, 1)), 2); goal=conditional))
    # This checks proposition formation, not the truth of family coverage.
    i = ParameterTerm("design.i", ObjectKind)
    ic = FormationContext(membership_formula(i, I))
    value = map_apply_term(f, i; context=ic)
    @test_throws ArgumentError set_family(value, U; context=ic) do _
        empty_set(U)
    end
    @test_throws ArgumentError comprehension_set(value; context=ic) do _
        BottomFormula()
    end
    @test_throws ArgumentError set_family(I, indexed_union(set_family(I, U) do _
        empty_set(U)
    end)) do _
        empty_set(U)
    end
end
