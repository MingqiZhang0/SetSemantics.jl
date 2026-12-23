@testset "PC-001 formation firewall reproducer" begin
    I = DeclaredConstantTerm("PC001.I", SetKind)
    U = DeclaredConstantTerm("PC001.U", SetKind)
    family = set_family(I, U) do _
        empty_set(U)
    end
    derived_index_domain = indexed_union(family)
    guarded = set_family(derived_index_domain,U) do _
        empty_set(U)
    end
    @test guarded isa FormalSetFamily
    # Membership propositions do not grant structural formation authority.
    i = ParameterTerm("PC001.i", ObjectKind)
    context = FormationContext(membership_formula(i, derived_index_domain))
    @test_throws ArgumentError comprehension_set(derived_index_domain; context=context) do _
        BottomFormula()
    end
end
include("campaign2_translations.jl")
(tier1="BLOCKED", authority="STATEMENT_ONLY", replay="NOT_APPLICABLE",
    kernel_targets=0, assumptions=0, proof_steps=3, kernel_steps=1, statement_steps=1)
