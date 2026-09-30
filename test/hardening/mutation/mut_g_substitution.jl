using Test
using SetSemantics

@testset "MUTATION KILLER G-SURFACE-SUBSTITUTION" begin
    ambient = DeclaredConstantTerm("mutation.G.ambient", SetKind)
    candidate = ParameterTerm("mutation.G.candidate", ObjectKind)
    witness = ParameterTerm("mutation.G.witness", ObjectKind)
    context = FormationContext((membership_formula(candidate, ambient),
        membership_formula(witness, ambient)))
    comprehension_context = FormationContext(
        membership_formula(witness, ambient))
    set = comprehension_set(ambient; context=comprehension_context) do point,
            local_context
        element_equality_formula(ambient, point, witness;
            formation_context=local_context)
    end
    actual = set_membership_formula(candidate, set; context)
    expected = element_equality_formula(ambient, candidate, witness;
        formation_context=context)
    @test actual == expected
end
