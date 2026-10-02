using Test, SetSemantics
@testset "MUTATION KILLER PROV-14 SOURCE BEFORE REDUCTION" begin
    D=DeclaredConstantTerm("mut.reduction.D",SetKind)
    Sets=DeclaredConstantTerm("mut.reduction.Sets",SetKind)
    saved=Ref{Any}(); ambient=Ref{Any}()
    exists_in(Sets;kind=SetKind) do U,c
        ambient[]=U
        saved[]=set_family(i->empty_set(U),D,U;context=c)
        BottomFormula()
    end
    x=ParameterTerm("mut.reduction.x",ObjectKind)
    actual=try
        canonicalize(set_membership_formula(x,indexed_union(saved[]);
            context=FormationContext(membership_formula(x,ambient[]))))
    catch e; e end
    @test actual isa ArgumentError
end
