using Test, SetSemantics
@testset "MUTATION KILLER BIND-02 FOREIGN CAPTURE" begin
    D=DeclaredConstantTerm("mut.provenance.D",SetKind)
    saved=Ref{Any}()
    forall_in(D;name=:same) do z,c
        saved[]=set_family(i->singleton_set(D,z;context=c),D,D;context=c)
        BottomFormula()
    end
    for name in (:same,:different)
        actual=try
            canonicalize(forall_in(D;name) do z,c
                set_membership_formula(z,indexed_union(saved[]);context=c)
            end)
        catch e; e end
        @test actual isa ArgumentError
    end
end
