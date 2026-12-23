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

    # Equal display names never make a nested nominal binder positional.
    nested = canonicalize(forall_in(D; name=:same) do outer, outer_context
        forall_in(D; name=:same, context=outer_context) do inner, inner_context
            element_equality_formula(D, outer, inner;
                formation_context=inner_context)
        end
    end)
    @test nested isa ForAllInFormula && nested.body isa ForAllInFormula
    @test nested.body.body.left == BoundVariableTerm(1, ObjectKind)
    @test nested.body.body.right == BoundVariableTerm(0, ObjectKind)
end
