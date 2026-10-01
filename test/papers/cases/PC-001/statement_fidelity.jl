@testset "PC-001 indexed-family fidelity boundary" begin
    L = DeclaredConstantTerm("PC001.L", SetKind)
    Sets = DeclaredConstantTerm("PC001.sets", SetKind)
    J = formal_total_map("PC001.J", L, Sets; result_kind=SetKind)
    l = ParameterTerm("PC001.l", ObjectKind)
    ctx = FormationContext(membership_formula(l, L))
    Jl = map_apply_term(J, l; context=ctx)
    @test formal_kind(Jl) === SetKind
    @test Jl.map == J
    @test Jl.argument == l
    # Raw bounded syntax is allowed; the indexed-family constructor is stricter.
    inner_syntax = forall_in(Jl; context=ctx) do i
        membership_formula(i, Jl)
    end
    @test inner_syntax.domain == Jl
    @test_throws ArgumentError set_family(Jl, Sets; context=ctx) do _
        empty_set(Sets)
    end
    # Independent oracle for the supported outer binder / compound substitution.
    outer = forall_in(L; name=:same) do index, c
        membership_formula(map_apply_term(J, index; context=c), Sets)
    end
    bv = BoundVariableTerm(0, ObjectKind)
    expected_value = map_apply_term(J, bv;
        context=FormationContext(membership_formula(bv, L)))
    @test outer.body == MembershipFormula(expected_value, Sets)
    @test substitute_bound(outer.body, l) == MembershipFormula(Jl, Sets)
    renamed = forall_in(L; name=:renamed) do index, c
        membership_formula(map_apply_term(J, index; context=c), Sets)
    end
    @test outer == renamed
    @test is_closed(outer) && is_portable(outer)
    nested = forall_in(L; name=:same) do index, c
        value = map_apply_term(J,index; context=c)
        forall_in(value; name=:same,context=c) do i
            membership_formula(i,value)
        end
    end
    lowered = substitute_bound(nested.body,l)
    @test lowered.domain == Jl
    @test lowered.body.element == bv
    @test lowered.body.set == Jl
end
(tier0="PARTIAL", target=nothing)
