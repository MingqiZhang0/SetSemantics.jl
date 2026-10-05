# PC-001 statement_fidelity nested-case oracle, replayed against a tree.
# On v0.2.1 base: crashes (FP-3B0-01). On the Option-A probe: all assertions pass.
using SetSemantics
using SetSemantics: BoundVariableTerm
using Test

@testset "PC-001 nested oracle replay" begin
    L = DeclaredConstantTerm("PC001.L", SetKind)
    Sets = DeclaredConstantTerm("PC001.sets", SetKind)
    J = formal_total_map("PC001.J", L, Sets; result_kind=SetKind)
    l = ParameterTerm("PC001.l", ObjectKind)
    ctx = FormationContext(membership_formula(l, L))
    Jl = map_apply_term(J, l; context=ctx)
    bv = BoundVariableTerm(0, ObjectKind)
    nested = forall_in(L; name=:same) do index, c
        value = map_apply_term(J, index; context=c)
        forall_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end
    lowered = substitute_bound(nested.body, l)
    @test lowered.domain == Jl
    @test lowered.body.element == bv
    @test lowered.body.set == Jl
    @test is_closed(nested) && is_portable(nested)
end
