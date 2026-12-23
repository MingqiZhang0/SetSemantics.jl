# Ground canonical compatibility battery: prints semantic digests of canonical
# constructions. Run identical script on base v0.2.1 and on the Option-A probe;
# outputs must be byte-identical (ground behavior unchanged).
using SetSemantics

function emit(name, value)
    println(name, " :: ", typeof(value), " :: ", semantic_digest(value))
end

L = DeclaredConstantTerm("FP3B001.C.L", SetKind)
Sets = DeclaredConstantTerm("FP3B001.C.Sets", SetKind)
J = formal_total_map("FP3B001.C.J", L, Sets; result_kind=SetKind)

# C1: ground nested forall/forall.
emit("C1", forall_in(L; name=:a) do x, c
    forall_in(Sets; name=:b, context=c) do y
        membership_formula(y, Sets)
    end
end)

# C2: ground forall over map application domain (capture-free argument).
let l = ParameterTerm("FP3B001.C.l", ObjectKind),
    ctx = FormationContext(membership_formula(l, L)),
    Jl = map_apply_term(J, l; context=ctx)
    emit("C2", forall_in(Jl; context=ctx) do i
        membership_formula(i, Jl)
    end)
    emit("C2b", exists_in(Jl; context=ctx) do i
        membership_formula(i, Jl)
    end)
end

# C3: ground comprehension and set family.
emit("C3", comprehension_set(Sets) do s
    membership_formula(s, Sets)
end)
emit("C4", let fam = set_family(L, Sets) do i, ic
        map_apply_term(J, i; context=ic)
    end
    fam
end)

# C5: exists with ground domain nested in forall.
emit("C5", forall_in(L; name=:a) do x, c
    exists_in(Sets; name=:b, context=c) do y
        membership_formula(y, Sets)
    end
end)

println("COMPAT DONE")
