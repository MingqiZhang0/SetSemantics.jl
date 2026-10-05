# M9 (fixed kind) and M16 standalone probes.
using SetSemantics

function probe(name, f)
    print("MATRIX ", name, " ... ")
    flush(stdout)
    try
        r = f()
        println("OK :: ", typeof(r))
    catch e
        println("THROW :: ", typeof(e), e isa StackOverflowError ? " (STACKOVERFLOW)" :
            " :: ", first(sprint(showerror, e), 120))
    end
    flush(stdout)
end

L = DeclaredConstantTerm("FP3B001.M9.L", SetKind)
Sets = DeclaredConstantTerm("FP3B001.M9.Sets", SetKind)
f1 = formal_total_map("FP3B001.M9.f1", L, Sets; result_kind=ObjectKind)

# M9 fixed: identity map over SetKind elements; binder variable kind must be SetKind.
probe("M9 identity map result as domain", () ->
    let idm = identity_map(Sets; element_kind=SetKind)
        forall_in(Sets; name=:a, kind=SetKind) do s, c
            value = map_apply_term(idm, s; context=c)
            forall_in(value; name=:b, context=c) do i
                membership_formula(i, value)
            end
        end
    end)

# M16: deferred comprehension as inner forall domain.
probe("M16 deferred comprehension as domain", () ->
    forall_in(L; name=:a) do x, c
        comp = comprehension_set(Sets; context=c) do s, sc
            membership_formula(map_apply_term(f1, x; context=sc), Sets)
        end
        println("  M16 inner comp built :: ", typeof(comp))
        flush(stdout)
        forall_in(comp; name=:b, context=c) do i
            membership_formula(i, comp)
        end
    end)

println("DONE")
