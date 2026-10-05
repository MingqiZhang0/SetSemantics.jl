# FP-3B0-01 minimal public-API reproducer with phase isolation.
# Usage: julia --project=<tree> scripts/diagnostics/fp3b001_reproducer.jl
# Prints phase markers so we can tell builder-time from canonicalization-time.
using SetSemantics

const SEP = "="^60
println(SEP)
println("FP-3B0-01 reproducer, tree: ", dirname(Base.active_project()))
println(SEP)

L = DeclaredConstantTerm("FP3B001.L", SetKind)
Sets = DeclaredConstantTerm("FP3B001.sets", SetKind)
J = formal_total_map("FP3B001.J", L, Sets; result_kind=SetKind)

function report_phase(name, f)
    print("PHASE ", name, " ... ")
    flush(stdout)
    try
        r = f()
        println("OK :: ", typeof(r))
        return r
    catch e
        println("THROW :: ", typeof(e))
        if e isa StackOverflowError
            bt = stacktrace(catch_backtrace())
            println("  stack depth: ", length(bt))
            seen = Dict{Symbol,Int}()
            for fr in bt
                fr.func isa Symbol || continue
                seen[fr.func] = get(seen, fr.func, 0) + 1
            end
            tops = sort(collect(seen), by = last, rev = true)
            for (fn, n) in Iterators.take(tops, 8)
                println("  frame ", fn, " x", n)
            end
            # ordered cycle window: first 12 distinct frames in order
            println("  first frames in order:")
            order = Symbol[]
            for fr in bt
                fr.func isa Symbol || continue
                if isempty(order) || order[end] != fr.func
                    push!(order, fr.func)
                end
                length(order) >= 16 && break
            end
            println("   ", join(order, " -> "))
        else
            println("  ", sprint(showerror, e))
        end
        return nothing
    end
end

# Phase 0: deferred map application alone (ground context with parameter).
l = ParameterTerm("FP3B001.l", ObjectKind)
ctx = FormationContext(membership_formula(l, L))
Jl = report_phase("0 deferred map_apply_term", () -> map_apply_term(J, l; context=ctx))

# Phase 1: nested builder construction (builder-time only).
nested = report_phase("1 nested forall_in builder", () ->
    forall_in(L; name=:same) do index, c
        value = map_apply_term(J, index; context=c)
        forall_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)

# Phase 2: canonicalization of the nested formula.
if nested !== nothing
    report_phase("2 canonicalize(nested)", () -> canonicalize(nested))
    report_phase("3 substitute_bound(nested.body, l)", () -> substitute_bound(nested.body, l))
    report_phase("4 is_portable(nested)", () -> is_portable(nested))
end

# Phase 5: ground-control nested forall (baseline pass expected).
report_phase("5 ground nested forall_in", () ->
    forall_in(L; name=:a) do index, c
        forall_in(Sets; name=:b, context=c) do i
            membership_formula(i, Sets)
        end
    end)

println(SEP)
println("DONE")
