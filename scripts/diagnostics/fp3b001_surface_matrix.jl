# FP-3B0-01 runtime surface matrix (classification diagnostics, not production tests).
# Usage: julia --project=<tree> scripts/diagnostics/fp3b001_surface_matrix.jl
using SetSemantics
using SetSemantics: BoundVariableTerm, _ScopedMapApplication, _ScopedComprehension,
    _ScopedSetFamily, MapApplicationTerm, _SurfaceForAllInFormula,
    _SurfaceExistsInFormula

function probe(name, f)
    print("MATRIX ", name, " ... ")
    flush(stdout)
    try
        r = f()
        println("OK :: ", typeof(r))
    catch e
        println("THROW :: ", typeof(e), e isa StackOverflowError ? " (STACKOVERFLOW)" :
            " :: ", first(sprint(showerror, e), 100))
    end
end

L = DeclaredConstantTerm("FP3B001.M.L", SetKind)
Sets = DeclaredConstantTerm("FP3B001.M.Sets", SetKind)
J = formal_total_map("FP3B001.M.J", L, Sets; result_kind=SetKind)
# ObjectKind-valued maps for g(f(x)) chains.
f1 = formal_total_map("FP3B001.M.f1", L, Sets; result_kind=ObjectKind)
g1 = formal_total_map("FP3B001.M.g1", Sets, Sets; result_kind=SetKind)

# M1: ground outer domain -> ground inner domain (baseline pass).
probe("M1 ground/ground", () ->
    forall_in(L; name=:a) do x, c
        forall_in(Sets; name=:b, context=c) do y
            membership_formula(y, Sets)
        end
    end)

# M2: outer binder var -> deferred map application -> nested forall domain (FP-3B0-01).
probe("M2 deferred map domain / nested forall", () ->
    forall_in(L; name=:same) do x, c
        value = map_apply_term(J, x; context=c)
        forall_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)

# M3: same deferred domain -> nested exists domain.
probe("M3 deferred map domain / nested exists", () ->
    forall_in(L; name=:same) do x, c
        value = map_apply_term(J, x; context=c)
        exists_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)

# M4: same deferred domain as comprehension ambient (formation firewall expected).
probe("M4 deferred map as comprehension ambient", () ->
    forall_in(L; name=:a) do x, c
        value = map_apply_term(J, x; context=c)
        comprehension_set(value; context=c) do i
            membership_formula(i, value)
        end
        membership_formula(x, L)
    end)

# M5: same deferred domain as set-family index set (firewall expected).
probe("M5 deferred map as family index set", () ->
    forall_in(L; name=:a) do x, c
        value = map_apply_term(J, x; context=c)
        set_family(value, Sets; context=c) do i, ic
            map_apply_term(J, x; context=ic)
        end
        membership_formula(x, L)
    end)

# M6: capture-free (eagerly lowered) map application as binder domain.
probe("M6 ground-argument map application as domain", () ->
    let l = ParameterTerm("FP3B001.M.l", ObjectKind),
        ctx = FormationContext(membership_formula(l, L)),
        Jl = map_apply_term(J, l; context=ctx)
        forall_in(Jl; context=ctx) do i
            membership_formula(i, Jl)
        end
    end)

# M7: nested structural maps g(f(x)) as binder domain.
probe("M7 nested g(f(x)) as domain", () ->
    forall_in(L; name=:a) do x, c
        inner = map_apply_term(f1, x; context=c)
        value = map_apply_term(g1, inner; context=c)
        forall_in(value; name=:b, context=c) do i
            membership_formula(i, value)
        end
    end)

# M8: ground constant map result as domain (map on ground argument outside binders).
probe("M8 constant map result as domain", () ->
    let l = ParameterTerm("FP3B001.M.l8", ObjectKind),
        ctx = FormationContext(membership_formula(l, L)),
        value = map_apply_term(J, l; context=ctx)
        forall_in(value; context=ctx) do i
            membership_formula(i, value)
        end
    end)

# M9: identity map result (SetKind element kind) as binder domain.
probe("M9 identity map result as domain", () ->
    let idm = identity_map(Sets; element_kind=SetKind)
        forall_in(Sets; name=:a, kind=SetKind) do s, c
            value = map_apply_term(idm, s; context=c)
            forall_in(value; name=:b, context=c) do i
                membership_formula(i, value)
            end
        end
    end)

# M10: same-name foreign binder (variable from an independent binder, same name).
probe("M10 same-name foreign binder", () ->
    let x1 = Ref{Any}(nothing)
        forall_in(L; name=:same) do x, c
            x1[] = x
            membership_formula(x, L)
        end
        forall_in(L; name=:same) do y, c
            membership_formula(x1[], L)
        end
    end)

# M11: different-name foreign binder.
probe("M11 different-name foreign binder", () ->
    let x1 = Ref{Any}(nothing)
        forall_in(L; name=:alpha) do x, c
            x1[] = x
            membership_formula(x, L)
        end
        forall_in(L; name=:beta) do y, c
            membership_formula(x1[], L)
        end
    end)

# M12: saved FormationContext reused after its binder closed.
probe("M12 saved FormationContext reuse", () ->
    let saved = Ref{Any}(nothing)
        forall_in(L; name=:a) do x, c
            saved[] = c
            membership_formula(x, L)
        end
        forall_in(L; name=:b, context=saved[]) do y
            membership_formula(y, L)
        end
    end)

# M13: open BV root.
probe("M13 open BV root canonicalize", () ->
    canonicalize(MembershipFormula(BoundVariableTerm(0, ObjectKind), L)))

# M14: owned BV — re-canonicalize an existing canonical nested forall (idempotence).
probe("M14 canonical re-canonicalization", () ->
    let ground = forall_in(L; name=:a) do x, c
            forall_in(Sets; name=:b, context=c) do y
                membership_formula(y, Sets)
            end
        end
        canonicalize(ground)
    end)

# M15: deepcopy of the deferred domain (must not launder authority; same behavior).
probe("M15 deepcopy deferred domain", () ->
    forall_in(L; name=:same) do x, c
        value = map_apply_term(J, x; context=c)
        forall_in(deepcopy(value); name=:same, context=c) do i
            membership_formula(i, value)
        end
    end)

# M16: deferred comprehension as inner forall domain (sibling producer type).
probe("M16 deferred comprehension as domain", () ->
    forall_in(L; name=:a) do x, c
        comp = comprehension_set(Sets; context=c) do s, sc
            membership_formula(map_apply_term(f1, x; context=sc), Sets)
        end
        forall_in(comp; name=:b, context=c) do i
            membership_formula(i, comp)
        end
    end)

println("MATRIX DONE")
