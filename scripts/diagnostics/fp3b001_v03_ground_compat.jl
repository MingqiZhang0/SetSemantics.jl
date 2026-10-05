# Ground canonical compatibility fixtures for the v0.2.2 -> v0.3 continuation
# candidate. Prints TYPE / CANONICAL_NODE_BYTES / SEMANTIC_DIGEST per fixture.
# Run identically on the candidate tree and on the v0.2.2 semantic payload
# (ab049cb) under Julia 1.13.1; outputs must be byte-identical.
# Idiom follows scripts/hardening/iv02101_ground_compatibility.jl plus the
# independent-verification ground fixture shapes (942d60c).
using SetSemantics

function record(label::String, node)
    is_portable(node) || error("$label did not lower to portable canonical IR")
    io = IOBuffer()
    SetSemantics._write_formal_node!(io, node, 0, Ref(0))
    println(label, "_TYPE=", nameof(typeof(node)))
    println(label, "_CANONICAL_NODE_BYTES=", bytes2hex(take!(io)))
    println(label, "_SEMANTIC_DIGEST=", string(semantic_digest(node)))
end

const L = DeclaredConstantTerm("GC.L", SetKind)
const SETS = DeclaredConstantTerm("GC.Sets", SetKind)
const J = formal_total_map("GC.J", L, SETS; result_kind=SetKind)
const P = DeclaredConstantTerm("GC.p", ObjectKind)
const Q2 = DeclaredConstantTerm("GC.q", ObjectKind)
const CTX = FormationContext((membership_formula(P, L), membership_formula(Q2, L)))

record("MAP_APPLICATION", map_apply_term(J, P; context=CTX))
record("MAP_PREIMAGE", map_preimage_set(J, SETS))
record("EMPTY_MEMBERSHIP", set_membership_formula(P, empty_set(L); context=CTX))

record("GROUND_FORALL", forall_in(L; name=:x) do x
    membership_formula(x, L)
end)
record("GROUND_EXISTS", exists_in(L; name=:x) do x
    membership_formula(x, L)
end)
record("GROUND_COMPREHENSION", comprehension_set(L; name=:e) do e
    membership_formula(e, L)
end)
ground_family = set_family(L, L; name=:i) do i, ic
    singleton_set(L, i; context=ic)
end
record("GROUND_FAMILY", indexed_union(ground_family))
record("GROUND_FAMILY_VALUE", family_value(ground_family, P; context=CTX))

# FP-3B0-01 repaired canonical result: nested binder over a deferred
# map-application domain (the PC-001 shape) now lowers end to end.
nested = forall_in(L; name=:same) do index, c
    value = map_apply_term(J, index; context=c)
    forall_in(value; name=:same, context=c) do i
        membership_formula(i, value)
    end
end
record("FP3B001_REPAIRED_NESTED", nested)

println("FIXTURES_DONE")
