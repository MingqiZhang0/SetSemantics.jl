# Julia 1.13.0 vs 1.13.1 runtime A/B migration benchmark (migration-only
# diagnostic) for the known performance debt PERF-CONTEXTUAL-REDUCTION-DEPTH:
# contextual fact re-derivation cost grows with binder/reduction nesting depth
# (docs/V0.2.2_FP3B001_Binder_Domain_Context_Cycle_Implementation.md:209;
# historical note: depth 16 completes, a 32-level contextual-reduction live
# chain exceeded 2.5 minutes before interruption).
#
# Usage:
#   julia --project=. --startup-file=no --threads=1 \
#       scripts/diagnostics/julia_1_13_1_perf_depth.jl <depth> <reps>
#
# Protocol: one warmup build+execution (untimed, not counted), then <reps>
# measured repetitions. Every repetition rebuilds the workload from scratch
# (fresh declared constants, maps, binders, and live chain), so lowering and
# canonicalization are fully re-executed per rep; nothing is memoized across
# reps. Each rep is timed with Base.@timed (wall seconds, allocated bytes, GC
# seconds). Deterministic: fixed declared names, no randomness, no timestamps.
#
# Output (stdout only):
#   PERF|depth=<N>|rep=warmup|wall_s=<s>|bytes=<b>|gc_s=<s>
#   PERF|depth=<N>|rep=<i>|wall_s=<s>|bytes=<b>|gc_s=<s>     (i = 1..reps)
#   PERF_COMPLETE|depth=<N>
#
# ---------------------------------------------------------------------------
# Chosen construction (and why)
# ---------------------------------------------------------------------------
# The workload mirrors the FP3B001 / BIND-14 owner idioms
# (test/hardening/fp3b001_binder_domain_context.jl "nested forall over deferred
# map domain", test/hardening/bind14_contextual_reduction.jl live map
# application + contextual membership):
#
#   L, Sets            declared SetKind constants
#   F : L -> L         formal_total_map (endomap, ObjectKind result)
#   J : L -> Sets      formal_total_map, result_kind=SetKind
#   forall x in L:
#     v = map_apply_term(J, x)                # deferred map-application domain
#     forall i in v:                          # nested binder over that domain
#       a_0 = x;  a_k = map_apply_term(F, a_{k-1})   (k = 1..depth)
#         # N-link LIVE chain of source-retaining scoped map applications;
#         # each link re-derives the contextual membership fact through the
#         # whole retained prefix chain
#       set_membership_formula(a_N, empty_set(L))
#         # leaf: forces contextual reduction of the complete N-level chain
#   then canonicalize(result)                 # full canonicalization pass
#
# The literal "N nested forall_in, level k domain = map_apply over the level
# k-1 value" shape was measured on this tree (Julia 1.13.0) and rejected
# because it prices depth 16 far outside any usable window here:
#   * one binder per level, fresh deferred J-domain per level:
#       depth 4 ~ 3.6 s, depth 8 ~ 61 s, depth 12 > 9 min (interrupted)
#   * single binder, deferred domain J(F^N(x)) with chain length N:
#       depth 8 ~ 8.9 s, depth 10 ~ 196 s (~4.7x per level)
# The chosen envelope keeps the deferred-map-domain nested binders and drives
# depth through the live application chain, which reproduces the historical
# signature on this machine (Julia 1.13.0, warmup + 1 rep):
#   depth 4 ~ 0.002 s, depth 8 ~ 0.045 s, depth 12 ~ 0.98 s,
#   depth 16 ~ 20.4 s (~2.1x per level; depth 32 extrapolates far beyond the
#   historical 2.5-minute interruption, matching the debt's description).
# Depth 16 therefore finishes in roughly 5-60 s; depth 32 is not expected to
# complete interactively.

using SetSemantics

# Depth-parametrized PERF-CONTEXTUAL-REDUCTION-DEPTH workload (see header).
# Rebuilds every constant, map, binder, and chain link from scratch on each
# call so lowering and canonicalization are re-executed end to end.
function build_perf_depth_workload(depth::Int)
    L = DeclaredConstantTerm("PERFCTX.DEPTH.L", SetKind)
    Sets = DeclaredConstantTerm("PERFCTX.DEPTH.Sets", SetKind)
    F = formal_total_map("PERFCTX.DEPTH.F", L, L)
    J = formal_total_map("PERFCTX.DEPTH.J", L, Sets; result_kind=SetKind)
    forall_in(L; name=:x) do x, c
        value = map_apply_term(J, x; context=c)
        forall_in(value; name=:i, context=c) do i, ic
            a = x
            for _ in 1:depth
                a = map_apply_term(F, a; context=ic)
            end
            set_membership_formula(a, empty_set(L); context=ic)
        end
    end
end

# One full build + canonicalization pass, timed by the caller.
function run_perf_depth_rep(depth::Int)
    workload = build_perf_depth_workload(depth)
    return canonicalize(workload)
end

function emit_perf_line(depth::Int, rep, timed)
    println("PERF|depth=$(depth)|rep=$(rep)|wall_s=$(timed.time)|bytes=$(timed.bytes)|gc_s=$(timed.gctime)")
    flush(stdout)
    return nothing
end

function main(args)
    if length(args) != 2
        println(stderr, "usage: julia_1_13_1_perf_depth.jl <depth> <reps>")
        return 2
    end
    depth = tryparse(Int, args[1])
    reps = tryparse(Int, args[2])
    if depth === nothing || reps === nothing || depth < 1 || reps < 1
        println(stderr, "usage: julia_1_13_1_perf_depth.jl <depth> <reps> (positive integers)")
        return 2
    end
    # One warmup build+execution (compilation + lowering; not counted).
    emit_perf_line(depth, "warmup", @timed(run_perf_depth_rep(depth)))
    for rep in 1:reps
        emit_perf_line(depth, rep, @timed(run_perf_depth_rep(depth)))
    end
    println("PERF_COMPLETE|depth=$(depth)")
    flush(stdout)
    return 0
end

exit(main(ARGS))
