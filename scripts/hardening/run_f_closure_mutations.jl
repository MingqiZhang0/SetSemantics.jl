# Campaign 3B1-F Closure: Targeted Source Mutation Runner
# Runs pristine control + 5 classified source mutants against F closure tests,
# always restoring modified source files in a `finally` block.

const REPO_ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const PROVIDER_PATH = joinpath(REPO_ROOT, "src", "foundation", "set_theory_provider.jl")
const ORIGIN_PATH = joinpath(REPO_ROOT, "src", "theory", "carrier_origin.jl")
const TEST_PATH = joinpath(REPO_ROOT, "test", "hardening", "campaign3b1_f_closure_tests.jl")
const JULIA_BIN = Base.julia_cmd()

function run_closure_tests()
    cmd = `$JULIA_BIN --project=$REPO_ROOT $TEST_PATH`
    out = IOBuffer()
    err = IOBuffer()
    proc = run(pipeline(ignorestatus(cmd); stdout=out, stderr=err))
    return (code=proc.exitcode, stdout=String(take!(out)), stderr=String(take!(err)))
end

const MUTANTS = [
    (
        id="M1_F-C01_guard_omitted_from_param",
        file=PROVIDER_PATH,
        target="guard_bytes = _encode_canonical_guard(guard)",
        replacement="guard_bytes = UInt8[]",
    ),
    (
        id="M2_F-C01_replay_guard_substitution",
        file=PROVIDER_PATH,
        target="_ir_equal(guard, artifact_guard) || throw(ArgumentError(",
        replacement="true || throw(ArgumentError(",
    ),
    (
        id="M3_F-C02_skip_bounded_separation_check",
        file=PROVIDER_PATH,
        target=":BoundedSeparation in cap.axiom_rules || throw(ArgumentError(",
        replacement="true || throw(ArgumentError(",
    ),
    (
        id="M4_F-C03_accept_unverified_membership_req",
        file=PROVIDER_PATH,
        target="_ir_equal(req, trivial_idx_mem) || throw(ArgumentError(",
        replacement="true || throw(ArgumentError(",
    ),
    (
        id="M5_F-C04_skip_capability_revalidation",
        file=ORIGIN_PATH,
        target="_revalidate_foundation_basis_capability(existence_basis, descriptor, entry, cap_registry)",
        replacement="nothing # MUTANT: skipped capability revalidation",
    ),
]

println("=== Pristine Control ===")
ctrl = run_closure_tests()
println("Control exit code: ", ctrl.code)
ctrl.code == 0 || error("Pristine control FAILED!\n$(ctrl.stdout)\n$(ctrl.stderr)")

killed = 0
for m in MUTANTS
    orig = read(m.file, String)
    occursin(m.target, orig) || error("Target not found for $(m.id) in $(m.file)")
    mutated = replace(orig, m.target => m.replacement; count=1)
    res = try
        write(m.file, mutated)
        run_closure_tests()
    finally
        write(m.file, orig)
    end
    # Classify as KILLED only if test suite failed due to Test Failure/Error (not syntax error)
    is_killed = res.code != 0 && (occursin("Test Failed", res.stdout * res.stderr) ||
        occursin("Error During Test", res.stdout * res.stderr) ||
        occursin("TestSetException", res.stdout * res.stderr))
    status = is_killed ? "KILLED" : (res.code == 0 ? "SURVIVED" : "ERROR_OTHER")
    println("Mutant $(m.id): exit=$(res.code) => $status")
    if is_killed
        global killed += 1
    end
end

println("\nSummary: $killed / $(length(MUTANTS)) KILLED")
killed == length(MUTANTS) || exit(1)
