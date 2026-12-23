# Campaign 3B1-PC001: Real Source Mutation Verification (Stage PC10).
# Copies the project into isolated temporary directories, applies targeted
# mathematical-contract mutations to `src/foundation/parameterized_construction.jl`,
# runs `test/hardening/campaign3b1_pc001_tests.jl`, and classifies each mutation.

const PROJECT_DIR = abspath(joinpath(@__DIR__, "..", ".."))
const JULIA_EXE = joinpath(Sys.BINDIR, "julia")

struct MutationSpec
    id::String
    description::String
    relpath::String
    target::String
    replacement::String
end

const MUTATIONS = MutationSpec[
    MutationSpec(
        "M1_SKIP_ACTIVE_CAPABILITY_IN_EXT_EQ",
        "Skip checking `cap.active` in `_certify_foundation_extensional_equality` (note: `:Extensionality in cap.axiom_rules` is structurally guaranteed by `_FoundationCapabilitySpec` closed constructor -> EQUIVALENT/UNREACHABLE)",
        joinpath("src", "foundation", "parameterized_construction.jl"),
        "    cap.active || throw(ArgumentError(\n        \"foundation capability \$capability_id is inactive or revoked\"))\n    :Extensionality in cap.axiom_rules",
        "    true # MUTATED: skipped active capability check in _certify_foundation_extensional_equality\n    :Extensionality in cap.axiom_rules"
    ),
    MutationSpec(
        "M2_SKIP_BA_INCLUSION_CHECK",
        "Skip verifying `B <= A` statement in `_certify_foundation_extensional_equality` (accept one-sided inclusion)",
        joinpath("src", "foundation", "parameterized_construction.jl"),
        "_ir_equal(statement(ba_thm), expected_ba) || throw(ArgumentError(\n        \"B <= A theorem statement does not match exact inclusion goal forall x in B, x in A\"))",
        "true # MUTATED: skipped B <= A goal check"
    ),
    MutationSpec(
        "M3_DROP_PREDICATE_FROM_FAMILY_DIGEST",
        "Omit `pred_digest.hex` from `_ParameterizedSeparationFamily` digest (guard-blind identity)",
        joinpath("src", "foundation", "parameterized_construction.jl"),
        "            pred_digest.hex,\n            equality_interpretation.id,",
        "            \"MUTATED_CONST_PRED\",\n            equality_interpretation.id,"
    ),
    MutationSpec(
        "M4_SKIP_BOUND_KIND_CHECK",
        "Skip `_check_bound_kinds(predicate, (element_kind, outer_index_kind))` in `_ParameterizedSeparationFamily`",
        joinpath("src", "foundation", "parameterized_construction.jl"),
        "        _check_bound_kinds(predicate, (element_kind, outer_index_kind))\n        _check_only_bvs_free(predicate, 1, \"parameterized separation predicate\")",
        "        # MUTATED: skipped binder scope checks"
    ),
    MutationSpec(
        "M5_UPGRADE_EXT_CERT_TO_KERNEL_CHECKED",
        "Misclassify foundation extensionality certificate authority_class as :KernelChecked",
        joinpath("src", "foundation", "parameterized_construction.jl"),
        "        return new(:FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY,",
        "        return new(:KernelChecked,"
    ),
]

function copy_project(dst::String)
    for sub in ("src", "test", "Project.toml", "Manifest.toml")
        src_path = joinpath(PROJECT_DIR, sub)
        if ispath(src_path)
            cp(src_path, joinpath(dst, sub); force=true)
        end
    end
end

function run_suite(proj::String)
    test_file = joinpath(proj, "test", "hardening", "campaign3b1_pc001_tests.jl")
    out = IOBuffer()
    err = IOBuffer()
    proc = run(pipeline(ignorestatus(`$JULIA_EXE --project=$proj $test_file`); stdout=out, stderr=err); wait=true)
    return (exitcode=proc.exitcode, stdout=String(take!(out)), stderr=String(take!(err)))
end

function main()
    println("=== PC001 Real Source Mutation Verification ===")
    mktempdir() do tmp
        # 1. Pristine control
        ctrl_dir = joinpath(tmp, "pristine")
        mkpath(ctrl_dir)
        copy_project(ctrl_dir)
        ctrl = run_suite(ctrl_dir)
        println("PRISTINE_CONTROL: exitcode=$(ctrl.exitcode)")
        ctrl.exitcode == 0 || error("Pristine control failed!\n$(ctrl.stderr)")

        killed = 0
        for m in MUTATIONS
            mdir = joinpath(tmp, m.id)
            mkpath(mdir)
            copy_project(mdir)
            fpath = joinpath(mdir, m.relpath)
            content = read(fpath, String)
            # Normalize CRLF to LF for reliable matching
            norm_content = replace(content, "\r\n" => "\n")
            occursin(m.target, norm_content) || error("Mutation $(m.id) target not found in $(m.relpath)")
            mutated = replace(norm_content, m.target => m.replacement; count=1)
            write(fpath, mutated)
            res = run_suite(mdir)
            status = if res.exitcode != 0 && occursin("Test Failed", res.stdout * res.stderr)
                killed += 1
                "KILLED"
            elseif res.exitcode == 0
                "SURVIVED"
            else
                "INVALID_OR_INFRA"
            end
            println("$(m.id): $status (exitcode=$(res.exitcode)) — $(m.description)")
        end
        println("SUMMARY: $killed/$(length(MUTATIONS)) KILLED")
        killed == length(MUTATIONS) || exit(1)
    end
end

main()
