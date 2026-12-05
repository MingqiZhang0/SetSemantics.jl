using Pkg

const EXPECTED_SETSEMANTICS_COMMIT = "eacf16eaac1815120dfef853cd2db143fb8debf4"

setsem_path = length(ARGS) >= 1 ? abspath(ARGS[1]) :
    normpath(joinpath(@__DIR__, "..", "..", "SetSemanticsWorkspace", "SetSemantics-campaign5-release-qualification"))

if !isdir(setsem_path)
    error("SetSemantics source directory not found at: $setsem_path\nPass the path as ARGS[1] to scripts/bootstrap_dev.jl.")
end

# Report actual SetSemantics git commit without modifying the repository
actual_commit = try
    strip(read(`git -C $setsem_path rev-parse HEAD`, String))
catch
    "unknown (not a git checkout or git unavailable)"
end
println("Algebra.jl bootstrap:")
println("  Julia version:             ", VERSION)
println("  SetSemantics path:         ", setsem_path)
println("  SetSemantics commit:       ", actual_commit)
println("  Expected baseline commit:  ", EXPECTED_SETSEMANTICS_COMMIT)
if actual_commit != EXPECTED_SETSEMANTICS_COMMIT
    @warn "SetSemantics commit differs from Phase 1B verified baseline" actual_commit EXPECTED_SETSEMANTICS_COMMIT
end

Pkg.develop(PackageSpec(path = setsem_path))
Pkg.instantiate()
Pkg.precompile()
