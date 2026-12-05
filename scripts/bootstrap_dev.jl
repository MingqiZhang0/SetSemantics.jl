using Pkg

setsem_path = length(ARGS) >= 1 ? ARGS[1] :
    normpath(joinpath(@__DIR__, "..", "..", "SetSemanticsWorkspace", "SetSemantics-campaign5-release-qualification"))

Pkg.develop(PackageSpec(path = setsem_path))
Pkg.instantiate()
Pkg.precompile()
