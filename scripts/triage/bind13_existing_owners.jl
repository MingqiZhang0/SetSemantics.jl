# Existing owner sanity checks on the unchanged base; not BIND-13 repair qualification.
using Test, SetSemantics
repo=normpath(joinpath(@__DIR__,"..",".."))
for owner in ("scoped_binder_provenance.jl","bind11_normalization.jl","bind12_qualification_provenance.jl")
    @testset "$owner unchanged-base sanity" begin
        include(joinpath(repo,"test","hardening",owner))
    end
end