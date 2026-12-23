using Test
using SetSemantics

# Bring in the established runtime-bridge fixture and the real Phase I corpus
# builder without counting their existing tests as hardening assertions.
include(joinpath(@__DIR__, "..", "phase_e_bridge.jl"))
include(joinpath(@__DIR__, "..", "..", "examples",
    "phase_i_research_corpus.jl"))
include("property_fuzz.jl")
include("constitutional.jl")
