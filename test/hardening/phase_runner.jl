if length(ARGS) != 1 || uppercase(ARGS[1]) ∉ ("A", "B", "C", "D", "E", "F", "G", "H", "I")
    error("usage: julia test/hardening/phase_runner.jl A|B|C|D|E|F|G|H|I")
end
ENV["SETSEMANTICS_FOCUSED_PHASE"] = uppercase(ARGS[1])
include(joinpath(@__DIR__, "..", "runtests.jl"))
