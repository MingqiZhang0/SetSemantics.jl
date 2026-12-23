using Test
using SetSemantics

const SS = SetSemantics

function _mutate_text(bytes::Vector{UInt8}, value::AbstractString)
    result = copy(bytes)
    needle = collect(codeunits(value))
    offset = findfirst(needle, result)
    offset === nothing && error("mutation string is absent from encoded artifact")
    position = first(offset)
    result[position] = result[position] == UInt8('a') ? UInt8('b') : UInt8('a')
    return result
end

include("phase_d.jl")
