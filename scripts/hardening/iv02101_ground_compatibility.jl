using SetSemantics

const IV02101_COMPAT_D = ParameterTerm("iv02101.compat.D", SetKind)
const IV02101_COMPAT_E = ParameterTerm("iv02101.compat.E", SetKind)
const IV02101_COMPAT_U = ParameterTerm("iv02101.compat.U", SetKind)
const IV02101_COMPAT_PD = ParameterTerm("iv02101.compat.pD", ObjectKind)
const IV02101_COMPAT_PE = ParameterTerm("iv02101.compat.pE", ObjectKind)
const IV02101_COMPAT_CONTEXT_D =
    FormationContext(membership_formula(IV02101_COMPAT_PD, IV02101_COMPAT_D))
const IV02101_COMPAT_CONTEXT_E =
    FormationContext(membership_formula(IV02101_COMPAT_PE, IV02101_COMPAT_E))
const IV02101_COMPAT_FAMILY = set_family(IV02101_COMPAT_D,
        IV02101_COMPAT_U; index_kind=ObjectKind, element_kind=ObjectKind) do _, _
    empty_set(IV02101_COMPAT_U)
end
const IV02101_COMPAT_MAP = formal_total_map("iv02101.compat.m",
    IV02101_COMPAT_E, IV02101_COMPAT_D)

const FAMILY_VALUE = family_value(IV02101_COMPAT_FAMILY,
    IV02101_COMPAT_PD; context=IV02101_COMPAT_CONTEXT_D)
const MAP_APPLICATION = map_apply_term(IV02101_COMPAT_MAP,
    IV02101_COMPAT_PE; context=IV02101_COMPAT_CONTEXT_E)
const MAP_PREIMAGE = map_preimage_set(IV02101_COMPAT_MAP,
    empty_set(IV02101_COMPAT_D))
const EMPTY_MEMBERSHIP = set_membership_formula(IV02101_COMPAT_PD,
    empty_set(IV02101_COMPAT_D); context=IV02101_COMPAT_CONTEXT_D)

function record_compatibility(label::String, node::Union{FormalTerm,FormalFormula})
    is_portable(node) || error("$label did not lower to portable canonical IR")
    io = IOBuffer()
    SetSemantics._write_formal_node!(io, node, 0, Ref(0))
    println(label, "_TYPE=", nameof(typeof(node)))
    println(label, "_CANONICAL_NODE_BYTES=", bytes2hex(take!(io)))
    println(label, "_SEMANTIC_DIGEST=", string(semantic_digest(node)))
end

record_compatibility("FAMILY_VALUE", FAMILY_VALUE)
record_compatibility("MAP_APPLICATION", MAP_APPLICATION)
record_compatibility("MAP_PREIMAGE", MAP_PREIMAGE)
record_compatibility("EMPTY_MEMBERSHIP", EMPTY_MEMBERSHIP)