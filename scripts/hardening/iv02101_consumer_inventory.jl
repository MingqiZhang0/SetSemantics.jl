root = normpath(joinpath(@__DIR__, "..", ".."))
set_source = replace(read(joinpath(root, "src", "formal", "set_calculus.jl"), String), "\r\n" => "\n")
recipe_source = replace(read(joinpath(root, "src", "formal", "binder_recipes.jl"), String), "\r\n" => "\n")
relation_source = replace(read(joinpath(root, "src", "formal", "relation_map_calculus.jl"), String), "\r\n" => "\n")

function section(source::String, start_marker::String, stop_marker::String)
    start_hit = findfirst(start_marker, source)
    start_hit === nothing && error("missing source marker: $start_marker")
    stop_hit = findnext(stop_marker, source, last(start_hit) + 1)
    stop_hit === nothing && error("missing end marker after: $start_marker")
    return source[first(start_hit):first(stop_hit)-1]
end

function ordered(source::String, earlier::String, later::String, label::String)
    first_hit = findfirst(earlier, source)
    second_hit = findfirst(later, source)
    first_hit === nothing && error("$label missing $earlier")
    second_hit === nothing && error("$label missing $later")
    first(first_hit) < first(second_hit) ||
        error("$label requires $earlier before $later")
end

formal_family = section(set_source,
    "function family_value(family::FormalSetFamily",
    "\nend\n")
ordered(formal_family, "_requires_family_value_retention",
    "_available_formation_facts", "family_value(FormalSetFamily)")

scoped_family = section(recipe_source,
    "function family_value(f::_ScopedSetFamily",
    "\nend\n")
ordered(scoped_family, "_requires_family_value_retention",
    "_available_formation_facts", "family_value(_ScopedSetFamily)")

family_lowering = section(recipe_source,
    "Base.@nospecializeinfer function _lower_recipe",
    "elseif recipe isa _ScopedMembershipFormula")
ordered(family_lowering, "_canonicalize_term(recipe.index",
    "_reduction_formation_context", "_ScopedFamilyValue lowering")
ordered(family_lowering, "_reduction_formation_context",
    "return family_value", "_ScopedFamilyValue lowering")

relation_consumer = section(relation_source,
    "function _relation_argument_context",
    "\nend\n")
ordered(relation_consumer, "_contains_deferred_reduction_source",
    "_available_formation_facts", "relation argument consumer")

map_producer = section(relation_source,
    "function map_apply_term(",
    "\nend\n")
ordered(map_producer, "_has_contextual_source_dependencies",
    "_lower_scoped_map_application", "map_apply_term source boundary")

println("FUNCTION | INPUT | DECISION ORDER | RESULT")
println("family_value(::FormalSetFamily) | deferred structural term | retain before formation facts | FIXED")
println("family_value(::_ScopedSetFamily) | deferred structural term | retain before formation facts | FIXED")
println("_ScopedFamilyValue lowering | retained family and index | lower child, rebuild current context, then validate | FIXED")
println("map_apply_term | scoped source argument | retains contextual dependencies before lowering | SAFE PRODUCER")
println("relation argument consumer | deferred endpoint | detects deferred source before qualification | SAFE REPRESENTATION-FIRST")
println("No global formation derivation or family subsystem dispatch changes are part of this inventory.")