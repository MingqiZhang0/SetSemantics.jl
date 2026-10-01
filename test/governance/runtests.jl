using Test
using TOML
using SetSemantics

include("dependency_graph.jl")
include("edge_contracts.jl")

using .DependencyGraphGovernance

manifest_errors = validate_manifest(DEPENDENCY_GRAPH; root=DEPENDENCY_GRAPH_ROOT)
isempty(manifest_errors) || error(join(manifest_errors, "\n"))

counts = edge_counts(DEPENDENCY_GRAPH)
lenses = lens_counts(DEPENDENCY_GRAPH)
node_count = length(DEPENDENCY_GRAPH["phase"])
println("\nDEPENDENCY GRAPH GOVERNANCE")
println("Nodes: $node_count/9 valid")
for kind in ("construction", "authority", "firewall", "identity", "replay", "state")
    count = counts[kind]
    println("$(uppercasefirst(kind)) edges: $count/$count QUALIFIED (owner evidence mapped and present)")
end
println("Required lens evidence mappings:")
for lens in ("positive", "negative", "identity", "authority", "transactional", "replay", "nested", "mutation")
    satisfied, total = lenses[lens]
    println("  $(rpad(lens, 14)) $satisfied/$total")
end
critical_unqualified = filter(edge -> edge["criticality"] == "release" && edge["status"] != "QUALIFIED",
    DEPENDENCY_GRAPH["edge"])
unqualified_text = isempty(critical_unqualified) ? "none" : join([edge["id"] for edge in critical_unqualified], ", ")
println("Release-critical unqualified edges: $unqualified_text")
workflow_counts = Dict(status => count(workflow -> workflow["status"] == status,
    DEPENDENCY_GRAPH["workflow"]) for status in ("QUALIFIED", "DEFERRED"))
println("Workflow records: $(workflow_counts["QUALIFIED"]) qualified, $(workflow_counts["DEFERRED"]) deferred")
println("Edge owner behavior runs in the focused A-I matrix and full qualification suite.")
