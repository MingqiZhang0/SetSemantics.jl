using Test
using TOML

include("manifest_validation.jl")
using .DependencyGraphGovernance

const DEPENDENCY_GRAPH_ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const DEPENDENCY_GRAPH_PATH = joinpath(@__DIR__, "dependency_graph.toml")
const DEPENDENCY_GRAPH = read_manifest(DEPENDENCY_GRAPH_PATH)

@testset "Dependency graph manifest and evidence registry" begin
    @test isempty(validate_manifest(DEPENDENCY_GRAPH; root=DEPENDENCY_GRAPH_ROOT))
    @test length(DEPENDENCY_GRAPH["phase"]) == 9
    @test length(Set(phase["id"] for phase in DEPENDENCY_GRAPH["phase"])) == 9
    @test construction_acyclic(DEPENDENCY_GRAPH)
    @test isempty(setdiff(Set(("construction", "authority", "firewall", "identity", "replay", "state")),
        Set(edge["type"] for edge in DEPENDENCY_GRAPH["edge"])))
    @test length(DEPENDENCY_GRAPH["mutation"]) == 9
    @test length(TOML.parsefile(joinpath(DEPENDENCY_GRAPH_ROOT, "test", "hardening", "debt_ledger.toml"))["item"]) == 24
end

@testset "Dependency graph validator rejects manifest drift" begin
    function rejects(change)
        candidate = deepcopy(DEPENDENCY_GRAPH)
        change(candidate)
        @test !isempty(validate_manifest(candidate; root=DEPENDENCY_GRAPH_ROOT))
    end

    rejects(graph -> push!(graph["edge"], deepcopy(graph["edge"][1])))
    rejects(graph -> (graph["edge"][1]["to"] = "NODE-Z"))
    rejects(graph -> (graph["edge"][1]["from"] = graph["edge"][1]["to"]; delete!(graph["edge"][1], "self_edge_rationale")))
    rejects(graph -> (graph["edge"][1]["type"] = "implementation"))
    rejects(graph -> (graph["edge"][1]["required_lenses"] = ["unlisted"]))
    rejects(graph -> (graph["edge"][1]["contract"] = "   "))
    rejects(graph -> empty!(graph["edge"][1]["evidence"]))
    rejects(graph -> (graph["edge"][1]["evidence"][1]["file"] = "test/missing-governance-owner.jl"))
    rejects(graph -> (graph["edge"][1]["evidence"][1]["testset"] = "Removed owner testset"))
    rejects(graph -> filter!(item -> item["lens"] != graph["edge"][1]["required_lenses"][1], graph["edge"][1]["evidence"]))
    rejects(graph -> (graph["workflow"][1]["edges"][1] = "DEP-Z-Z-99"))
end
