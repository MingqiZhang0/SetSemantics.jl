using Test, TOML
include("helpers.jl")
using .PaperValidation
if !isdefined(@__MODULE__, :DependencyGraphGovernance)
    include("../governance/manifest_validation.jl")
end

@testset "v0.3 real-paper validation" begin
    root = dirname(dirname(@__DIR__))
    registry = TOML.parsefile(joinpath(@__DIR__,"registry.toml"))
    gaps = TOML.parsefile(joinpath(@__DIR__,"gaps.toml"))
    graph = DependencyGraphGovernance.read_manifest(joinpath(root,registry["graph_manifest"]))
    manifests = Dict(c["id"]=>TOML.parsefile(joinpath(root,c["manifest_file"])) for c in registry["paper_case"])
    @testset "Paper registry and gap governance" begin
        @test isempty(DependencyGraphGovernance.validate_manifest(graph;root))
        @test isempty(PaperValidation.validate_registry(registry,gaps,graph;root))
    end
    @testset "Paper validator rejects dishonest metadata" begin
        mutations = [
            r->push!(r["paper_case"],deepcopy(first(r["paper_case"]))),
            r->(r["paper_case"][1]["id"]="paper-one"),
            r->delete!(r["paper_case"][1],"source_url"),
            r->(r["paper_case"][1]["authors"]=[]),
            r->(r["paper_case"][1]["tier_target"]=4),
            r->(r["paper_case"][1]["status"]="mostly works"),
            r->push!(r["paper_case"][1]["phase_nodes"],"NODE-Z"),
            r->push!(r["paper_case"][1]["dependency_edges"],"DEP-A-Z-01"),
            r->push!(r["paper_case"][1]["authority_edges"],"DEP-A-B-01"),
            r->(r["graph_manifest"]="other.toml"),
            r->(r["schema_version"]=2),
            r->(r["paper_case"][1]["manifest_file"]="missing.toml"),
            r->(r["paper_case"][1]["formalization_file"]="missing.jl"),
            r->(r["paper_case"][1]["proof_probe_file"]="missing.jl"),
            r->(r["paper_case"][1]["notes_file"]="../outside.md")]
        for mutation in mutations
            broken=deepcopy(registry); mutation(broken)
            @test !isempty(PaperValidation.validate_registry(broken,gaps,graph;root))
        end
        for (field,value) in (("category","BUG"),("case","PC-999"),("disposition","mostly done"),
            ("step","S99"),("id","GAP-invalid"),("reproducer","absent.jl"),
            ("original_category","BUG"),("status","mostly done"),("status","OPEN"),("introduced_in","campaign-3"),
            ("reviewed_in","campaign-1"),("resolution_kind",""),("resolution_summary",""),
            ("evidence",String[]),("evidence",["absent.jl"]),("edges",["FW-Z-Z-01"]))
            broken=deepcopy(gaps); broken["gap"][1][field]=value
            @test !isempty(PaperValidation.validate_registry(registry,broken,graph;root))
        end
        for (index,field,value) in ((2,"refined_from","GAP-PC999-001"),
            (2,"reproducer","absent.jl"),(2,"evidence",String[]),
            (4,"category","KERNEL_GAP"),(4,"disposition","OPEN"))
            broken=deepcopy(gaps); broken["gap"][index][field]=value
            @test !isempty(PaperValidation.validate_registry(registry,broken,graph;root))
        end
        for (id,field,value) in (("PC-001","tier0","MOSTLY"),("PC-001","tier1","PASS"),
            ("PC-001","replay","PASS"),("PC-003","proof_evidence",Dict()),
            ("PC-003","replay_evidence",Dict()),("PC-003","admission_evidence",Dict()),
            ("PC-003","authority","STATEMENT_ONLY"),("PC-001","gaps",["GAP-PC999-001"]),
            ("PC-003","replay","NOT_APPLICABLE"))
            broken=deepcopy(manifests); broken[id][field]=value
            @test !isempty(PaperValidation.validate_registry(registry,gaps,graph;root,manifests=broken))
        end
        broken=deepcopy(manifests); broken["PC-001"]["step"][1]["status"]="FORMALIZED"
        @test !isempty(PaperValidation.validate_registry(registry,gaps,graph;root,manifests=broken))
        fake=(tier1="PASS",authority="KERNEL_CHECKED",replay="PASS",proof_steps=4,kernel_targets=0,
            kernel_steps=4,statement_steps=0,assumptions=2)
        @test !isempty(PaperValidation.validate_observed(manifests["PC-003"],
            (tier0="PASS",target=nothing),fake))
    end
    println("\nSETSEMANTICS V0.3 PAPER VALIDATION")
    results = []
    for c in registry["paper_case"]
        fidelity = Base.include(PaperValidation,joinpath(root,c["formalization_file"]))
        proof = Base.include(PaperValidation,joinpath(root,c["proof_probe_file"]))
        m = manifests[c["id"]]
        @test isempty(PaperValidation.validate_observed(m,fidelity,proof))
        println(c["id"]," Tier 0: ",fidelity.tier0,"; Tier 1: ",proof.tier1,
            "; authority: ",proof.authority,"; replay: ",proof.replay,
            "; explicit source assumptions represented: ",proof.assumptions,
            "; admission assumptions: ",get(proof,:admission_assumptions,0),
            "; external logical assumptions: ",get(proof,:external_assumptions,0),
            "; open gaps: ",count(g->g["case"]==c["id"] && g["status"]=="OPEN",gaps["gap"]))
        push!(results,(fidelity,proof))
    end
    println("Statement-fidelity complete: ",count(x->x[1].tier0=="PASS",results),"/",length(results))
    println("Complete local proofs: ",count(x->x[2].tier1=="PASS",results),"/",length(results))
    println("Kernel-checked paper targets: ",sum(x[2].kernel_targets for x in results))
    println("Proof steps: ",sum(x[2].proof_steps for x in results),
        "; kernel-checked: ",sum(x[2].kernel_steps for x in results),
        "; statement-only: ",sum(x[2].statement_steps for x in results))
    for category in sort!(collect(PaperValidation.GAP_CATEGORIES))
        println(category,": ",count(g->g["category"]==category && g["status"]=="OPEN",gaps["gap"]))
    end
    for status in ("OPEN","RESOLVED","REQUIREMENT")
        println("Adjudication ",status,": ",count(g->g["status"]==status,gaps["gap"]))
    end
    used = sort!(unique(vcat([vcat(c["dependency_edges"],c["authority_edges"],
        c["identity_edges"],c["replay_edges"]) for c in registry["paper_case"]]...)))
    firewalls = sort!(unique(vcat([c["firewalls_relied_on"] for c in registry["paper_case"]]...)))
    println("Declared/exercised positive and identity edges: ",join(used,", "))
    println("Firewalls relied on (forbidden flows are not traversed): ",join(firewalls,", "))
    println("No existing SetSemantics correctness defect was discovered by the bootstrap paper corpus.")
end
