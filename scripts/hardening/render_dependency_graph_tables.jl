using TOML

const REPO_ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const MANIFEST_PATH = joinpath(REPO_ROOT, "test", "governance", "dependency_graph.toml")
const GRAPH = TOML.parsefile(MANIFEST_PATH)

cell(value) = replace(string(value), "|" => "\\|", "\n" => " ")
short_phase(id) = only(filter(phase -> phase["id"] == id, GRAPH["phase"]))["code"]
evidence_text(edge) = join((string(item["file"], " :: ", item["testset"], " [", item["lens"], "]")
    for item in edge["evidence"]), "<br>")

function render_tables()
    output = String[]
    for (title, kinds) in (("Construction dependencies", ("construction",)),
            ("Authority flows", ("authority",)), ("Forbidden flows / firewalls", ("firewall",)),
            ("Identity, replay, and state contracts", ("identity", "replay", "state")))
        push!(output, "## $title", "")
        push!(output, "| ID | Type | Producer | Consumer | Contract | Criticality | Required lenses | Evidence | Status |",
            "|---|---|---|---|---|---|---|---|---|")
        for edge in GRAPH["edge"]
            edge["type"] in kinds || continue
            producer = string(short_phase(edge["from"]), " (`", edge["from"], "`)")
            consumer = string(short_phase(edge["to"]), " (`", edge["to"], "`)")
            lenses = join(edge["required_lenses"], ", ")
            row = (edge["id"], edge["type"], producer, consumer, edge["contract"],
                edge["criticality"], lenses, evidence_text(edge), edge["status"])
            push!(output, "| " * join(cell.(row), " | ") * " |")
        end
        push!(output, "")
    end
    return join(output, "\n")
end

print(render_tables())
