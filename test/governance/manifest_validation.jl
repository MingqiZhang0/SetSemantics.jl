module DependencyGraphGovernance

using TOML

export read_manifest, validate_manifest, edge_counts, lens_counts, construction_acyclic

const EDGE_TYPES = Set(("construction", "authority", "firewall", "identity", "replay", "state"))
const LENSES = Set(("positive", "negative", "identity", "authority", "transactional", "replay", "nested", "mutation"))
const EDGE_ID = r"^(DEP|AUTH|FW|ID|REPLAY|STATE)-[A-I]-[A-I]-[0-9]{2}$"
const STATUS_VALUES = Set(("QUALIFIED", "PARTIALLY_QUALIFIED", "UNQUALIFIED", "NOT_APPLICABLE", "DEFERRED"))

read_manifest(path::AbstractString) = TOML.parsefile(path)

_string(value) = value isa AbstractString ? String(value) : ""
_items(value) = value isa AbstractVector ? value : Any[]

"Return structural and evidence-reference errors for one parsed graph manifest."
function validate_manifest(manifest::AbstractDict; root::AbstractString=pwd())
    errors = String[]
    phases = _items(get(manifest, "phase", nothing))
    edges = _items(get(manifest, "edge", nothing))
    workflows = _items(get(manifest, "workflow", nothing))
    findings = _items(get(manifest, "finding", nothing))
    mutations = _items(get(manifest, "mutation", nothing))

    phase_ids = Set{String}()
    phase_codes = Set{String}()
    for (index, phase) in enumerate(phases)
        id = _string(get(phase, "id", nothing))
        code = _string(get(phase, "code", nothing))
        if isempty(id)
            push!(errors, "phase[$index] has no stable id")
        elseif id in phase_ids
            push!(errors, "duplicate phase id $id")
        else
            push!(phase_ids, id)
        end
        id == "NODE-" * code || push!(errors, "phase $id must use stable NODE-<code> identity")
        code in ("A", "B", "C", "D", "E", "F", "G", "H", "I") ||
            push!(errors, "phase $id has unknown code $code")
        code in phase_codes && push!(errors, "duplicate phase code $code")
        push!(phase_codes, code)
        isempty(_string(get(phase, "name", nothing))) &&
            push!(errors, "phase $id has no name")
        isempty(_string(get(phase, "description", nothing))) &&
            push!(errors, "phase $id has no description")
    end
    phase_codes == Set(("A", "B", "C", "D", "E", "F", "G", "H", "I")) ||
        push!(errors, "phase table must define each phase A through I exactly once")

    lens_ids = Set{String}()
    for (index, lens_entry) in enumerate(_items(get(manifest, "lens", nothing)))
        id = _string(get(lens_entry, "id", nothing))
        id in lens_ids && push!(errors, "duplicate lens id $id")
        push!(lens_ids, id)
        id in LENSES || push!(errors, "lens[$index] has unknown id $id")
        isempty(_string(get(lens_entry, "meaning", nothing))) && push!(errors, "lens $id has no meaning")
    end
    lens_ids == LENSES || push!(errors, "lens definitions must define the standardized lens set exactly")

    edge_ids = Set{String}()
    edge_by_id = Dict{String,Any}()
    for (index, edge) in enumerate(edges)
        id = _string(get(edge, "id", nothing))
        if isempty(id)
            push!(errors, "edge[$index] has no id")
        elseif id in edge_ids
            push!(errors, "duplicate edge id $id")
        else
            push!(edge_ids, id)
            edge_by_id[id] = edge
        end
        occursin(EDGE_ID, id) || push!(errors, "edge $id has an invalid stable id")

        kind = _string(get(edge, "type", nothing))
        kind in EDGE_TYPES || push!(errors, "edge $id has unknown type $kind")
        expected_prefix = Dict("construction" => "DEP", "authority" => "AUTH", "firewall" => "FW",
            "identity" => "ID", "replay" => "REPLAY", "state" => "STATE")
        get(expected_prefix, kind, "") == first(split(id, '-')) ||
            push!(errors, "edge $id prefix does not match type $kind")
        from = _string(get(edge, "from", nothing))
        to = _string(get(edge, "to", nothing))
        from in phase_ids || push!(errors, "edge $id references unknown producer phase $from")
        to in phase_ids || push!(errors, "edge $id references unknown consumer phase $to")
        from == to && isempty(_string(get(edge, "self_edge_rationale", nothing))) &&
            push!(errors, "edge $id is a self-edge without justification")
        isempty(strip(_string(get(edge, "contract", nothing)))) &&
            push!(errors, "edge $id has empty contract text")
        isempty(_string(get(edge, "rationale", nothing))) &&
            push!(errors, "edge $id has no rationale")
        criticality = _string(get(edge, "criticality", nothing))
        criticality in ("release", "supporting", "deferred") ||
            push!(errors, "edge $id has unknown criticality $criticality")
        status = _string(get(edge, "status", nothing))
        status in STATUS_VALUES || push!(errors, "edge $id has unknown status $status")
        criticality == "release" && status != "QUALIFIED" &&
            push!(errors, "release-critical edge $id is not QUALIFIED (status $status)")
        kind == "firewall" && get(edge, "flow", "") != "forbidden" &&
            push!(errors, "firewall edge $id must declare flow = forbidden")

        required = _items(get(edge, "required_lenses", nothing))
        isempty(required) && push!(errors, "edge $id has no required lenses")
        seen_required = Set{String}()
        for lens_value in required
            lens = _string(lens_value)
            lens in LENSES || push!(errors, "edge $id has unknown required lens $lens")
            lens in seen_required && push!(errors, "edge $id repeats required lens $lens")
            push!(seen_required, lens)
        end
        deferred = Set(_string(value) for value in _items(get(edge, "deferred_lenses", nothing)))
        not_applicable = Set(_string(value) for value in _items(get(edge, "not_applicable_lenses", nothing)))
        for lens in union(deferred, not_applicable)
            lens in LENSES || push!(errors, "edge $id classifies unknown lens $lens")
            lens in seen_required && push!(errors, "edge $id both requires and defers/omits lens $lens")
        end
        !isempty(intersect(deferred, not_applicable)) &&
            push!(errors, "edge $id both defers and marks not-applicable the same lens")
        union(seen_required, deferred, not_applicable) == LENSES ||
            push!(errors, "edge $id must classify every standardized lens as required, deferred, or not applicable")

        evidence = _items(get(edge, "evidence", nothing))
        evidenced_lenses = Set{String}()
        for (evidence_index, item) in enumerate(evidence)
            file = _string(get(item, "file", nothing))
            testset = _string(get(item, "testset", nothing))
            lens = _string(get(item, "lens", nothing))
            isempty(file) && push!(errors, "edge $id evidence[$evidence_index] has no file")
            isempty(testset) && push!(errors, "edge $id evidence[$evidence_index] has no test identifier")
            lens in LENSES || push!(errors, "edge $id evidence[$evidence_index] has unknown lens $lens")
            lens in seen_required || push!(errors, "edge $id evidence declares unrequired lens $lens")
            isempty(file) && continue
            path = normpath(joinpath(root, split(replace(file, '\\' => '/'), '/')...))
            if !isfile(path)
                push!(errors, "edge $id evidence file does not exist: $file")
                continue
            end
            source = read(path, String)
            if !isempty(testset) && !occursin("\"" * testset * "\"", source)
                push!(errors, "edge $id evidence test identifier is missing from $file: $testset")
            end
            if !isempty(testset) && !occursin("@testset \"" * testset * "\"", source)
                push!(errors, "edge $id evidence target is not a named Julia testset in $file: $testset")
            end
            push!(evidenced_lenses, lens)
        end
        for lens in required
            name = _string(lens)
            name in evidenced_lenses || push!(errors, "release edge $id has no evidence for required lens $name")
        end
        criticality == "release" && isempty(evidence) &&
            push!(errors, "release-critical edge $id has no executable evidence")
    end

    workflow_ids = Set{String}()
    for (index, workflow) in enumerate(workflows)
        id = _string(get(workflow, "id", nothing))
        if isempty(id)
            push!(errors, "workflow[$index] has no id")
        elseif id in workflow_ids
            push!(errors, "duplicate workflow id $id")
        else
            push!(workflow_ids, id)
        end
        isempty(_string(get(workflow, "description", nothing))) &&
            push!(errors, "workflow $id has no description")
        path_edges = _items(get(workflow, "edges", nothing))
        isempty(path_edges) && push!(errors, "workflow $id has no edges")
        for edge_id_value in path_edges
            edge_id = _string(edge_id_value)
            haskey(edge_by_id, edge_id) || push!(errors, "workflow $id references unknown edge $edge_id")
        end
        status = _string(get(workflow, "status", nothing))
        status in STATUS_VALUES ||
            push!(errors, "workflow $id has unknown status $status")
        evidence_file = _string(get(workflow, "evidence_file", nothing))
        evidence_testset = _string(get(workflow, "evidence_testset", nothing))
        isempty(evidence_file) && push!(errors, "workflow $id has no evidence file")
        isempty(evidence_testset) && push!(errors, "workflow $id has no evidence testset")
        if !isempty(evidence_file)
            path = normpath(joinpath(root, split(replace(evidence_file, '\\' => '/'), '/')...))
            if !isfile(path)
                push!(errors, "workflow $id evidence file does not exist: $evidence_file")
            elseif !occursin("@testset \"" * evidence_testset * "\"", read(path, String))
                push!(errors, "workflow $id evidence testset is missing from $evidence_file: $evidence_testset")
            end
        end
    end

    theorem_targets = Dict{String,Any}()
    for theorem in _items(get(manifest, "theorem_status", nothing))
        id = _string(get(theorem, "id", nothing))
        haskey(theorem_targets, id) && push!(errors, "duplicate theorem status $id")
        theorem_targets[id] = theorem
        status = _string(get(theorem, "status", nothing))
        proof_status = _string(get(theorem, "proof_status", nothing))
        if id in ("G-THM-01", "G-THM-02", "G-THM-03")
            (status == "KERNEL_CHECKED" && proof_status == "KERNEL_CHECKED") ||
                push!(errors, "$id must remain kernel checked")
        elseif id in ("G-THM-04", "G-THM-05", "G-THM-06")
            (status == "STATEMENT_ONLY" && proof_status == "DEFERRED") ||
                push!(errors, "$id must remain statement-only with proof deferred")
        end
        file = _string(get(theorem, "evidence", nothing))
        testset = _string(get(theorem, "testset", nothing))
        path = normpath(joinpath(root, split(replace(file, '\\' => '/'), '/')...))
        if !isfile(path)
            push!(errors, "theorem target $id evidence file does not exist: $file")
        elseif !occursin("@testset \"" * testset * "\"", read(path, String))
            push!(errors, "theorem target $id evidence testset is missing from $file: $testset")
        end
    end
    Set(keys(theorem_targets)) == Set(("G-THM-01", "G-THM-02", "G-THM-03", "G-THM-04", "G-THM-05", "G-THM-06")) ||
        push!(errors, "theorem status table must preserve G-THM-01 through G-THM-06")

    for finding in findings
        id = _string(get(finding, "id", nothing))
        targets = _items(get(finding, "edges", nothing))
        isempty(targets) && push!(errors, "finding $id has no mapped graph edges")
        for edge_id_value in targets
            edge_id = _string(edge_id_value)
            haskey(edge_by_id, edge_id) || push!(errors, "finding $id references unknown edge $edge_id")
        end
    end

    for mutation in mutations
        id = _string(get(mutation, "id", nothing))
        file = _string(get(mutation, "file", nothing))
        testset = _string(get(mutation, "testset", nothing))
        path = normpath(joinpath(root, split(replace(file, '\\' => '/'), '/')...))
        isfile(path) || push!(errors, "mutation $id evidence file does not exist: $file")
        if isfile(path)
            source = read(path, String)
            occursin("@testset \"" * testset * "\"", source) ||
                push!(errors, "mutation $id owner testset is missing from $file: $testset")
        end
        targets = _items(get(mutation, "edges", nothing))
        isempty(targets) && push!(errors, "mutation $id has no mapped graph edges")
        for edge_id_value in targets
            edge_id = _string(edge_id_value)
            haskey(edge_by_id, edge_id) || push!(errors, "mutation $id references unknown edge $edge_id")
        end
    end

    return errors
end

function edge_counts(manifest::AbstractDict)
    counts = Dict(kind => 0 for kind in EDGE_TYPES)
    for edge in _items(get(manifest, "edge", nothing))
        kind = _string(get(edge, "type", nothing))
        haskey(counts, kind) && (counts[kind] += 1)
    end
    return counts
end

function lens_counts(manifest::AbstractDict)
    counts = Dict(lens => [0, 0] for lens in LENSES)
    for edge in _items(get(manifest, "edge", nothing))
        required = Set(_string(value) for value in _items(get(edge, "required_lenses", nothing)))
        evidence = Set(_string(get(item, "lens", nothing)) for item in _items(get(edge, "evidence", nothing)))
        for lens in required
            haskey(counts, lens) || continue
            counts[lens][2] += 1
            lens in evidence && (counts[lens][1] += 1)
        end
    end
    return counts
end

function construction_acyclic(manifest::AbstractDict)
    nodes = Set(_string(get(phase, "id", nothing)) for phase in _items(get(manifest, "phase", nothing)))
    indegree = Dict(node => 0 for node in nodes)
    adjacency = Dict(node => String[] for node in nodes)
    for edge in _items(get(manifest, "edge", nothing))
        _string(get(edge, "type", nothing)) == "construction" || continue
        from = _string(get(edge, "from", nothing))
        to = _string(get(edge, "to", nothing))
        haskey(indegree, from) && haskey(indegree, to) || continue
        push!(adjacency[from], to)
        indegree[to] += 1
    end
    queue = [node for node in nodes if indegree[node] == 0]
    visited = 0
    while !isempty(queue)
        node = pop!(queue)
        visited += 1
        for child in adjacency[node]
            indegree[child] -= 1
            indegree[child] == 0 && push!(queue, child)
        end
    end
    return visited == length(nodes)
end

end # module DependencyGraphGovernance
