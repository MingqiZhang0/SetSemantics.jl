const RESULTS = Set(("PASS", "PARTIAL", "BLOCKED", "FAIL", "NOT_APPLICABLE"))
const STEP_STATUSES = Set(("KERNEL_CHECKED", "CHECKED_ARTIFACT", "STRUCTURED_PROOF_STEP",
    "IMPORTED_CHECKED_THEOREM", "EXPLICIT_ASSUMPTION", "STATEMENT_ONLY",
    "FORMALIZED_UNPROVED", "UNSUPPORTED", "DEFERRED", "DOMAIN_LAYER_GAP"))
const GAP_CATEGORIES = Set(("EXPRESSIVITY_GAP", "BINDER_GAP", "FORMATION_GAP",
    "PROOF_LIBRARY_GAP", "KERNEL_GAP", "ERGONOMICS_GAP", "AUTOMATION_GAP",
    "PERFORMANCE_GAP", "PORTABILITY_GAP", "IDENTITY_GAP", "DOMAIN_LAYER_GAP",
    "SOURCE_AMBIGUITY", "FIDELITY_DEVIATION", "LOGICAL_FOUNDATION_REQUIREMENT"))
const DISPOSITIONS = Set(("OPEN", "CONFIRMED_CORE_GAP", "CONFIRMED_UPPER_LAYER_GAP",
    "PROOF_LIBRARY_CANDIDATE", "ERGONOMICS_CANDIDATE", "AUTOMATION_CANDIDATE",
    "DEFERRED", "NOT_REPRODUCIBLE", "RESOLVED", "FOUNDATION_REQUIREMENT"))

"Resolve committed evidence paths without allowing escape from the repository."
function evidence_path(root, value)
    value isa String || return nothing
    isabspath(value) && return nothing
    path = normpath(joinpath(root, split(replace(value, '\\'=>'/'), '/')...))
    startswith(relpath(path, root), "..") && return nothing
    isfile(path) ? path : nothing
end

"Validate metadata; actual proof/replay completion is checked against executable results."
function validate_registry(registry, gaps, graph; root, manifests=nothing)
    errors = String[]
    get(registry,"schema_version",nothing) == 1 || push!(errors,"unsupported registry schema")
    get(gaps,"schema_version",nothing) == 1 || push!(errors,"unsupported gap schema")
    get(registry,"graph_manifest","") == "test/governance/dependency_graph.toml" ||
        push!(errors,"noncanonical dependency graph")
    cases = get(registry,"paper_case",[])
    ids = [get(c,"id","") for c in cases]
    length(unique(ids)) == length(ids) || push!(errors,"duplicate PaperCase ID")
    edges = Dict(e["id"]=>e for e in graph["edge"])
    nodes = Set(p["id"] for p in graph["phase"])
    gap_ids = [get(g,"id","") for g in get(gaps,"gap",[])]
    length(unique(gap_ids)) == length(gap_ids) || push!(errors,"duplicate gap ID")
    for g in get(gaps,"gap",[])
        occursin(r"^GAP-PC[0-9]{3}-[0-9]{3}$",get(g,"id","")) || push!(errors,"malformed gap ID")
        get(g,"case","") in ids || push!(errors,"unknown gap PaperCase")
        get(g,"category","") in GAP_CATEGORIES || push!(errors,"invalid gap category")
        get(g,"disposition","") in DISPOSITIONS || push!(errors,"invalid gap disposition")
        get(g,"original_category","") in GAP_CATEGORIES || push!(errors,"invalid original category")
        get(g,"status","") in ("OPEN","RESOLVED","REQUIREMENT") || push!(errors,"invalid gap status")
        introduced=get(g,"introduced_in",""); reviewed=get(g,"reviewed_in","")
        introduced in ("campaign-1","campaign-2","campaign-4") && reviewed in ("campaign-2","campaign-4") ||
            push!(errors,"invalid campaign lineage")
        get(g,"status","")=="RESOLVED" &&
            (get(g,"disposition","")!="RESOLVED" || isempty(get(g,"resolution_kind","")) ||
             isempty(get(g,"resolution_summary",""))) && push!(errors,"resolved gap needs resolution")
        get(g,"disposition","")=="RESOLVED" && get(g,"status","")!="RESOLVED" &&
            push!(errors,"resolved disposition needs resolved status")
        get(g,"disposition","")=="CONFIRMED_CORE_GAP" && get(g,"status","")!="OPEN" &&
            push!(errors,"core candidate must be open")
        get(g,"status","")=="REQUIREMENT" &&
            (get(g,"category","")!="LOGICAL_FOUNDATION_REQUIREMENT" ||
             get(g,"disposition","")!="FOUNDATION_REQUIREMENT") && push!(errors,"invalid foundation requirement")
        evidence=get(g,"evidence",[])
        isempty(evidence) && push!(errors,"missing adjudication evidence")
        for path in evidence
            evidence_path(root,path) === nothing && push!(errors,"invalid adjudication evidence")
        end
        parent=get(g,"refined_from",nothing)
        if parent !== nothing
            any(p->p["id"]==parent && p["case"]==g["case"] &&
                p["introduced_in"]=="campaign-1",get(gaps,"gap",[])) &&
                introduced=="campaign-2" || push!(errors,"invalid refinement lineage")
        end
        for field in ("step","current_behavior","required_capability","owner","priority","workaround")
            isempty(get(g,field,"")) && push!(errors,"gap missing $field")
        end
        evidence_path(root,get(g,"reproducer",nothing)) === nothing && push!(errors,"gap reproducer missing")
        for id in get(g,"edges",[])
            haskey(edges,id) || push!(errors,"unknown gap edge $id")
        end
        get(g,"incorrect_behavior",nothing) isa Bool || push!(errors,"gap must classify incorrect behavior")
        get(g,"weakens_boundary",nothing) isa Bool || push!(errors,"gap must classify trust risk")
    end
    for c in cases
        id = get(c,"id","")
        occursin(r"^PC-[0-9]{3}$",id) || push!(errors,"malformed PaperCase ID")
        get(c,"status","") in ("ACTIVE","DEFERRED","RETIRED") || push!(errors,"invalid case status")
        get(c,"tier_target",-1) in 0:3 || push!(errors,"invalid tier")
        for field in ("title","year","venue","source_url","source_version","section","pages","why_selected","scope_summary")
            value=get(c,field,nothing)
            (value === nothing || value == "") && push!(errors,"$id missing source field $field")
        end
        isempty(get(c,"authors",[])) && push!(errors,"$id missing authors")
        isempty(get(c,"source_items",[])) && push!(errors,"$id missing source items")
        for n in get(c,"phase_nodes",[])
            n in nodes || push!(errors,"$id unknown graph node $n")
        end
        for (field, kind) in (("dependency_edges","construction"),("authority_edges","authority"),("firewalls_relied_on","firewall"),("replay_edges","replay"),("identity_edges","identity"))
            for edge in get(c,field,[])
                if !haskey(edges,edge)
                    push!(errors,"$id unknown graph edge $edge")
                elseif edges[edge]["type"] != kind
                    push!(errors,"$id wrong edge type in $field")
                elseif !(edges[edge]["from"] in c["phase_nodes"] && edges[edge]["to"] in c["phase_nodes"])
                    push!(errors,"$id edge endpoints not declared")
                end
            end
        end
        paths=Dict(field=>evidence_path(root,get(c,field,nothing)) for field in
            ("manifest_file","formalization_file","proof_probe_file","notes_file"))
        for (field,path) in paths
            path === nothing && push!(errors,"$id missing or unsafe $field")
        end
        paths["manifest_file"] === nothing && continue
        m = manifests === nothing ? TOML.parsefile(paths["manifest_file"]) : get(manifests,id,Dict())
        get(m,"id","") == id || push!(errors,"case manifest ID mismatch")
        for tier in ("tier0","tier1","replay")
            get(m,tier,"") in RESULTS || push!(errors,"$id invalid result $tier")
        end
        get(m,"authority","") in STEP_STATUSES || push!(errors,"$id invalid authority status")
        get(m,"replay_required",nothing) isa Bool || push!(errors,"$id missing replay policy")
        get(m,"tier1","") == "PASS" && get(m,"replay_required",false) &&
            get(m,"replay","") != "PASS" && push!(errors,"$id required replay incomplete")
        for field in ("authority_path","formal_definitions","proof_obligations")
            isempty(get(m,field,[])) && push!(errors,"$id missing $field")
        end
        for gap in get(m,"gaps",[])
            gap in gap_ids || push!(errors,"$id unknown gap reference")
            any(g->g["id"]==gap && g["case"]==id,get(gaps,"gap",[])) || push!(errors,"foreign case gap")
        end
        steps=get(m,"step",[])
        isempty(steps) && push!(errors,"$id missing proof-step ledger")
        step_ids=[get(s,"id","") for s in steps]
        length(unique(step_ids))==length(step_ids) || push!(errors,"duplicate proof step")
        for s in steps
            get(s,"status","") in STEP_STATUSES || push!(errors,"invalid proof-step status")
            get(s,"source_role","") in ("SOURCE_EXPLICIT","SOURCE_IMPLICIT_RECONSTRUCTION") || push!(errors,"invalid source-role status")
            isempty(get(s,"operation","")) && push!(errors,"missing proof-step operation")
        end
        for g in get(gaps,"gap",[])
            g["case"]==id && !(g["step"] in step_ids) && push!(errors,"unknown gap proof step")
        end
        if get(m,"tier1","") == "PASS"
            get(m,"tier0","") == "PASS" || push!(errors,"Tier 1 needs faithful statement")
            get(m,"authority","") == "KERNEL_CHECKED" || push!(errors,"Tier 1 lacks checked authority")
            for field in ("proof_evidence","admission_evidence")
                validate_evidence!(errors,root,get(m,field,Dict()),"$id $field")
            end
        end
        if get(m,"replay","") == "PASS"
            get(m,"tier1","") == "PASS" || push!(errors,"replay lacks completed proof")
            validate_evidence!(errors,root,get(m,"replay_evidence",Dict()),"$id replay")
        end
    end
    errors
end

function validate_evidence!(errors,root,evidence,label)
    path=evidence_path(root,get(evidence,"file",nothing))
    testset=get(evidence,"testset","")
    if path === nothing || isempty(testset) || !occursin("@testset \"$testset\"",read(path,String))
        push!(errors,"$label missing executable evidence")
    end
end

function validate_observed(manifest, fidelity, proof)
    errors=String[]
    fidelity.tier0 == manifest["tier0"] || push!(errors,"observed fidelity differs")
    for key in (:tier1,:authority,:replay)
        getproperty(proof,key) == manifest[string(key)] || push!(errors,"observed $key differs")
    end
    proof.proof_steps == length(manifest["step"]) || push!(errors,"proof-step count differs")
    proof.kernel_steps == count(s->s["status"]=="KERNEL_CHECKED",manifest["step"]) ||
        push!(errors,"kernel-step count differs")
    proof.statement_steps == count(s->s["status"]=="STATEMENT_ONLY",manifest["step"]) ||
        push!(errors,"statement-step count differs")
    proof.assumptions <= length(manifest["source_assumptions"]) ||
        push!(errors,"unrecorded source assumption")
    get(proof,:external_assumptions,0) == length(get(manifest,"imported_assumptions",[])) ||
        push!(errors,"external assumption accounting differs")
    if proof.tier1 == "PASS"
        proof.kernel_targets > 0 || push!(errors,"no observed kernel target")
        fidelity.target isa FormalFormula || push!(errors,"missing exact target")
    end
    errors
end
