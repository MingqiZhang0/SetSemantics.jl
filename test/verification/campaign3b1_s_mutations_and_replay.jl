using Test
using SetSemantics

const SS = SetSemantics
const JULIA_BIN = joinpath(Sys.BINDIR, "julia" * (Sys.iswindows() ? ".exe" : ""))
const REPO_ROOT = normpath(joinpath(@__DIR__, "..", ".."))

function _canonical_ir_bytes(node::SS._FormalIRNode)
    io = IOBuffer()
    SS._wformal(io, node)
    return take!(io)
end

function _classify_mutant_run(cmd::Cmd)
    out_buf = IOBuffer()
    err_buf = IOBuffer()
    proc = run(ignorestatus(pipeline(cmd; stdout=out_buf, stderr=err_buf)))
    out_str = String(take!(out_buf))
    err_str = String(take!(err_buf))
    combined = out_str * "\n" * err_str
    if proc.exitcode == 0
        return (killed=false, class=:survived, exitcode=0, snippet="")
    elseif occursin("Test Failed", combined) || occursin("Error During Test", combined) ||
            occursin("Some tests did not pass", combined)
        return (killed=true, class=:test_failure, exitcode=proc.exitcode,
            snippet=first(combined, 300))
    elseif occursin("LoadError", combined) || occursin("syntax:", combined) ||
            occursin("UndefVarError", combined)
        return (killed=true, class=:compile_or_load_error, exitcode=proc.exitcode,
            snippet=first(combined, 300))
    else
        return (killed=true, class=:other_error, exitcode=proc.exitcode,
            snippet=first(combined, 300))
    end
end

@testset "Campaign 3B1-S: Fresh-Process Replay & Real Production Source Mutations" begin
    # -----------------------------------------------------------------------
    # 1. True Cross-Process Fresh Replay (Ordinary Carrier via TheoryBundle)
    #    Verifies BOTH semantic_digest AND exact byte-for-byte canonical IR bytes.
    #    Note: recipe is reconstructed in process B (no standalone recipe wire codec).
    # -----------------------------------------------------------------------
    @testset "Cross-process fresh replay (digest + exact canonical IR bytes)" begin
        t0 = TheorySnapshot()
        function admit_s(th, k, n)
            c = set_candidate(th, k, n, ObjectKind)
            obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
            admit_mathematical(th, c, obs)
        end
        t1, decl_S = admit_s(t0, "s_rep", "S")
        t2, decl_U = admit_s(t1, "u_rep", "U")
        t3, decl_W = admit_s(t2, "w_rep", "W")
        S, U, W = formal_symbol(decl_S), formal_symbol(decl_U), formal_symbol(decl_W)
        cov = SS._exact_coverage_target(S, U, ObjectKind)
        t4, ax = declare_axiom(t3, "ax_rep", "Cov", cov)
        t5, thm = prove_theorem(t4, "thm_rep", "ThmCov", cov,
            (TopLevelAxiomPremise(declaration_ref(ax)),),
            ProofCertificate((HypothesisNode(1),), 1))
        sup = SS._certify_semantic_support(t5, S, U, ObjectKind, thm)
        guarded = SS._supported_forall(t5, sup) do x
            membership_formula(x, W)
        end
        expected_hex = semantic_digest(guarded).hex
        expected_bytes = _canonical_ir_bytes(guarded)
        bundle_bytes = encode_bundle(TheoryBundle(t5))

        mktempdir() do tmp
            bundle_path = joinpath(tmp, "theory.bundle")
            ir_bytes_path = joinpath(tmp, "expected_guarded_ir.bin")
            write(bundle_path, bundle_bytes)
            write(ir_bytes_path, expected_bytes)
            child_script = joinpath(tmp, "replay_child.jl")
            write(child_script, """
            using SetSemantics
            const SS = SetSemantics
            bytes = read($(repr(bundle_path)))
            expected_ir = read($(repr(ir_bytes_path)))
            replayed_t5 = replay_bundle(bytes).theory
            entries = theory_entries(replayed_t5)
            decl_S = only([e.declaration for e in entries if semantic_key(e.declaration) == "s_rep"])
            decl_U = only([e.declaration for e in entries if semantic_key(e.declaration) == "u_rep"])
            decl_W = only([e.declaration for e in entries if semantic_key(e.declaration) == "w_rep"])
            thm = only([e.declaration for e in entries if semantic_key(e.declaration) == "thm_rep"])
            S, U, W = formal_symbol(decl_S), formal_symbol(decl_U), formal_symbol(decl_W)
            recipe = SS._SupportReplayRecipe(
                SS._SUPPORT_REPLAY_SCHEMA,
                SS._SUPPORT_REPLAY_VERSION,
                S, U, ObjectKind, :atomic, true,
                replayed_t5.digest, replayed_t5.profile.digest,
                declaration_ref(thm),
                SemanticDigest($(repr(expected_hex))))
            res = SS._replay_support_recipe(replayed_t5, recipe, x -> membership_formula(x, W))
            io = IOBuffer()
            SS._wformal(io, res.guarded_formula)
            replayed_ir = take!(io)
            println("REPLAY_DIGEST=", semantic_digest(res.guarded_formula).hex)
            println("EXACT_IR_BYTES_MATCH=", replayed_ir == expected_ir)
            println("EXACT_IR_BYTE_LEN=", length(replayed_ir))
            """)
            out = read(`$JULIA_BIN --project=$REPO_ROOT $child_script`, String)
            @test occursin("REPLAY_DIGEST=$expected_hex", out)
            @test occursin("EXACT_IR_BYTES_MATCH=true", out)
            @test occursin("EXACT_IR_BYTE_LEN=$(length(expected_bytes))", out)
        end
    end

    # -----------------------------------------------------------------------
    # 2. Real Production Source Mutations (Isolated Copy + Pristine Control)
    #    Captures stdout/stderr and classifies each kill explicitly.
    # -----------------------------------------------------------------------
    @testset "Real production source mutations (pristine control + 11 classified mutants)" begin
        src_rel = joinpath("src", "theory", "certified_semantic_support.jl")
        orig_src = replace(read(joinpath(REPO_ROOT, src_rel), String), "\r\n" => "\n")

        mutants = [
            # Original 7 mutants
            ("M1_skip_exact_coverage_target",
                "_ir_equal(statement(evidence), expected_target) &&\n            semantic_digest(statement(evidence)) == expected_digest ||\n            throw(ArgumentError(\"coverage theorem statement does not match exact coverage target\"))",
                "nothing # mutated"),
            ("M4_drop_universal_guard",
                "domain = _SemanticDomain(support.semantic_set, support.support_carrier,\n        support.element_kind, support.guard_kind)\n    return _semantic_domain_quantifier(body_builder, domain, true; name, context)",
                "domain = _SemanticDomain(support.semantic_set, support.support_carrier,\n        support.element_kind, :none)\n    return _semantic_domain_quantifier(body_builder, domain, true; name, context)"),
            ("M5_drop_existential_guard",
                "domain = _SemanticDomain(support.semantic_set, support.support_carrier,\n        support.element_kind, support.guard_kind)\n    return _semantic_domain_quantifier(body_builder, domain, false; name, context)",
                "domain = _SemanticDomain(support.semantic_set, support.support_carrier,\n        support.element_kind, :none)\n    return _semantic_domain_quantifier(body_builder, domain, false; name, context)"),
            ("M6_skip_carrier_authority",
                "_is_core_formation_domain(carrier) || throw(ArgumentError(\n        \"support carrier must be a core formation domain\"))\n    _require_formation_domain(carrier)",
                "return nothing # mutated"),
            ("M7_skip_checking_theory_digest",
                "support.checking_theory_digest == theory.digest || throw(ArgumentError(\n        \"stale or foreign support view: checking theory digest mismatch; rebind explicitly\"))",
                "nothing # mutated"),
            ("M8_skip_rif_qualification",
                "_has_formation_fact(facts, transported) || throw(ArgumentError(\n            \"RIF membership requirement not satisfied in current formation context\"))",
                "nothing # mutated"),
            ("M10_skip_replay_version_check",
                "recipe.version == _SUPPORT_REPLAY_VERSION || throw(PortableArtifactVersionError(\n        Int(recipe.version)))",
                "nothing # mutated"),
            # 4 Closure mutants for S-C01..S-C04
            ("M_SC01_double_invoke_guard",
                "guard_formula = _canonicalize_family_index_guard(index_domain,\n        descriptor.index_kind, index_guard)\n    target = _exact_family_coverage_target_from_guard(descriptor, index_domain,\n        support_carrier, element_kind, guard_formula)",
                "target = _exact_family_coverage_target(descriptor, index_domain,\n        support_carrier, element_kind; index_guard)\n    guard_formula = _canonicalize_family_index_guard(index_domain,\n        descriptor.index_kind, index_guard)"),
            ("M_SC02_skip_origin_dep_check",
                "index_entry = _validate_rif_descriptor_dependencies(origin_theory, checking_theory, descriptor)",
                "index_entry = _entry_for(checking_theory, descriptor.index_carrier)"),
            ("M_SC03_allow_unbridged_phase_f",
                ("guard_kind === :atomic ||\n            throw(ArgumentError(\"guard_kind must be :atomic (guard_kind=:phase_f is deferred to F-axis until a checked membership bridge exists)\"))" =>
                 "guard_kind === :atomic || guard_kind === :phase_f || throw(ArgumentError(\"bad\"))",
                 "if guard_kind === :phase_f\n        throw(ArgumentError(\n            \"guard_kind=:phase_f is not supported for certified semantic support without a checked membership bridge; deferred to F-axis\"))" =>
                 "if guard_kind === :phase_f\n        nothing")),
            ("M_SC04_drop_transitive_provenance",
                "_provenance_proof!(theory, evidence, seen, definitions, theorems,\n            axioms, assumptions, obligation_proofs)",
                "nothing # mutated"),
        ]

        mktempdir() do tmp
            copy_root = joinpath(tmp, "SetSemanticsCopy")
            mkdir(copy_root)
            cp(joinpath(REPO_ROOT, "Project.toml"), joinpath(copy_root, "Project.toml"))
            cp(joinpath(REPO_ROOT, "src"), joinpath(copy_root, "src"))
            cp(joinpath(REPO_ROOT, "test"), joinpath(copy_root, "test"))

            runner_path = joinpath(copy_root, "run_s_suite.jl")
            write(runner_path, """
            include(joinpath(@__DIR__, "test", "hardening", "campaign3b1_s_certified_support_tests.jl"))
            include(joinpath(@__DIR__, "test", "hardening", "campaign3b1_s_closure_tests.jl"))
            """)

            # Pristine control must pass
            pristine_cmd = `$JULIA_BIN --project=$copy_root --startup-file=no $runner_path`
            pristine_res = _classify_mutant_run(pristine_cmd)
            @test !pristine_res.killed
            @test pristine_res.class === :survived

            killed_by_test = 0
            for item in mutants
                name = item[1]
                mutated = orig_src
                if length(item) == 3
                    target, replacement = item[2], item[3]
                    @test occursin(target, orig_src)
                    mutated = replace(mutated, target => replacement; count=1)
                else
                    for (target, replacement) in item[2]
                        @test occursin(target, orig_src)
                        mutated = replace(mutated, target => replacement; count=1)
                    end
                end
                @test mutated != orig_src
                write(joinpath(copy_root, src_rel), mutated)
                res = _classify_mutant_run(pristine_cmd)
                # Restore immediately
                write(joinpath(copy_root, src_rel), orig_src)
                if res.killed && res.class === :test_failure
                    killed_by_test += 1
                end
                println("MUTANT ", name, ": ", res.killed ? "KILLED" : "SURVIVED",
                    " class=", res.class, " (exit=", res.exitcode, ")")
                @test res.killed
                @test res.class === :test_failure
            end
            @test killed_by_test == length(mutants)
        end
    end
end
