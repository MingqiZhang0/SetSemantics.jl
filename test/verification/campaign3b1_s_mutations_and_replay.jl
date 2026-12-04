using Test
using SetSemantics

const SS = SetSemantics
const JULIA_BIN = joinpath(Sys.BINDIR, "julia" * (Sys.iswindows() ? ".exe" : ""))
const REPO_ROOT = normpath(joinpath(@__DIR__, "..", ".."))

@testset "Campaign 3B1-S: Fresh-Process Replay & Real Production Source Mutations" begin
    # -----------------------------------------------------------------------
    # 1. True Cross-Process Fresh Replay (Ordinary Carrier via TheoryBundle)
    # -----------------------------------------------------------------------
    @testset "Cross-process fresh replay" begin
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
        bundle_bytes = encode_bundle(TheoryBundle(t5))

        mktempdir() do tmp
            bundle_path = joinpath(tmp, "theory.bundle")
            write(bundle_path, bundle_bytes)
            child_script = joinpath(tmp, "replay_child.jl")
            write(child_script, """
            using SetSemantics
            const SS = SetSemantics
            bytes = read($(repr(bundle_path)))
            replayed_t5 = replay_bundle(bytes).theory
            # Resolve declarations from replayed theory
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
            println("REPLAY_DIGEST=", semantic_digest(res.guarded_formula).hex)
            """)
            out = read(`$JULIA_BIN --project=$REPO_ROOT $child_script`, String)
            @test occursin("REPLAY_DIGEST=$expected_hex", out)
        end
    end

    # -----------------------------------------------------------------------
    # 2. Real Production Source Mutations (Isolated Copy + Pristine Control)
    # -----------------------------------------------------------------------
    @testset "Real production source mutations (pristine control + 7 mutants)" begin
        src_rel = joinpath("src", "theory", "certified_semantic_support.jl")
        test_rel = joinpath("test", "hardening", "campaign3b1_s_certified_support_tests.jl")
        orig_src = read(joinpath(REPO_ROOT, src_rel), String)

        mutants = [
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
        ]

        mktempdir() do tmp
            copy_root = joinpath(tmp, "SetSemanticsCopy")
            mkdir(copy_root)
            cp(joinpath(REPO_ROOT, "Project.toml"), joinpath(copy_root, "Project.toml"))
            cp(joinpath(REPO_ROOT, "src"), joinpath(copy_root, "src"))
            cp(joinpath(REPO_ROOT, "test"), joinpath(copy_root, "test"))

            # Pristine control must pass
            pristine_cmd = `$JULIA_BIN --project=$copy_root $(joinpath(copy_root, test_rel))`
            pristine_proc = run(ignorestatus(pipeline(pristine_cmd; stdout=devnull, stderr=devnull)))
            @test pristine_proc.exitcode == 0

            killed = 0
            for (name, target, replacement) in mutants
                @test occursin(target, orig_src)
                mutated = replace(orig_src, target => replacement; count=1)
                @test mutated != orig_src
                write(joinpath(copy_root, src_rel), mutated)
                proc = run(ignorestatus(pipeline(pristine_cmd; stdout=devnull, stderr=devnull)))
                # Restore immediately
                write(joinpath(copy_root, src_rel), orig_src)
                is_killed = proc.exitcode != 0
                if is_killed
                    killed += 1
                end
                println("MUTANT ", name, ": ", is_killed ? "KILLED" : "SURVIVED", " (exit=", proc.exitcode, ")")
                @test is_killed
            end
            @test killed == length(mutants)
        end
    end
end
