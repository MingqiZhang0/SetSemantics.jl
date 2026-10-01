module PaperValidation
using Test, TOML, SetSemantics
include("manifest_validation.jl")

"Admit only declaration contracts; their assumptions remain visible in provenance."
function assumed_set(theory, key)
    candidate = set_candidate(theory, key, key, ObjectKind)
    evidence = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    admit_mathematical(theory, candidate, evidence)
end

function assumed_map(theory, key, source, target)
    candidate = map_candidate(theory, key, key, source, source, target)
    evidence = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    declare_map(theory, key, key, source, source, target, evidence)
end

function injection_fixture()
    theory = TheorySnapshot()
    theory, A = assumed_set(theory, "PC003.A")
    theory, B = assumed_set(theory, "PC003.B")
    theory, C = assumed_set(theory, "PC003.C")
    theory, fd = assumed_map(theory, "PC003.f", A, B)
    theory, gd = assumed_map(theory, "PC003.g", B, C)
    f, g = formal_symbol(fd), formal_symbol(gd)
    hypothesis = AndFormula(map_injective_formula(f), map_injective_formula(g))
    conclusion = map_injective_formula(compose_maps(g, f))
    (; theory, A=formal_symbol(A), B=formal_symbol(B), C=formal_symbol(C),
        f, g, hypothesis, conclusion, target=ImpliesFormula(hypothesis, conclusion))
end

function relation_fixture()
    I = DeclaredConstantTerm("PC002.I", SetKind)
    R = formal_relation("PC002.R", I, I)
    S = formal_relation("PC002.S", I, I)
    inclusion = forall_in(I) do a, ac
        forall_in(I; context=ac) do b, bc
            implies_formula(relation_holds_formula(R, a, b; context=bc),
                relation_holds_formula(S, a, b; context=bc))
        end
    end
    # Inline the candidate relation's predicate. No opaque atomic X is assumed.
    target = forall_in(I) do a, ac
        forall_in(I; context=ac) do b, bc
            composite = exists_in(I; context=bc) do c, cc
                eq = element_equality_formula(I, c, b; formation_context=cc)
                difference = and_formula(relation_holds_formula(S, c, b; context=cc),
                    not_formula(relation_holds_formula(R, c, b; context=cc)))
                and_formula(relation_holds_formula(R, a, c; context=cc),
                    or_formula(eq, difference))
            end
            iff_formula(composite, relation_holds_formula(S, a, b; context=bc))
        end
    end
    assumptions = AndFormula(inclusion,
        AndFormula(relation_reflexive_formula(R), relation_transitive_formula(S)))
    (; I, R, S, inclusion, conclusion=target,
        target=ImpliesFormula(assumptions, target))
end

"Fresh child process rechecks the portable theorem and exact target digest."
function verify_replay(theory, theorem)
    bytes = encode_bundle(TheoryBundle(theory))
    restored = replay_bundle(bytes)
    @test encode_bundle(restored) == bytes
    @test theory_digest(restored.theory) == theory_digest(theory)
    @test verification_class(lookup(restored.theory, semantic_id(theorem))) === KernelChecked
    mktempdir() do directory
        path = joinpath(directory, "PC003.bundle")
        write(path, bytes)
        script = "using SetSemantics; b=read(ARGS[1]); r=replay_bundle(b); " *
            "t=lookup(r.theory,ARGS[2]); @assert verification_class(t)===KernelChecked; " *
            "@assert string(semantic_digest(statement(t)))==ARGS[3]; " *
            "@assert string(theory_digest(r.theory))==ARGS[4]; " *
            "@assert encode_bundle(r)==b"
        cmd = `$(Base.julia_cmd()) --startup-file=no --compiled-modules=no --project=$(dirname(dirname(@__DIR__))) -e $script $path $(semantic_id(theorem)) $(string(semantic_digest(statement(theorem)))) $(string(theory_digest(theory)))`
        @test success(addenv(cmd, "JULIA_DEPOT_PATH" => joinpath(directory, "depot"),
            "JULIA_LOAD_PATH" => "@;@stdlib"))
    end
end
end
