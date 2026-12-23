using SetSemantics, Test

@testset "BIND-13 valid contextual reduction theorem fresh replay" begin
    root = TheorySnapshot()
    candidate = set_candidate(root, "bind13.replay.D", "D", ObjectKind)
    theory, declaration = declare_set(root, "bind13.replay.D", "D", ObjectKind,
        Tuple(assume_obligation(root, candidate, label) for
            (label, _) in required_obligations(root, candidate)))
    D = formal_symbol(declaration)
    f = formal_total_map("bind13.replay.f", D, D)
    P = forall_in(D) do x, context
        set_membership_formula(apply_term(f, x; context), empty_set(D); context)
    end
    @test P.body == BottomFormula()
    target = implies_formula(P, P)
    proof = checked_proof(theory, target, (), ProofCertificate((
        HypothesisNode(1), ImplicationIntroNode(P, 1)), 2))
    child, theorem = declare_theorem(theory, "bind13.replay.theorem",
        "Identity of a contextually well-formed proposition", target, proof)
    bytes = encode_bundle(TheoryBundle(child))
    @test encode_bundle(replay_bundle(bytes)) == bytes
    @test verification_class(theorem) === KernelChecked
    mktemp() do path, io
        write(io, bytes)
        close(io)
        code = "using SetSemantics; bytes = read(ARGS[1]); @assert encode_bundle(replay_bundle(bytes)) == bytes"
        command = `$(Base.julia_cmd()) --compile=min -O0 --compiled-modules=no --project=$(dirname(dirname(@__DIR__))) --startup-file=no -e $code $path`
        @test success(command)
    end
end

# These fresh-process owners cover BIND-02/11 replay and BIND-12 deferred syntax.
include(joinpath(@__DIR__, "..", "triage", "bind13_existing_owners.jl"))
include(joinpath(@__DIR__, "..", "..", "test", "hardening", "bind13_structural_authority.jl"))
