@testset "Independent Finite Oracle & Fresh-Process TheoryBundle Replay" begin
    # 1. Independent finite mathematical models (sanity check of definitions & counterexamples,
    #    NOT used as a substitute for abstract group proofs)
    function _is_assoc(elems, op)
        all(op(op(a, b), c) == op(a, op(b, c)) for a in elems, b in elems, c in elems)
    end
    function _has_identity(elems, op)
        any(all(op(e, a) == a && op(a, e) == a for a in elems) for e in elems)
    end
    function _is_group(elems, op)
        _is_assoc(elems, op) || return false
        es = [e for e in elems if all(op(e, a) == a && op(a, e) == a for a in elems)]
        length(es) == 1 || return false
        e = only(es)
        return all(any(op(a, b) == e && op(b, a) == e for b in elems) for a in elems)
    end

    # Finite abelian group: (Z_3, + mod 3)
    Z3 = [0, 1, 2]
    add3(a, b) = mod(a + b, 3)
    @test _is_group(Z3, add3)

    # Finite non-abelian group: S_3
    S3 = [(1,2,3), (1,3,2), (2,1,3), (2,3,1), (3,1,2), (3,2,1)]
    comp_perm(p, q) = (p[q[1]], p[q[2]], p[q[3]])
    @test _is_group(S3, comp_perm)
    @test comp_perm((1,3,2), (2,1,3)) != comp_perm((2,1,3), (1,3,2))

    # Monoid that is NOT a group: (Z_3, * mod 3)
    mul3(a, b) = mod(a * b, 3)
    @test _is_assoc(Z3, mul3)
    @test _has_identity(Z3, mul3)
    @test !_is_group(Z3, mul3)

    # Non-associative magma: (Z_3, - mod 3)
    sub3(a, b) = mod(a - b, 3)
    @test !_is_assoc(Z3, sub3)

    # Non-homomorphism counterexample: f(x) = mod(x + 1, 3) on (Z_3, +)
    bad_f(x) = mod(x + 1, 3)
    @test !all(bad_f(add3(a, b)) == add3(bad_f(a), bad_f(b)) for a in Z3, b in Z3)

    # 2. Portable TheoryBundle (Tags 1-9) + Fresh-Process Replay
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G_car = algebraic_carrier(t0, "Replay.G", "Group G")
    t2, opG   = binary_operation(t1, G_car, "Replay.opG", "Op G")
    mG        = magma(G_car, opG)
    t3, thm_id = prove_identity_uniqueness(t2, mG)
    t4, sgG   = declare_semigroup(t3, mG, "Replay.sgG", "SG G")
    t5, monG  = declare_monoid(t4, sgG, "Replay.monG", "Mon G")
    t6, thm_inv = prove_inverse_uniqueness(t5, monG)
    t7, grpG  = declare_group(t6, monG, "Replay.grpG", "Grp G")
    t8, thm_lcan = prove_left_cancellation(t7, grpG)

    bundle = TheoryBundle(t8)
    bytes = encode_bundle(bundle)
    expected_digest = string(theory_digest(t8))

    # In-process replay
    replayed_inproc = replay_bundle(bytes).theory
    @test string(theory_digest(replayed_inproc)) == expected_digest

    # Fresh-process replay in an independent Julia subprocess
    mktempdir() do tmpdir
        bundle_path = joinpath(tmpdir, "algebra_phase1.bundle")
        write(bundle_path, bytes)
        script = """
        using SetSemantics
        bytes = read($(repr(bundle_path)))
        res = replay_bundle(bytes)
        t = res.theory
        println("DIGEST=", theory_digest(t))
        for k in ("Replay.G.identity_uniqueness", "Replay.G.inverse_uniqueness", "Replay.G.left_cancellation")
            d = only(filter(x -> semantic_key(x) == k, declarations(t)))
            println(k, "=", verification_class(d))
        end
        """
        proj = Base.active_project()
        cmd = `$(Base.julia_cmd()) --project=$proj --startup-file=no -e $script`
        out = read(cmd, String)
        @test occursin("DIGEST=$(expected_digest)", out)
        @test occursin("Replay.G.identity_uniqueness=KernelChecked", out)
        @test occursin("Replay.G.inverse_uniqueness=KernelChecked", out)
        @test occursin("Replay.G.left_cancellation=KernelChecked", out)
    end
end
