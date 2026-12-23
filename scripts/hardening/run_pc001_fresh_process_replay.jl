# Campaign 3B1-PC001: True Cross-Process Fresh-Process Replay (Stage PC11).
# Process A constructs A, l |-> B_l, B, proves A <= B and B <= A in the unmodified
# proof kernel, certifies A = B via Reviewed Foundation Extensionality, and writes
# a controlled test-fixture handoff file.
# Process B (a fresh Julia 1.13.1 process) independently reconstructs T0, replays
# A and B defensively from scratch, re-checks A <= B and B <= A in the unmodified
# proof kernel, re-certifies A = B, and compares exact digests and proof targets.

using Serialization
using Test

const PROJECT_DIR = abspath(joinpath(@__DIR__, "..", ".."))

if get(ENV, "PC001_REPLAY_ROLE", "") == "PROCESS_B"
    using SetSemantics
    const SS = SetSemantics
    handoff_path = ENV["PC001_REPLAY_HANDOFF"]
    data = open(deserialize, handoff_path)

    # Reconstruct T0 deterministically in fresh Process B
    t0 = TheorySnapshot()
    function _admit_s(th, k, n; kind=ObjectKind)
        c = set_candidate(th, k, n, kind)
        obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end
    function _admit_m(th, k, n, src, tgt)
        c = map_candidate(th, k, n, src, src, tgt)
        obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end
    function _admit_r(th, k, n, l, r)
        c = relation_candidate(th, k, n, l, r)
        obs = Tuple(assume_obligation(th, c, lb) for (lb, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end

    t0, decl_L = _admit_s(t0, "replay_L", "L")
    t0, decl_I = _admit_s(t0, "replay_I", "I")
    t0, decl_RJ = _admit_r(t0, "replay_RJ", "R_J", decl_L, decl_I)
    t0, decl_Sets = _admit_s(t0, "replay_Sets", "Sets"; kind=SetKind)
    t0, decl_X = _admit_m(t0, "replay_X", "X", decl_I, decl_Sets)
    L_sym, I_sym = formal_symbol(decl_L), formal_symbol(decl_I)
    RJ_sym = formal_symbol(t0, decl_RJ)
    X_sym = formal_symbol(t0, decl_X)
    idx_bwd = forall_in(I_sym; name=:i, kind=ObjectKind) do i, ctx_i
        exists_in(L_sym; name=:l, kind=ObjectKind, context=ctx_i) do l, ctx_il
            relation_formula(RJ_sym, l, i; formation_context=ctx_il)
        end
    end
    t0, ax_idx_bwd = declare_axiom(t0, "replay_idx_bwd", "IndexUnionCovering", idx_bwd)

    prov = SS._pc001_set_theory_provider()

    @testset "PC001 Process B Fresh-Process Replay" begin
        @test t0.digest == data.t0_digest
        # 1. Defensively replay left union A
        rep_A = SS._replay_foundation_family_support(
            t0, data.art_A, prov.capabilities, prov.issuers)
        @test semantic_digest(rep_A.carrier) == data.A_digest
        @test rep_A.carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER

        # 2. Defensively replay parameterized separation union B
        rep_B = SS._replay_parameterized_separation_union(
            rep_A.theory, data.art_B, prov.capabilities, prov.issuers)
        @test semantic_digest(rep_B.carrier) == data.B_digest
        @test rep_B.family.digest == data.fam_digest
        @test rep_B.carrier.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER

        # 3. Re-check A <= B and B <= A in unmodified proof kernel
        A_sym = formal_symbol(rep_A.carrier)
        B_sym = formal_symbol(rep_B.carrier)
        t3, thm_ab = SS._prove_pc001_inclusion_ab(
            rep_B.theory, L_sym, I_sym, A_sym, B_sym, RJ_sym, X_sym,
            rep_A.backward_axiom, ax_idx_bwd, rep_B.forward_axiom;
            key="replay_ab_inclusion", name="replay_A_subseteq_B")
        t4, thm_ba = SS._prove_pc001_inclusion_ba(
            t3, A_sym, B_sym, rep_B.backward_axiom, rep_A.forward_axiom;
            key="replay_ba_inclusion", name="replay_B_subseteq_A")
        @test verification_class(thm_ab) === KernelChecked
        @test verification_class(thm_ba) === KernelChecked
        @test semantic_digest(thm_ab) == data.ab_digest
        @test semantic_digest(thm_ba) == data.ba_digest

        # 4. Re-certify Extensionality A = B
        ext = SS._certify_foundation_extensional_equality(
            t4, rep_A.carrier, rep_B.carrier, thm_ab, thm_ba,
            prov.capabilities, "settheory.parameterized_separation_union.v1")
        @test ext.authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY
        @test ext.digest == data.ext_digest

        # 5. Formal TheoryBundle export remains rejected (Tag 10 deferred)
        @test_throws ArgumentError encode_bundle(TheoryBundle(t4))
    end
    println("PC001_PROCESS_B_REPLAY_PASS")
else
    using SetSemantics
    const SS = SetSemantics

    t0 = TheorySnapshot()
    function _admit_s(th, k, n; kind=ObjectKind)
        c = set_candidate(th, k, n, kind)
        obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end
    function _admit_m(th, k, n, src, tgt)
        c = map_candidate(th, k, n, src, src, tgt)
        obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end
    function _admit_r(th, k, n, l, r)
        c = relation_candidate(th, k, n, l, r)
        obs = Tuple(assume_obligation(th, c, lb) for (lb, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end

    t0, decl_L = _admit_s(t0, "replay_L", "L")
    t0, decl_I = _admit_s(t0, "replay_I", "I")
    t0, decl_RJ = _admit_r(t0, "replay_RJ", "R_J", decl_L, decl_I)
    t0, decl_Sets = _admit_s(t0, "replay_Sets", "Sets"; kind=SetKind)
    t0, decl_X = _admit_m(t0, "replay_X", "X", decl_I, decl_Sets)
    L_sym, I_sym = formal_symbol(decl_L), formal_symbol(decl_I)
    RJ_sym = formal_symbol(t0, decl_RJ)
    X_sym = formal_symbol(t0, decl_X)
    idx_bwd = forall_in(I_sym; name=:i, kind=ObjectKind) do i, ctx_i
        exists_in(L_sym; name=:l, kind=ObjectKind, context=ctx_i) do l, ctx_il
            relation_formula(RJ_sym, l, i; formation_context=ctx_il)
        end
    end
    t0, ax_idx_bwd = declare_axiom(t0, "replay_idx_bwd", "IndexUnionCovering", idx_bwd)

    prov = SS._pc001_set_theory_provider()
    res = SS._prove_pc001_union_assoc(t0, decl_L, decl_I, decl_RJ, decl_X, ax_idx_bwd,
        prov.capabilities, prov.issuers; prefix="replay")

    bv0 = BoundVariableTerm(0, ObjectKind)
    rif_X = SS._RangeIndependentFamilyDescriptor(
        t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
        SS._make_map_application(X_sym, bv0, MembershipFormula(bv0, I_sym)),
        (MembershipFormula(bv0, I_sym),), (), SS._EQ_FOUNDATION_EXTENSIONAL)
    art_A = SS._export_foundation_replay_artifact(res.left_union, rif_X)
    art_B = SS._export_parameterized_replay_artifact(res.right_union)

    mktempdir() do tmp
        handoff = joinpath(tmp, "pc001_replay_handoff.jls")
        open(handoff, "w") do io
            serialize(io, (
                t0_digest=t0.digest,
                art_A=art_A,
                art_B=art_B,
                A_digest=semantic_digest(res.left_union.carrier),
                B_digest=semantic_digest(res.right_union.carrier),
                fam_digest=res.inner_family.digest,
                ab_digest=semantic_digest(res.ab_theorem),
                ba_digest=semantic_digest(res.ba_theorem),
                ext_digest=res.extensionality_certificate.digest,
            ))
        end
        julia_exe = joinpath(Sys.BINDIR, "julia")
        env = copy(ENV)
        env["PC001_REPLAY_ROLE"] = "PROCESS_B"
        env["PC001_REPLAY_HANDOFF"] = handoff
        cmd = setenv(`$julia_exe --project=$PROJECT_DIR $(@__FILE__)`, env)
        run(cmd)
    end
    println("PC001_FRESH_PROCESS_REPLAY_ALL_PASS")
end
