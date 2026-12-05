# Campaign 3B1-PC001 Mathematical Completion: Fresh-Process Replay Verification.
# Process A: Constructs T0 (WITHOUT pre-declared Sets) -> Exact Range Elaboration
# (R_X, X_tilde) -> PC-001 (A, B, A<=B, B<=A, A=_F B) and exports replay artifacts.
# Process B: Independently reconstructs T0, replays R_X + X_tilde, replays B,
# re-proves A<=B and B<=A in the unmodified proof kernel, and re-certifies A=_F B.

using Serialization
using Test
using SetSemantics

const SS = SetSemantics
const PROJECT_DIR = abspath(joinpath(@__DIR__, "..", ".."))
const JULIA_EXE = joinpath(Sys.BINDIR, "julia")

function _build_no_sets_t0()
    t0 = TheorySnapshot()
    admit_s(th, k, n) = begin
        c = set_candidate(th, k, n, ObjectKind)
        obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end
    admit_r(th, k, n, l, r) = begin
        c = relation_candidate(th, k, n, l, r)
        obs = Tuple(assume_obligation(th, c, lb) for (lb, _) in required_obligations(th, c))
        admit_mathematical(th, c, obs)
    end
    t0, decl_L = admit_s(t0, "mc_fp_L", "L")
    t0, decl_I = admit_s(t0, "mc_fp_I", "I")
    t0, decl_RJ = admit_r(t0, "mc_fp_RJ", "R_J", decl_L, decl_I)
    L_sym, I_sym = formal_symbol(decl_L), formal_symbol(decl_I)
    RJ_sym = formal_symbol(t0, decl_RJ)
    idx_bwd = forall_in(I_sym; name=:i, kind=ObjectKind) do i, ctx_i
        exists_in(L_sym; name=:l, kind=ObjectKind, context=ctx_i) do l, ctx_il
            relation_formula(RJ_sym, l, i; formation_context=ctx_il)
        end
    end
    t0, ax_idx_bwd = declare_axiom(t0, "mc_fp_idx_bwd", "IndexUnionCovering", idx_bwd)
    source_X = SS._SourceSetFamilySpec(
        t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind, "mc_fp_X";
        display_name="X")
    return (theory=t0, L=decl_L, I=decl_I, RJ=decl_RJ, source_X=source_X, idx_bwd=ax_idx_bwd)
end

if !isempty(ARGS) && ARGS[1] == "--worker"
    payload_path = ARGS[2]
    data = deserialize(payload_path)
    prov = SS._mc_set_theory_provider()
    base = _build_no_sets_t0()

    @testset "MC Fresh-Process Reconstruction (Process B)" begin
        @test base.theory.digest == data.t0_digest
        rep_rx = SS._replay_exact_range_elaboration(
            base.theory, data.rx_artifact, prov.capabilities, prov.issuers)
        @test semantic_digest(rep_rx.range_carrier) == data.expected_rx_digest
        @test semantic_digest(rep_rx.elaborated_map) == data.expected_x_tilde_digest

        res = SS._prove_pc001_union_assoc_range_elaborated(
            base.theory, base.L, base.I, base.RJ, base.source_X, base.idx_bwd,
            prov.capabilities, prov.issuers; prefix="mc_fp")
        @test semantic_digest(res.left_union.carrier) == data.expected_A_digest
        @test semantic_digest(res.right_union.carrier) == data.expected_B_digest
        @test verification_class(res.ab_theorem) === KernelChecked
        @test verification_class(res.ba_theorem) === KernelChecked
        @test res.foundation_equality.target isa SS._FoundationSetEqualityFormula
        @test res.foundation_equality.authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY
        @test res.foundation_equality.certificate.digest == data.expected_ext_digest
    end
else
    prov = SS._mc_set_theory_provider()
    base = _build_no_sets_t0()
    res = SS._prove_pc001_union_assoc_range_elaborated(
        base.theory, base.L, base.I, base.RJ, base.source_X, base.idx_bwd,
        prov.capabilities, prov.issuers; prefix="mc_fp")
    rx_art = SS._export_exact_range_replay_artifact(res.range_elaboration)
    mktempdir() do tmp
        payload_path = joinpath(tmp, "mc_replay.jls")
        serialize(payload_path, (
            t0_digest=base.theory.digest,
            rx_artifact=rx_art,
            expected_rx_digest=semantic_digest(res.range_elaboration.range_carrier),
            expected_x_tilde_digest=semantic_digest(res.range_elaboration.elaborated_map),
            expected_A_digest=semantic_digest(res.left_union.carrier),
            expected_B_digest=semantic_digest(res.right_union.carrier),
            expected_ext_digest=res.foundation_equality.certificate.digest,
        ))
        run(`$JULIA_EXE --project=$PROJECT_DIR $(@__FILE__) --worker $payload_path`)
    end
end
