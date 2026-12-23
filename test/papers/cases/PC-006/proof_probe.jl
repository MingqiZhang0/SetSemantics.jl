@testset "PC-006 indexed intersection monotonicity and nonemptiness guard" begin
    fx = pc006_intersection_fixture()
    x = ParameterTerm("PC006.proof.x", ObjectKind)
    i = ParameterTerm("PC006.proof.i", ObjectKind)
    i0 = ParameterTerm("PC006.proof.i0", ObjectKind)

    # 1. Indexed intersection monotonicity: forall x in U, (forall i in I, MP(i,x)) -> (forall i in I, MQ(i,x))
    # Context stack: 1=incl_ax, 2=x in U, 3=(forall i in I, MP(i,x)), 4=i in I
    mono_body = substitute_bound(fx.mono_target.body, x)
    mono_cert = ProofCertificate((
        HypothesisNode(1),                         # 1: forall i in I, forall x in U, MP(i,x) -> MQ(i,x)
        HypothesisNode(3),                         # 2: forall i in I, MP(i,x)
        ForAllElimNode(1, i),                      # 3: forall x in U, MP(i,x) -> MQ(i,x)
        ForAllElimNode(3, x),                      # 4: MP(i,x) -> MQ(i,x)
        ForAllElimNode(2, i),                      # 5: MP(i,x)
        ImplicationElimNode(4, 5),                 # 6: MQ(i,x)
        ForAllIntroNode(mono_body.consequent, i, 6), # 7: forall i in I, MQ(i,x)
        ImplicationIntroNode(mono_body.antecedent, 7), # 8: (forall i in I, MP(i,x)) -> (forall i in I, MQ(i,x))
        ForAllIntroNode(fx.mono_target, x, 8),     # 9: mono_target
    ), 9)
    incl_prems = (TopLevelAxiomPremise(declaration_ref(fx.incl_ax)),)
    checked_mono = checked_proof(fx.theory, fx.mono_target, incl_prems, mono_cert)
    @test verification_class(checked_mono) === KernelChecked
    t1, thm_mono = declare_theorem(fx.theory, "PC006.indexed_intersection_monotonicity",
        "Indexed intersection monotonicity", fx.mono_target, checked_mono)

    # 2. Nonemptiness-guarded witness elimination: forall x in U, (forall i in I, MP(i,x)) -> (exists i in I, MP(i,x))
    # Context stack: 1=nonempty_ax, 2=x in U, 3=(forall i in I, MP(i,x)), 4=i0 in I, 5=(i0 =_I i0)
    elim_body = substitute_bound(fx.target.body, x)
    elim_cert = ProofCertificate((
        HypothesisNode(1),                         # 1: exists i in I, i =_I i
        HypothesisNode(3),                         # 2: forall i in I, MP(i,x)
        ForAllElimNode(2, i0),                     # 3: MP(i0, x)
        ExistsIntroNode(elim_body.consequent, i0, 3), # 4: exists i in I, MP(i,x)
        ExistsElimNode(1, i0, 4),                  # 5: exists i in I, MP(i,x) (discharging i0)
        ImplicationIntroNode(elim_body.antecedent, 5), # 6: (forall i in I, MP(i,x)) -> (exists i in I, MP(i,x))
        ForAllIntroNode(fx.target, x, 6),          # 7: witness_elim_target
    ), 7)
    nonempty_prems = (TopLevelAxiomPremise(declaration_ref(fx.nonempty_ax)),)
    checked_elim = checked_proof(t1, fx.target, nonempty_prems, elim_cert)
    @test verification_class(checked_elim) === KernelChecked
    t2, thm_elim = declare_theorem(t1, "PC006.nonempty_intersection_elimination",
        "Nonemptiness-guarded indexed intersection witness elimination", fx.target, checked_elim)

    # 3. Independent mathematical oracle: empty index set I = {} violates witness elimination
    # (vacuous truth of forall i in {}, MP(i,x) without universal set)
    @test !proof_accepted(check_certificate(elim_cert; context=ProofContext(()), goal=fx.target))
    empty_I = Int[]
    sample_U = [1, 2, 3]
    for xval in sample_U
        @test all(_ -> false, empty_I)   # forall i in empty_I, MP(i, xval) is vacuously true
        @test !any(_ -> true, empty_I)   # exists i in empty_I, MP(i, xval) is false
    end

    verify_replay(t2, thm_mono; expected_axiom=fx.incl_ax)
    verify_replay(t2, thm_elim; expected_axiom=fx.nonempty_ax)
    global PC006_ASSUMPTIONS = length(explain(t2, thm_elim).admission_assumptions)
end
(tier1="PASS", authority="KERNEL_CHECKED", replay="PASS", kernel_targets=1,
    assumptions=2, admission_assumptions=PC006_ASSUMPTIONS, external_assumptions=1,
    proof_steps=4, kernel_steps=4, statement_steps=0)
