@testset "Phase C hardening: natural-deduction rejection matrix" begin
    P = BottomFormula()
    Q = implies_formula(P, P)
    R = and_formula(P, Q)
    context = ProofContext((P, Q, R))

    hypothesis = ProofCertificate((HypothesisNode(1),), 1)
    @test proof_accepted(check_certificate(hypothesis; context=ProofContext((P,)),
        goal=P))
    @test !proof_accepted(check_certificate(hypothesis; context=ProofContext(),
        goal=P))
    @test !proof_accepted(check_certificate(hypothesis;
        context=ProofContext((P,)), goal=Q))
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(2),), 1);
        context=ProofContext((P,)), goal=P))
    @test !proof_accepted(check_certificate("not a certificate"; goal=P))

    and_intro = ProofCertificate((HypothesisNode(1), HypothesisNode(2),
        AndIntroNode(1, 2)), 3)
    and_elim_left = ProofCertificate((HypothesisNode(1), AndElimLeftNode(1)), 2)
    and_elim_right = ProofCertificate((HypothesisNode(1), AndElimRightNode(1)), 2)
    @test proof_accepted(check_certificate(and_intro;
        context=ProofContext((P, Q)), goal=and_formula(P, Q)))
    @test !proof_accepted(check_certificate(and_intro;
        context=ProofContext((Q, P)), goal=and_formula(P, Q)))
    @test proof_accepted(check_certificate(and_elim_left;
        context=ProofContext((R,)), goal=P))
    @test proof_accepted(check_certificate(and_elim_right;
        context=ProofContext((R,)), goal=Q))
    @test !proof_accepted(check_certificate(and_elim_left;
        context=ProofContext((P,)), goal=P))
    @test !proof_accepted(check_certificate(and_elim_right;
        context=ProofContext((Q,)), goal=Q))

    disjunction = or_formula(P, Q)
    or_left = ProofCertificate((HypothesisNode(1), OrIntroLeftNode(1, Q)), 2)
    or_right = ProofCertificate((HypothesisNode(1), OrIntroRightNode(P, 1)), 2)
    @test proof_accepted(check_certificate(or_left;
        context=ProofContext((P,)), goal=disjunction))
    @test proof_accepted(check_certificate(or_right;
        context=ProofContext((Q,)), goal=disjunction))
    @test !proof_accepted(check_certificate(or_left;
        context=ProofContext((Q,)), goal=disjunction))
    @test !proof_accepted(check_certificate(or_right;
        context=ProofContext((P,)), goal=disjunction))
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1), OrIntroLeftNode(1, P)), 2);
        context=ProofContext((P,)), goal=disjunction))

    or_elim = ProofCertificate((HypothesisNode(3), HypothesisNode(2),
        HypothesisNode(2), OrElimNode(1, 2, 3)), 4)
    @test proof_accepted(check_certificate(or_elim;
        context=ProofContext((P, Q, disjunction)),
        goal=Q))
    branch_mismatch = ProofCertificate((HypothesisNode(3), HypothesisNode(1),
        HypothesisNode(2), OrElimNode(1, 2, 3)), 4)
    @test !proof_accepted(check_certificate(branch_mismatch;
        context=ProofContext((P, Q, disjunction))))
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1), OrElimNode(1, 1, 1)), 2);
        context=ProofContext((P,))))

    implication_intro = ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(P, 1)), 2)
    implication_elim = ProofCertificate((HypothesisNode(1), HypothesisNode(2),
        ImplicationElimNode(1, 2)), 3)
    @test proof_accepted(check_certificate(implication_intro;
        goal=implies_formula(P, P)))
    @test proof_accepted(check_certificate(implication_elim;
        context=ProofContext((implies_formula(P, Q), P)), goal=Q))
    @test !proof_accepted(check_certificate(implication_elim;
        context=ProofContext((implies_formula(P, Q), Q)), goal=Q))
    @test !proof_accepted(check_certificate(implication_elim;
        context=ProofContext((implies_formula(P, Q), P)), goal=P))

    X = DeclaredConstantTerm("hardening.C.domain", SetKind)
    Y = DeclaredConstantTerm("hardening.C.other-domain", SetKind)
    y = ParameterTerm("hardening.C.specialization", ObjectKind)
    universal = forall_in(X) do value
        membership_formula(value, X)
    end
    forall_intro = ProofCertificate((HypothesisNode(1),
        ForAllIntroNode(universal, y, 1)), 2)
    forall_elim = ProofCertificate((HypothesisNode(1),
        ForAllElimNode(1, y)), 2)
    y_member = membership_formula(y, X)
    @test proof_accepted(check_certificate(forall_intro;
        goal=universal))
    @test proof_accepted(check_certificate(forall_elim;
        context=ProofContext((universal, y_member)), goal=y_member))
    @test !proof_accepted(check_certificate(forall_elim;
        context=ProofContext((universal,)), goal=y_member))
    @test !proof_accepted(check_certificate(forall_elim;
        context=ProofContext((universal, membership_formula(y, Y))), goal=y_member))
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1), ForAllIntroNode(universal, y, 1)), 2);
        context=ProofContext((y_member,)), goal=universal))
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1), ForAllElimNode(1, X)), 2);
        context=ProofContext((universal,))))

    existential = exists_in(X) do value
        membership_formula(value, X)
    end
    exists_intro = ProofCertificate((HypothesisNode(1),
        ExistsIntroNode(existential, y, 1)), 2)
    @test proof_accepted(check_certificate(exists_intro;
        context=ProofContext((y_member,)), goal=existential))
    @test !proof_accepted(check_certificate(exists_intro;
        context=ProofContext(), goal=existential))
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1), ExistsIntroNode(existential, X, 1)), 2);
        context=ProofContext((membership_formula(X, X),)), goal=existential))

    bottom = BottomFormula()
    exists_elim_safe = ProofCertificate((HypothesisNode(1), HypothesisNode(2),
        ExistsElimNode(1, ParameterTerm("hardening.C.eigen-safe", ObjectKind), 2)), 3)
    @test proof_accepted(check_certificate(exists_elim_safe;
        context=ProofContext((existential, bottom)), goal=bottom))
    escape = ParameterTerm("hardening.C.eigen-escape", ObjectKind)
    exists_elim_escape = ProofCertificate((HypothesisNode(1), HypothesisNode(3),
        ExistsElimNode(1, escape, 2)), 3)
    @test !proof_accepted(check_certificate(exists_elim_escape;
        context=ProofContext((existential,)), goal=membership_formula(escape, X)))
    @test !proof_accepted(check_certificate(exists_elim_safe;
        context=ProofContext((P, bottom))))

    false_elim = ProofCertificate((HypothesisNode(1), FalseElimNode(1, Q)), 2)
    @test proof_accepted(check_certificate(false_elim;
        context=ProofContext((bottom,)), goal=Q))
    @test !proof_accepted(check_certificate(false_elim;
        context=ProofContext((Q,)), goal=Q))
end
