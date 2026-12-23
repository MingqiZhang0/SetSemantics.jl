struct _ForeignFormula <: SS.FormalFormula end
struct _ProofValueTrap end
const _PROOF_VALUE_TRAP_CALLS = Ref(0)

function Base.:(==)(::_ProofValueTrap, ::Any)
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel invoked runtime ==")
end
function Base.:(==)(::_ProofValueTrap, ::_ProofValueTrap)
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel invoked runtime ==")
end
function Base.isequal(::_ProofValueTrap, ::Any)
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel invoked runtime isequal")
end
function Base.isequal(::_ProofValueTrap, ::_ProofValueTrap)
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel invoked runtime isequal")
end
function Base.show(io::IO, ::_ProofValueTrap)
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel displayed a runtime value")
end
function Base.:(==)(::RuntimeConstantTerm{_ProofValueTrap},
        ::RuntimeConstantTerm{_ProofValueTrap})
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel compared a runtime term")
end
function Base.isequal(::RuntimeConstantTerm{_ProofValueTrap},
        ::RuntimeConstantTerm{_ProofValueTrap})
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel compared a runtime term")
end
function Base.show(io::IO, ::RuntimeConstantTerm{_ProofValueTrap})
    _PROOF_VALUE_TRAP_CALLS[] += 1
    error("proof kernel displayed a runtime term")
end

@testset "closed-world natural-deduction proof kernel" begin
    X = DeclaredConstantTerm("proof-set-X", SetKind)
    Y = DeclaredConstantTerm("proof-set-Y", SetKind)
    x = ParameterTerm("proof-x", ObjectKind)
    y = ParameterTerm("proof-y", ObjectKind)
    P = membership_formula(x, X)
    Q = subset_formula(X, Y)
    R = element_equality_formula(X, x, x; formation_context=FormationContext(P))

    hypothesis = ProofCertificate((HypothesisNode(1),), 1)
    @test proof_accepted(check_certificate(hypothesis; context=ProofContext((P,)), goal=P))
    @test !proof_accepted(check_certificate(hypothesis; context=ProofContext()))
    @test proof_rejection_reason(check_certificate(hypothesis; context=ProofContext())) ===
        "certificate rejected by the trusted proof kernel"

    conjunction = ProofCertificate((HypothesisNode(1), HypothesisNode(2),
        AndIntroNode(1, 2)), 3)
    @test proof_conclusion(check_certificate(conjunction;
        context=ProofContext((P, Q)))) == and_formula(P, Q)
    left_projection = ProofCertificate((HypothesisNode(1), AndElimLeftNode(1)), 2)
    right_projection = ProofCertificate((HypothesisNode(1), AndElimRightNode(1)), 2)
    @test proof_conclusion(check_certificate(left_projection;
        context=ProofContext((and_formula(P, Q),)))) == P
    @test proof_conclusion(check_certificate(right_projection;
        context=ProofContext((and_formula(P, Q),)))) == Q

    identity = ProofCertificate((HypothesisNode(1), ImplicationIntroNode(P, 1)), 2)
    @test proof_conclusion(check_certificate(identity; goal=implies_formula(P, P))) ==
        implies_formula(P, P)
    modus_ponens = ProofCertificate((HypothesisNode(1), HypothesisNode(2),
        ImplicationElimNode(2, 1)), 3)
    @test proof_conclusion(check_certificate(modus_ponens;
        context=ProofContext((P, implies_formula(P, Q))), goal=Q)) == Q

    disjunction = or_formula(P, Q)
    or_left = ProofCertificate((HypothesisNode(1), OrIntroLeftNode(1, Q)), 2)
    @test proof_conclusion(check_certificate(or_left; context=ProofContext((P,)))) ==
        disjunction
    or_elimination = ProofCertificate((HypothesisNode(3), HypothesisNode(2),
        HypothesisNode(2), OrElimNode(1, 2, 3)), 4)
    @test proof_conclusion(check_certificate(or_elimination;
        context=ProofContext((P, R, disjunction)), goal=R)) == R

    contradiction = ProofCertificate((HypothesisNode(2), FalseElimNode(1, R)), 2)
    @test proof_conclusion(check_certificate(contradiction;
        context=ProofContext((P, BottomFormula())))) == R
    @test !proof_accepted(check_certificate(contradiction;
        context=ProofContext((BottomFormula(),))))

    a = ParameterTerm("proof-equality-a", ObjectKind)
    b = ParameterTerm("proof-equality-b", ObjectKind)
    predicate_set = DeclaredConstantTerm("proof-predicate-set", SetKind)
    equality = element_equality_formula(X, a, b;
        formation_context=FormationContext(membership_formula(a, X),
            membership_formula(b, X)))
    predicate_a = membership_formula(a, predicate_set)
    predicate_b = membership_formula(b, predicate_set)
    no_equality_substitution = ProofCertificate((HypothesisNode(4),), 1)
    equality_context = ProofContext((membership_formula(a, X),
        membership_formula(b, X), equality, predicate_a))
    @test !proof_accepted(check_certificate(no_equality_substitution;
        context=equality_context, goal=predicate_b))

    forall_membership = forall_in(X) do value
        membership_formula(value, X)
    end
    forall_intro = ProofCertificate((HypothesisNode(1),
        ForAllIntroNode(forall_membership, y, 1)), 2)
    @test proof_conclusion(check_certificate(forall_intro)) == forall_membership

    forall_elim = ProofCertificate((HypothesisNode(1), ForAllElimNode(1, y)), 2)
    @test proof_conclusion(check_certificate(forall_elim;
        context=ProofContext((forall_membership, membership_formula(y, X))))) ==
        membership_formula(y, X)
    @test !proof_accepted(check_certificate(forall_elim;
        context=ProofContext((forall_membership,))))

    exists_membership = exists_in(X) do value
        membership_formula(value, X)
    end
    exists_intro = ProofCertificate((HypothesisNode(1),
        ExistsIntroNode(exists_membership, y, 1)), 2)
    @test proof_conclusion(check_certificate(exists_intro;
        context=ProofContext((membership_formula(y, X),)))) == exists_membership

    exists_elimination = ProofCertificate((HypothesisNode(3), HypothesisNode(2),
        ExistsElimNode(1, y, 2)), 3)
    @test proof_conclusion(check_certificate(exists_elimination;
        context=ProofContext((P, R, exists_membership)), goal=R)) == R
    escaping_branch = ProofCertificate((HypothesisNode(2), HypothesisNode(4),
        ExistsElimNode(1, y, 2)), 3)
    @test !proof_accepted(check_certificate(escaping_branch;
        context=ProofContext((P, exists_membership))))

    special_point_generalization = ProofCertificate((HypothesisNode(1),
        ForAllIntroNode(forall_membership, y, 1)), 2)
    @test !proof_accepted(check_certificate(special_point_generalization;
        context=ProofContext((membership_formula(y, X),))))

    @test_throws ArgumentError ProofCertificate((:untrusted_rule,), 1)
    @test_throws ArgumentError ProofCertificate((AndElimLeftNode(2),), 1)
    @test !proof_accepted(check_certificate(hypothesis;
        context=ProofContext((_ForeignFormula(),))))
    foreign_atom = membership_formula(_ForeignFormalTerm(ObjectKind), X)
    @test portability(foreign_atom) === SessionLocal
    @test !proof_accepted(check_certificate(
        ProofCertificate((HypothesisNode(1),), 1);
        context=ProofContext((foreign_atom,))))

    _PROOF_VALUE_TRAP_CALLS[] = 0
    opaque = RuntimeConstantTerm(_ProofValueTrap())
    opaque_atom = membership_formula(opaque, X)
    opaque_certificate = ProofCertificate((HypothesisNode(1),), 1)
    @test proof_accepted(check_certificate(opaque_certificate;
        context=ProofContext((opaque_atom,)), goal=opaque_atom))
    @test _PROOF_VALUE_TRAP_CALLS[] == 0

    @test (@inferred check_certificate(hypothesis; context=ProofContext((P,)))) isa
        KernelCheckResult
end
