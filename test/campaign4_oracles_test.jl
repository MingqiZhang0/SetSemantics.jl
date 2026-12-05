using Test
using SetSemantics

@testset "Campaign 4 Stage C4-0 Semantic Adjudication Oracles" begin
    @testset "C4-0B: Setoid-surjectivity counterexample (indiscrete equivalence != exact image)" begin
        # Counterexample: I = {0}, X_0 = {a}, R' = {{a}, {b}} with a != b.
        # Under indiscrete equivalence on R' (where {a} ~_{R'} {b}), X_tilde(0) = {a}
        # satisfies setoid-surjectivity: forall Y in R', exists i in I, Y ~_{R'} X_tilde(i).
        # Yet R' != {{a}} = exact set-theoretic image of X!
        I = [0]
        X_0 = Set([:a])
        elem_b = Set([:b])
        R_prime = [X_0, elem_b]
        @test X_0 != elem_b
        indiscrete_eq(u, v) = true
        exact_set_eq(u, v) = (u == v)

        # Setoid-surjectivity holds under indiscrete equivalence:
        setoid_surj = all(Y -> any(i -> indiscrete_eq(Y, X_0), I), R_prime)
        @test setoid_surj == true

        # Exact set-theoretic image fails:
        exact_surj = all(Y -> any(i -> exact_set_eq(Y, X_0), I), R_prime)
        @test exact_surj == false

        # In SetSemantics Route B, _SourceSetFamilySpec rejects non-extensional equality interpretations:
        t0 = TheorySnapshot()
        c_I = set_candidate(t0, "C4.I", "I", ObjectKind)
        t1, decl_I = admit_mathematical(t0, c_I,
            Tuple(assume_obligation(t0, c_I, l) for (l, _) in required_obligations(t0, c_I)))
        @test_throws ArgumentError SetSemantics._SourceSetFamilySpec(
            t1.digest, t1.profile.digest, declaration_ref(decl_I), ObjectKind, "X";
            equality_interpretation=SetSemantics._RIFEqualityInterpretationID("setoid.indiscrete.v1"))
    end

    @testset "C4-0C: Definitional equality conjunction E_F(A,B) is KernelChecked while _FoundationSetEqualityFormula stays SessionLocal" begin
        t0 = TheorySnapshot()
        c_A = set_candidate(t0, "C4.A", "A", ObjectKind)
        t1, Ad = admit_mathematical(t0, c_A,
            Tuple(assume_obligation(t0, c_A, l) for (l, _) in required_obligations(t0, c_A)))
        c_B = set_candidate(t1, "C4.B", "B", ObjectKind)
        t2, Bd = admit_mathematical(t1, c_B,
            Tuple(assume_obligation(t1, c_B, l) for (l, _) in required_obligations(t1, c_B)))
        A, B = formal_symbol(Ad), formal_symbol(Bd)
        ab_f = forall_in(A; name=:x) do x, _
            membership_formula(x, B)
        end
        ba_f = forall_in(B; name=:x) do x, _
            membership_formula(x, A)
        end
        t3, ab_ax = declare_axiom(t2, "C4.ab", "A subset B", ab_f)
        t4, ba_ax = declare_axiom(t3, "C4.ba", "B subset A", ba_f)

        # Definitional conjunction E_F(A, B) := (forall x in A, x in B) /\ (forall x in B, x in A)
        ef_conj = and_formula(ab_f, ba_f)
        cert = ProofCertificate((HypothesisNode(1), HypothesisNode(2), AndIntroNode(1, 2)), 3)
        checked_ef = checked_proof(t4, ef_conj,
            (TopLevelAxiomPremise(declaration_ref(ab_ax)), TopLevelAxiomPremise(declaration_ref(ba_ax))), cert)
        @test verification_class(checked_ef) === KernelChecked
        @test is_portable(ef_conj)

        # _FoundationSetEqualityFormula remains SessionLocal (not promoted to KernelChecked)
        fseq = SetSemantics._FoundationSetEqualityFormula(A, B, t4.profile.digest,
            SetSemantics._EQ_FOUNDATION_EXTENSIONAL, ObjectKind)
        @test portability(fseq) === SessionLocal
        @test !is_portable(fseq)
    end
end
