using Test
using SetSemantics

const SS = SetSemantics

@testset "Campaign 3B1-S: Independent Mathematical Oracles & Stress Tests" begin
    # -----------------------------------------------------------------------
    # Oracle B: Exhaustive Finite Set-Theoretic Model (D = {0,1,2,3}, 4096 cases)
    # -----------------------------------------------------------------------
    @testset "Oracle B: Exhaustive 4-element universe (16^3 = 4096 cases)" begin
        D = 0:3
        subsets = [Set(x for x in D if (mask >> x) & 1 == 1) for mask in 0:15]
        @test length(subsets) == 16

        total_cases = 0
        cov_true_cases = 0
        s_logic_01_ok = 0
        s_logic_02_ok = 0
        s_logic_03_ok = 0
        s_logic_04_ok = 0
        b_implies_a_without_cov_counterexamples = 0
        e_implies_f_without_cov_counterexamples = 0
        rel_incl_tautology_count = 0
        drop_univ_guard_counterexamples = 0
        drop_ex_guard_counterexamples = 0
        swap_connective_univ_counterexamples = 0
        swap_connective_ex_counterexamples = 0

        for S in subsets, U in subsets, P in subsets
            total_cases += 1
            C = all(x -> x in U, S)
            A = all(x -> x in P, S)
            B = all(x -> (!(x in S) || (x in P)), U)
            E = any(x -> x in P, S)
            F = any(x -> (x in S) && (x in P), U)

            # U-relative inclusion: forall x in U, x in S => x in U
            rel_incl = all(x -> (!(x in S) || (x in U)), U)
            rel_incl && (rel_incl_tautology_count += 1)

            C && (cov_true_cases += 1)
            (!A || B) && (s_logic_01_ok += 1)
            (!(C && B) || A) && (s_logic_02_ok += 1)
            (!(C && E) || F) && (s_logic_03_ok += 1)
            (!F || E) && (s_logic_04_ok += 1)

            # Counterexamples without coverage
            (B && !A) && (b_implies_a_without_cov_counterexamples += 1)
            (E && !F) && (e_implies_f_without_cov_counterexamples += 1)

            # Mutant semantics when C holds:
            if C
                B_no_guard = all(x -> x in P, U)
                (A != B_no_guard) && (drop_univ_guard_counterexamples += 1)

                F_no_guard = any(x -> x in P, U)
                (E != F_no_guard) && (drop_ex_guard_counterexamples += 1)

                B_swapped = all(x -> (x in S) && (x in P), U)
                (A != B_swapped) && (swap_connective_univ_counterexamples += 1)

                F_swapped = any(x -> (!(x in S) || (x in P)), U)
                (E != F_swapped) && (swap_connective_ex_counterexamples += 1)
            end
        end

        @test total_cases == 4096
        @test s_logic_01_ok == 4096
        @test s_logic_02_ok == 4096
        @test s_logic_03_ok == 4096
        @test s_logic_04_ok == 4096
        @test rel_incl_tautology_count == 4096
        @test cov_true_cases < 4096
        @test b_implies_a_without_cov_counterexamples > 0
        @test e_implies_f_without_cov_counterexamples > 0
        @test drop_univ_guard_counterexamples > 0
        @test drop_ex_guard_counterexamples > 0
        @test swap_connective_univ_counterexamples > 0
        @test swap_connective_ex_counterexamples > 0
    end

    # -----------------------------------------------------------------------
    # Independent Finite Family Oracle (16^3 * 4 = 16384 cases)
    # -----------------------------------------------------------------------
    @testset "Independent Finite Family Oracle (16384 cases)" begin
        D = 0:3
        subsets = [Set(x for x in D if (mask >> x) & 1 == 1) for mask in 0:15]
        total = 0
        exact_match_when_covered = 0
        covered_count = 0
        missed_element_when_uncovered = 0
        only_first_checked_counterexamples = 0

        for U in subsets, A0 in subsets, A1 in subsets, q0 in (false, true), q1 in (false, true)
            total += 1
            fam_cov = (!q0 || issubset(A0, U)) && (!q1 || issubset(A1, U))
            true_union = Set{Int}()
            q0 && union!(true_union, A0)
            q1 && union!(true_union, A1)
            bounded_union = Set(x for x in U if (q0 && x in A0) || (q1 && x in A1))

            if fam_cov
                covered_count += 1
                (true_union == bounded_union) && (exact_match_when_covered += 1)
            else
                (true_union != bounded_union) && (missed_element_when_uncovered += 1)
            end

            only_first_cov = !q0 || issubset(A0, U)
            if only_first_cov && (true_union != bounded_union)
                only_first_checked_counterexamples += 1
            end
        end

        @test total == 16384
        @test exact_match_when_covered == covered_count
        @test missed_element_when_uncovered > 0
        @test only_first_checked_counterexamples > 0
    end

    # -----------------------------------------------------------------------
    # Independent Scope Oracle & Future Math-Library Stress Tests
    # -----------------------------------------------------------------------
    @testset "Scope Oracle & Domain Stress Tests (Algebra, Topology, Hamiltonian)" begin
        t0 = TheorySnapshot()
        function admit_s(th, k, n)
            c = set_candidate(th, k, n, ObjectKind)
            obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
            admit_mathematical(th, c, obs)
        end
        function prove_ax(th, k, n, ax)
            prove_theorem(th, k, n, statement(ax),
                (TopLevelAxiomPremise(declaration_ref(ax)),),
                ProofCertificate((HypothesisNode(1),), 1))
        end

        # Hamiltonian domain D(H) subseteq Hilbert space H_space
        t1, decl_Hspace = admit_s(t0, "hilbert_H", "H")
        t2, decl_DomH = admit_s(t1, "dom_H", "D(H)")
        H_sym = formal_symbol(decl_Hspace)
        Dom_sym = formal_symbol(decl_DomH)

        cov_dom = SS._exact_coverage_target(Dom_sym, H_sym, ObjectKind)
        t3, ax_dom = declare_axiom(t2, "ax_dom_H", "Dom(H) subseteq H", cov_dom)
        t4, thm_dom = prove_ax(t3, "thm_dom_H", "ThmDom(H)", ax_dom)
        sup_dom = SS._certify_semantic_support(t4, Dom_sym, H_sym, ObjectKind, thm_dom)

        # Nested quantifier with alpha-renaming & BV0/BV1 verification:
        # forall psi in D(H), forall phi in D(H), (psi in H && phi in H)
        nested_a = SS._supported_forall(t4, sup_dom; name=:psi) do psi, ctx1
            SS._supported_forall(t4, sup_dom; name=:phi, context=ctx1) do phi, _
                AndFormula(membership_formula(psi, H_sym), membership_formula(phi, H_sym))
            end
        end
        nested_b = SS._supported_forall(t4, sup_dom; name=:u) do u, ctx1
            SS._supported_forall(t4, sup_dom; name=:v, context=ctx1) do v, _
                AndFormula(membership_formula(u, H_sym), membership_formula(v, H_sym))
            end
        end
        # Alpha-renaming invariance:
        @test SS._ir_equal(nested_a, nested_b)
        @test semantic_digest(nested_a) == semantic_digest(nested_b)

        # Independent manual canonical IR check (BV1 for outer psi, BV0 for inner phi):
        expected_nested = SS._make_forall_in(H_sym, ObjectKind,
            ImpliesFormula(
                MembershipFormula(BoundVariableTerm(0, ObjectKind), Dom_sym),
                SS._make_forall_in(H_sym, ObjectKind,
                    ImpliesFormula(
                        MembershipFormula(BoundVariableTerm(0, ObjectKind), Dom_sym),
                        AndFormula(
                            MembershipFormula(BoundVariableTerm(1, ObjectKind), H_sym),
                            MembershipFormula(BoundVariableTerm(0, ObjectKind), H_sym))))))
        @test SS._ir_equal(nested_a, expected_nested)
    end

    @testset "5. Family Support Production IR Cross-Check (Guarded Indexed Union)" begin
        t0 = TheorySnapshot()
        function _adm(th, k, n)
            c = set_candidate(th, k, n, ObjectKind)
            obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
            admit_mathematical(th, c, obs)
        end
        t1, decl_I = _adm(t0, "ora_fam_I", "I")
        t2, decl_U = _adm(t1, "ora_fam_U", "U")
        t3, decl_A = _adm(t2, "ora_fam_A", "A")
        t4, decl_Q = _adm(t3, "ora_fam_Q", "Q")
        I_s, U_s, A_s, Q_s = formal_symbol(decl_I), formal_symbol(decl_U),
            formal_symbol(decl_A), formal_symbol(decl_Q)
        desc = SS._RangeIndependentFamilyDescriptor(
            t4.digest, t4.profile.digest, declaration_ref(decl_I), ObjectKind,
            A_s, (), (), SS._RIFEqualityInterpretationID("eq.ora"))
        rif_st = SS._RIFValidationState(t4.digest, t4.profile.digest,
            declaration_ref(decl_I), ("eq.ora",), ())
        cov = SS._exact_family_coverage_target(desc, I_s, U_s, ObjectKind;
            index_guard=i -> membership_formula(i, Q_s))
        t5, ax = declare_axiom(t4, "ora_fam_ax", "FamCov", cov)
        t6, thm = prove_theorem(t5, "ora_fam_thm", "ThmFamCov", cov,
            (TopLevelAxiomPremise(declaration_ref(ax)),),
            ProofCertificate((HypothesisNode(1),), 1))
        sup = SS._certify_family_support(t4, t6, desc, rif_st, U_s, ObjectKind, thm;
            index_guard=i -> membership_formula(i, Q_s))

        # Generate bounded universal formula over U containing guarded indexed union membership
        prod_ir = forall_in(U_s; name=:x, kind=ObjectKind) do x, ctx_x
            SS._supported_indexed_union_membership(t6, sup, x;
                name=:i, context=ctx_x, require_carrier_membership=true)
        end
        # Independent manual canonical IR: forall x in U, exists i in I, (BV0 in Q) && (BV1 in A)
        expected_ir = SS._make_forall_in(U_s, ObjectKind,
            SS._make_exists_in(I_s, ObjectKind,
                AndFormula(
                    MembershipFormula(BoundVariableTerm(0, ObjectKind), Q_s),
                    MembershipFormula(BoundVariableTerm(1, ObjectKind), A_s))))
        @test SS._ir_equal(prod_ir, expected_ir)
        @test semantic_digest(prod_ir) == semantic_digest(expected_ir)
    end
end
