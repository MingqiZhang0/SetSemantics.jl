using Test
using SetSemantics

const SS = SetSemantics

function _pc001_admit_set(th::TheorySnapshot, k::AbstractString, n::AbstractString;
        kind::FormalKind=ObjectKind)
    c = set_candidate(th, k, n, kind)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

function _pc001_admit_map(th::TheorySnapshot, k::AbstractString, n::AbstractString,
        src::AbstractDeclaration, tgt::AbstractDeclaration)
    c = map_candidate(th, k, n, src, src, tgt)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

function _pc001_admit_relation(th::TheorySnapshot, k::AbstractString, n::AbstractString,
        left::AbstractDeclaration, right::AbstractDeclaration)
    c = relation_candidate(th, k, n, left, right)
    obs = Tuple(assume_obligation(th, c, l) for (l, _) in required_obligations(th, c))
    return admit_mathematical(th, c, obs)
end

function _build_pc001_base_theory(prefix::AbstractString="pc001")
    t0 = TheorySnapshot()
    t0, decl_L = _pc001_admit_set(t0, "$(prefix)_L", "L")
    t0, decl_I = _pc001_admit_set(t0, "$(prefix)_I", "I")
    # Note: J_l is represented WITHOUT Sets via RelationDeclaration R_J <= L x I
    # (justified by J_l <= I derived from source hypothesis I = Union_{l in L} J_l).
    t0, decl_RJ = _pc001_admit_relation(t0, "$(prefix)_RJ", "R_J", decl_L, decl_I)
    # X : I -> Sets (residual IR requirement for arbitrary unbounded SetKind map)
    t0, decl_Sets = _pc001_admit_set(t0, "$(prefix)_Sets", "Sets"; kind=SetKind)
    t0, decl_X = _pc001_admit_map(t0, "$(prefix)_X", "X", decl_I, decl_Sets)

    L_sym, I_sym = formal_symbol(decl_L), formal_symbol(decl_I)
    RJ_sym = formal_symbol(t0, decl_RJ)
    # Source hypothesis (backward covering): forall i in I, exists l in L, R_J(l, i)
    idx_bwd = forall_in(I_sym; name=:i, kind=ObjectKind) do i, ctx_i
        exists_in(L_sym; name=:l, kind=ObjectKind, context=ctx_i) do l, ctx_il
            relation_formula(RJ_sym, l, i; formation_context=ctx_il)
        end
    end
    t0, ax_idx_bwd = declare_axiom(t0, "$(prefix)_idx_bwd", "IndexUnionCovering", idx_bwd)
    return (theory=t0, L=decl_L, I=decl_I, RJ=decl_RJ, Sets=decl_Sets, X=decl_X,
        idx_bwd=ax_idx_bwd)
end

@testset "Campaign 3B1-PC001: Source-Faithful Indexed Union Associativity" begin
    prov = SS._pc001_set_theory_provider()

    # -----------------------------------------------------------------------
    # 1. End-to-End PC-001 Construction, Kernel-Checked Inclusions & Extensionality
    # -----------------------------------------------------------------------
    @testset "PC001 end-to-end union_assoc construction and proof" begin
        base = _build_pc001_base_theory("pc001_main")
        res = SS._prove_pc001_union_assoc(
            base.theory, base.L, base.I, base.RJ, base.X, base.idx_bwd,
            prov.capabilities, prov.issuers; prefix="pc001_main")

        decl_A = res.left_union.carrier
        decl_B = res.right_union.carrier
        t4 = res.theory

        # Both A and B are foundation-constructed with NO assumed existence basis
        @test decl_A.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER
        @test decl_B.provenance === SS._FOUNDATION_CONSTRUCTED_CARRIER
        @test res.left_union.certificate.existence_basis isa SS._FoundationDerivedExistenceBasis
        @test res.right_union.certificate.existence_basis isa SS._FoundationDerivedExistenceBasis
        # Inner family l |-> B_l does NOT presuppose target carrier Sets
        @test !res.right_union.certificate.qualification.presupposes_target_carrier
        # Structural identities of A and B remain distinct (never merged!)
        @test declaration_ref(decl_A) != declaration_ref(decl_B)
        @test semantic_digest(decl_A) != semantic_digest(decl_B)

        # Both inclusion theorems are KernelChecked in the unmodified proof kernel
        @test verification_class(res.ab_theorem) === KernelChecked
        @test verification_class(res.ba_theorem) === KernelChecked
        @test declaration_ref(base.idx_bwd) in explain(t4, res.ab_theorem).axioms
        @test declaration_ref(res.left_union.backward_axiom) in explain(t4, res.ab_theorem).axioms
        @test declaration_ref(res.right_union.forward_axiom) in explain(t4, res.ab_theorem).axioms
        @test declaration_ref(res.right_union.backward_axiom) in explain(t4, res.ba_theorem).axioms

        # Extensional equality certificate is Foundation-certified (NOT KernelChecked)
        ext = res.extensionality_certificate
        @test ext isa SS._FoundationExtensionalEqualityCertificate
        @test ext.authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY
        @test !(ext isa CheckedProofArtifact)
        @test ext.left_carrier_ref == declaration_ref(decl_A)
        @test ext.right_carrier_ref == declaration_ref(decl_B)
        @test ext.ab_inclusion_ref == declaration_ref(res.ab_theorem)
        @test ext.ba_inclusion_ref == declaration_ref(res.ba_theorem)
        @test :Extensionality in ext.axiom_rules
        # Honest assumption propagation (setoid obligations are still preserved!)
        @test !isempty(ext.premise_assumptions)

        # Formal TheoryBundle export still rejects constructed carriers (Tag 10 deferred)
        @test_throws ArgumentError encode_bundle(TheoryBundle(t4))
    end

    # -----------------------------------------------------------------------
    # 2. Parametric Generality: Two Distinct Abstract Theories (Stage PC8)
    # -----------------------------------------------------------------------
    @testset "PC001 parametric generality across distinct abstract theories" begin
        b1 = _build_pc001_base_theory("alpha")
        b2 = _build_pc001_base_theory("beta")
        r1 = SS._prove_pc001_union_assoc(b1.theory, b1.L, b1.I, b1.RJ, b1.X, b1.idx_bwd,
            prov.capabilities, prov.issuers; prefix="alpha")
        r2 = SS._prove_pc001_union_assoc(b2.theory, b2.L, b2.I, b2.RJ, b2.X, b2.idx_bwd,
            prov.capabilities, prov.issuers; prefix="beta")
        @test r1.extensionality_certificate.authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY
        @test r2.extensionality_certificate.authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY
        @test r1.extensionality_certificate.digest != r2.extensionality_certificate.digest
        @test r1.inner_family.digest != r2.inner_family.digest
    end

    # -----------------------------------------------------------------------
    # 3. Parameterized Separation Family Identity, Guard & Binder Safety
    # -----------------------------------------------------------------------
    @testset "Parameterized family identity, alpha-invariance, guard & binder safety" begin
        base = _build_pc001_base_theory("pc001_bind")
        L_sym, I_sym = formal_symbol(base.L), formal_symbol(base.I)
        RJ_sym = formal_symbol(base.theory, base.RJ)
        X_sym = formal_symbol(base.theory, base.X)
        bv0 = BoundVariableTerm(0, ObjectKind)
        rif_X = SS._RangeIndependentFamilyDescriptor(
            base.theory.digest, base.theory.profile.digest, declaration_ref(base.I), ObjectKind,
            SS._make_map_application(X_sym, bv0, MembershipFormula(bv0, I_sym)),
            (MembershipFormula(bv0, I_sym),), (), SS._EQ_FOUNDATION_EXTENSIONAL)
        res_A = SS._admit_foundation_family_support(
            base.theory, rif_X, prov.capabilities, prov.issuers,
            "settheory.functional_family_support.v1", "bind_A")
        t1, decl_A = res_A.theory, res_A.carrier

        # Alpha-renaming invariance
        fam1 = SS._build_parameterized_separation_family(t1, base.L, decl_A,
            (l, x, ctx) -> exists_in(I_sym; name=:i, kind=ObjectKind, context=ctx) do i, ctx2
                AndFormula(relation_formula(RJ_sym, l, i; formation_context=ctx2),
                    membership_formula(x, SS._make_map_application(X_sym, i, membership_formula(i, I_sym))))
            end)
        fam2 = SS._build_parameterized_separation_family(t1, base.L, decl_A,
            (u, y, ctx) -> exists_in(I_sym; name=:j, kind=ObjectKind, context=ctx) do j, ctx2
                AndFormula(relation_formula(RJ_sym, u, j; formation_context=ctx2),
                    membership_formula(y, SS._make_map_application(X_sym, j, membership_formula(j, I_sym))))
            end)
        @test fam1 == fam2
        @test fam1.digest == fam2.digest

        # Deleting the inner guard i in J_l MUST change family digest and carrier identity!
        fam_unguarded = SS._build_parameterized_separation_family(t1, base.L, decl_A,
            (l, x, ctx) -> exists_in(I_sym; name=:i, kind=ObjectKind, context=ctx) do i, ctx2
                membership_formula(x, SS._make_map_application(X_sym, i, membership_formula(i, I_sym)))
            end)
        @test fam_unguarded.digest != fam1.digest

        # Same parent, foundation, carriers, dependency_refs, equality interpretation,
        # respectfulness basis, but DIFFERENT canonical predicate (phi vs phi && Bottom):
        # MUST produce distinct family digest (directly kills M3_DROP_PREDICATE_FROM_FAMILY_DIGEST).
        fam_with_bottom = SS._build_parameterized_separation_family(t1, base.L, decl_A,
            (l, x, ctx) -> AndFormula(
                exists_in(I_sym; name=:i, kind=ObjectKind, context=ctx) do i, ctx2
                    AndFormula(relation_formula(RJ_sym, l, i; formation_context=ctx2),
                        membership_formula(x, SS._make_map_application(X_sym, i, membership_formula(i, I_sym))))
                end,
                BottomFormula()))
        @test fam_with_bottom.dependency_refs == fam1.dependency_refs
        @test fam_with_bottom.digest != fam1.digest

        # Reject out-of-bounds BV2, free ParameterTerm, unsupported respectfulness_basis
        bad_bv2 = MembershipFormula(BoundVariableTerm(2, ObjectKind), I_sym)
        @test_throws ArgumentError SS._ParameterizedSeparationFamily(
            t1.digest, t1.profile.digest, declaration_ref(base.L), ObjectKind,
            declaration_ref(decl_A), ObjectKind, bad_bv2,
            SS._EQ_FOUNDATION_EXTENSIONAL, :admitted_relation_and_extensionality,
            (declaration_ref(base.L), declaration_ref(decl_A), declaration_ref(base.I)))

        free_p = ParameterTerm("leaked_param", ObjectKind)
        bad_param = MembershipFormula(free_p, I_sym)
        @test_throws ArgumentError SS._ParameterizedSeparationFamily(
            t1.digest, t1.profile.digest, declaration_ref(base.L), ObjectKind,
            declaration_ref(decl_A), ObjectKind, bad_param,
            SS._EQ_FOUNDATION_EXTENSIONAL, :admitted_relation_and_extensionality,
            (declaration_ref(base.L), declaration_ref(decl_A), declaration_ref(base.I)))

        # Pointwise instantiation substitutes BV1 (l) while keeping BV0 (x)
        l0 = ParameterTerm("l0", ObjectKind)
        inst = SS._instantiate_parameterized_predicate(fam1, l0)
        @test inst isa ExistsInFormula
        @test (free_variables(inst) != free_variables(fam1.predicate))
    end

    # -----------------------------------------------------------------------
    # 4. Reviewed Foundation Extensionality Bridge Negative Tests (Stage PC5)
    # -----------------------------------------------------------------------
    @testset "Foundation extensionality bridge rejects pseudo-equalities" begin
        base = _build_pc001_base_theory("pc001_extneg")
        res = SS._prove_pc001_union_assoc(
            base.theory, base.L, base.I, base.RJ, base.X, base.idx_bwd,
            prov.capabilities, prov.issuers; prefix="pc001_extneg")
        t4 = res.theory
        decl_A, decl_B = res.left_union.carrier, res.right_union.carrier

        # One-sided inclusion only (ab passed twice)
        @test_throws ArgumentError SS._certify_foundation_extensional_equality(
            t4, decl_A, decl_B, res.ab_theorem, res.ab_theorem,
            prov.capabilities, "settheory.parameterized_separation_union.v1")

        # Swapped direction (ba, ab)
        @test_throws ArgumentError SS._certify_foundation_extensional_equality(
            t4, decl_A, decl_B, res.ba_theorem, res.ab_theorem,
            prov.capabilities, "settheory.parameterized_separation_union.v1")

        # Wrong carrier (A, L)
        @test_throws ArgumentError SS._certify_foundation_extensional_equality(
            t4, decl_A, base.L, res.ab_theorem, res.ba_theorem,
            prov.capabilities, "settheory.parameterized_separation_union.v1")

        # Unrelated theorem (coverage theorem)
        @test_throws ArgumentError SS._certify_foundation_extensional_equality(
            t4, decl_A, decl_B, res.left_union.coverage_theorem, res.ba_theorem,
            prov.capabilities, "settheory.parameterized_separation_union.v1")

        # Inactive capability
        @test_throws ArgumentError SS._certify_foundation_extensional_equality(
            t4, decl_A, decl_B, res.ab_theorem, res.ba_theorem,
            prov.capabilities, "settheory.functional_replacement.v1")

        # Unknown capability
        @test_throws ArgumentError SS._certify_foundation_extensional_equality(
            t4, decl_A, decl_B, res.ab_theorem, res.ba_theorem,
            prov.capabilities, "settheory.nonexistent.v1")
    end

    # -----------------------------------------------------------------------
    # 5. Independent Finite-Set Semantic Oracle (Stage PC9 + 17.1 Counterexample)
    # -----------------------------------------------------------------------
    @testset "Independent mathematical oracle & Stage 17.1 guard counterexample" begin
        function _eval_union_assoc(L, I, J_map, X_map; drop_guard::Bool=false)
            A = union(Set{Any}(), (Set{Any}(X_map[i]) for i in I)...)
            B_l = Dict{Any,Set{Any}}()
            for l in L
                B_l[l] = Set{Any}(x for x in A if any(i -> (drop_guard || (i in J_map[l])) && (x in X_map[i]), I))
            end
            B = union(Set{Any}(), values(B_l)...)
            return (A=A, B_l=B_l, B=B)
        end

        # Case 1: L = empty, I = empty
        r_empty = _eval_union_assoc(Set(), Set(), Dict(), Dict())
        @test r_empty.A == r_empty.B == Set()

        # Case 2: Partial J_l = empty, overlapping J_l, duplicate X_i, shared elements
        L2 = [1, 2, 3]
        J2 = Dict(1 => Set([:i1, :i2]), 2 => Set([:i2]), 3 => Set())
        I2 = Set([:i1, :i2])
        X2 = Dict(:i1 => Set([:a, :b]), :i2 => Set([:b, :c]))
        r2 = _eval_union_assoc(L2, I2, J2, X2)
        @test r2.A == r2.B == Set([:a, :b, :c])
        @test r2.B_l[3] == Set()

        # Case 3: Broken index covering (i2 not in any J_l) => A != B!
        J3 = Dict(1 => Set([:i1]))
        r3 = _eval_union_assoc([1], Set([:i1, :i2]), J3, X2)
        @test r3.A != r3.B

        # Case 4 (Stage 17.1 critical counterexample):
        # L={0,1}, J_0={0}, J_1={1}, X_0={:a}, X_1={:b}
        # Dropping guard gives B_0 = B_1 = {:a, :b} even though B == A == {:a, :b}!
        L4 = [0, 1]
        J4 = Dict(0 => Set([0]), 1 => Set([1]))
        I4 = Set([0, 1])
        X4 = Dict(0 => Set([:a]), 1 => Set([:b]))
        r4_ok = _eval_union_assoc(L4, I4, J4, X4; drop_guard=false)
        r4_bad = _eval_union_assoc(L4, I4, J4, X4; drop_guard=true)
        @test r4_ok.A == r4_ok.B == Set([:a, :b])
        @test r4_ok.B_l[0] == Set([:a]) && r4_ok.B_l[1] == Set([:b])
        @test r4_bad.B == r4_bad.A # outer union still matches!
        @test r4_bad.B_l[0] != Set([:a]) # inner family contract VIOLATED!
    end

    # -----------------------------------------------------------------------
    # 6. Internal Replay Artifact Round-Trip (In-Process Check)
    # -----------------------------------------------------------------------
    @testset "Parameterized separation union replay artifact round-trip" begin
        base = _build_pc001_base_theory("pc001_rep")
        res = SS._prove_pc001_union_assoc(
            base.theory, base.L, base.I, base.RJ, base.X, base.idx_bwd,
            prov.capabilities, prov.issuers; prefix="pc001_rep")
        art = SS._export_parameterized_replay_artifact(res.right_union)
        replayed = SS._replay_parameterized_separation_union(
            res.left_union.theory, art, prov.capabilities, prov.issuers)
        @test semantic_digest(replayed.carrier) == semantic_digest(res.right_union.carrier)
        @test replayed.certificate.digest == res.right_union.certificate.digest
        @test replayed.family.digest == res.right_union.family.digest
    end
end
