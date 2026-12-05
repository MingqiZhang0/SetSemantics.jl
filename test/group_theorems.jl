@testset "ALG2..ALG5 — KernelChecked Abstract Algebra Theorems & Provenance" begin
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G_car = algebraic_carrier(t0, "Grp.G", "Abstract Group G")
    t2, opG   = binary_operation(t1, G_car, "Grp.opG", "Multiplication on G")
    mG        = magma(G_car, opG)

    # ALG2: True Identity Uniqueness on Magma (NO associativity declared yet!)
    t3, thm_id_uniq = prove_identity_uniqueness(t2, mG)
    @test verification_class(thm_id_uniq) === KernelChecked
    @test canonicalize(statement(thm_id_uniq)) == canonicalize(identity_uniqueness_formula(mG))
    rep_id = explain(t3, thm_id_uniq)
    @test rep_id isa ProvenanceReport
    id_ax_keys = Set(semantic_key(lookup(t3, r)) for r in axiom_dependencies(t3, thm_id_uniq))
    @test id_ax_keys == Set(["Grp.opG.pair_exists"]) # ZERO associativity!

    # ALG3: True Inverse Uniqueness on Monoid
    t4, sgG  = declare_semigroup(t3, mG, "Grp.sgG", "Semigroup G")
    t5, monG = declare_monoid(t4, sgG, "Grp.monG", "Monoid G")
    t6, thm_inv_uniq = prove_inverse_uniqueness(t5, monG)
    @test verification_class(thm_inv_uniq) === KernelChecked
    @test canonicalize(statement(thm_inv_uniq)) == canonicalize(inverse_uniqueness_formula(monG))
    inv_ax_keys = Set(semantic_key(lookup(t6, r)) for r in axiom_dependencies(t6, thm_inv_uniq))
    @test "Grp.sgG.associativity" in inv_ax_keys
    @test "Grp.monG.left_identity" in inv_ax_keys
    @test "Grp.monG.right_identity" in inv_ax_keys
    @test "Grp.opG.pair_exists" in inv_ax_keys

    # ALG4: True Left Cancellation on Group
    t7, grpG = declare_group(t6, monG, "Grp.grpG", "Group G")
    t8, thm_lcan_G = prove_left_cancellation(t7, grpG)
    @test verification_class(thm_lcan_G) === KernelChecked
    @test canonicalize(statement(thm_lcan_G)) == canonicalize(left_cancellation_formula(grpG))
    lcan_ax_keys = Set(semantic_key(lookup(t8, r)) for r in axiom_dependencies(t8, thm_lcan_G))
    @test "Grp.grpG.left_inverse" in lcan_ax_keys
    @test "Grp.sgG.associativity" in lcan_ax_keys

    # ALG5: Group Homomorphism f : G -> H preserves identity (proved via left cancellation in H)
    t9,  H_car = algebraic_carrier(t8, "Grp.H", "Abstract Group H")
    t10, opH   = binary_operation(t9, H_car, "Grp.opH", "Multiplication on H")
    mH         = magma(H_car, opH)
    t11, sgH   = declare_semigroup(t10, mH, "Grp.sgH", "Semigroup H")
    t12, monH  = declare_monoid(t11, sgH, "Grp.monH", "Monoid H")
    t13, grpH  = declare_group(t12, monH, "Grp.grpH", "Group H")
    t14, thm_lcan_H = prove_left_cancellation(t13, grpH)

    t15, hom = declare_group_homomorphism(t14, grpG, grpH, "Grp.hom", "Homomorphism f : G -> H")
    t16, thm_hom_id = prove_homomorphism_preserves_identity(t15, hom, thm_lcan_H)
    @test verification_class(thm_hom_id) === KernelChecked
    @test canonicalize(statement(thm_hom_id)) == canonicalize(homomorphism_preserves_identity_formula(hom))

    # Provenance: depends on left_cancellation(H) and preserves_mul, NOT an assumed identity preservation
    hom_thm_keys = Set(semantic_key(lookup(t16, r)) for r in theorem_dependencies(t16, thm_hom_id))
    @test "Grp.H.left_cancellation" in hom_thm_keys
    hom_ax_keys = Set(semantic_key(lookup(t16, r)) for r in axiom_dependencies(t16, thm_hom_id))
    @test "Grp.hom.preserves_mul" in hom_ax_keys
end
