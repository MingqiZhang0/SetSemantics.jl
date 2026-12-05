@testset "ALG2..5 & ALG-G1..G4 — KernelChecked Group, Homomorphism, Abelian & Subgroup Theorems" begin
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G_car = algebraic_carrier(t0, "Grp.G", "Group G")
    t2, opG = binary_operation(t1, G_car, "Grp.opG", "Multiplication on G")
    mG = magma(t2, G_car, opG)

    # 1. Identity uniqueness in Magma
    t3, thm_id = prove_identity_uniqueness(t2, mG)
    @test verification_class(thm_id) == KernelChecked

    # 2. Semigroup -> Monoid -> Inverse uniqueness
    t4, sgG = declare_semigroup(t3, mG, "Grp.sgG", "Semigroup G")
    t5, monG = declare_monoid(t4, sgG, "Grp.monG", "Monoid G")
    t6, thm_inv_uniq = prove_inverse_uniqueness(t5, monG)
    @test verification_class(thm_inv_uniq) == KernelChecked

    # 3. Group -> Left & Right Cancellation
    t7, grpG = declare_group(t6, monG, "Grp.grpG", "Group G")
    t8, thm_lcan = prove_left_cancellation(t7, grpG)
    @test verification_class(thm_lcan) == KernelChecked
    t9, thm_rcan = prove_right_cancellation(t8, grpG)
    @test verification_class(thm_rcan) == KernelChecked

    # 4. Double inverse, Identity inverse, Product inverse (shoes-and-socks)
    t10, thm_dinv = prove_double_inverse(t9, grpG, thm_inv_uniq)
    @test verification_class(thm_dinv) == KernelChecked
    t11, thm_einv = prove_identity_inverse(t10, grpG, thm_inv_uniq)
    @test verification_class(thm_einv) == KernelChecked
    t12, thm_pinv = prove_product_inverse(t11, grpG, thm_inv_uniq)
    @test verification_class(thm_pinv) == KernelChecked

    # 5. AbelianGroup & Abelian product inverse (a*b)^-1 = a^-1 * b^-1
    t13, abG = declare_abelian_group(t12, grpG, "Grp.abG", "Abelian Group G")
    @test forget_to_group(abG) == grpG
    t14, thm_ab_pinv = prove_abelian_product_inverse(t13, abG, thm_pinv)
    @test verification_class(thm_ab_pinv) == KernelChecked

    # 6. Group Homomorphisms: preserves identity, preserves inverse, identity hom, composition, isomorphism
    t15, H_car = algebraic_carrier(t14, "Grp.H", "Group H")
    t16, opH = binary_operation(t15, H_car, "Grp.opH", "Multiplication on H")
    mH = magma(t16, H_car, opH)
    t17, sgH = declare_semigroup(t16, mH, "Grp.sgH", "Semigroup H")
    t18, monH = declare_monoid(t17, sgH, "Grp.monH", "Monoid H")
    t19, thm_inv_uniq_H = prove_inverse_uniqueness(t18, monH)
    t20, grpH = declare_group(t19, monH, "Grp.grpH", "Group H")
    t21, thm_lcan_H = prove_left_cancellation(t20, grpH)

    t22, hom_f = declare_group_homomorphism(t21, grpG, grpH, "Grp.f", "Homomorphism f: G -> H")
    t23, thm_pres_id = prove_homomorphism_preserves_identity(t22, hom_f, thm_lcan_H)
    @test verification_class(thm_pres_id) == KernelChecked
    t24, thm_pres_inv = prove_homomorphism_preserves_inverse(t23, hom_f, thm_pres_id, thm_inv_uniq_H)
    @test verification_class(thm_pres_inv) == KernelChecked

    # Identity homomorphism (preserves_multiplication is a KernelChecked Theorem!)
    t25, id_ax, id_mul_thm, id_hom_G = declare_identity_homomorphism(t24, grpG, "Grp.idG", "Identity on G")
    @test verification_class(id_mul_thm) == KernelChecked
    @test id_hom_G.preserves_multiplication == id_mul_thm

    # Composition of homomorphisms: f : G -> H, g : H -> K, h = g ∘ f : G -> K
    t26, K_car = algebraic_carrier(t25, "Grp.K", "Group K")
    t27, opK = binary_operation(t26, K_car, "Grp.opK", "Multiplication on K")
    t28, sgK = declare_semigroup(t27, magma(t27, K_car, opK), "Grp.sgK", "Semigroup K")
    t29, monK = declare_monoid(t28, sgK, "Grp.monK", "Monoid K")
    t30, grpK = declare_group(t29, monK, "Grp.grpK", "Group K")
    t31, hom_g = declare_group_homomorphism(t30, grpH, grpK, "Grp.g", "Homomorphism g: H -> K")

    t32, h_decl, h_sym, h_resp = Algebra._admit_total_map(t31, "Grp.h", "Composite map h", G_car.decl, K_car.decl)
    t33, comp_ax = declare_axiom(t32, "Grp.h_comp", "h = g o f",
        map_composition_formula(G_car.symbol, K_car.symbol, hom_f.map_sym, hom_g.map_sym, h_sym))
    t34, comp_thm, hom_h = prove_homomorphism_composition(t33, hom_f, hom_g, h_decl, h_resp, comp_ax)
    @test verification_class(comp_thm) == KernelChecked
    @test hom_h.preserves_multiplication == comp_thm

    # Constructive GroupIsomorphism (id_G is an isomorphism G -> G)
    t35, rt_ax = declare_axiom(t34, "Grp.idG_rt", "id_G o id_G = id_G",
        roundtrip_identity_formula(G_car.symbol, id_hom_G.map_sym, id_hom_G.map_sym))
    iso_id = group_isomorphism(t35, id_hom_G, id_hom_G, rt_ax, rt_ax)
    @test iso_id isa GroupIsomorphism

    # 7. ALG-G4: Subgroup one-step criterion -> contains identity (KernelChecked!)
    t36, S_sub = algebraic_carrier(t35, "Grp.Sub", "Subgroup carrier H_sub")
    t37, incl_decl, incl_sym, incl_resp = Algebra._admit_total_map(t36, "Grp.Sub.incl", "Inclusion H_sub -> G", S_sub.decl, G_car.decl)
    t38, sub_ne = declare_axiom(t37, "Grp.Sub.nonempty", "H_sub nonempty", carrier_nonempty_formula(S_sub.symbol))
    t39, sub_1step = declare_axiom(t38, "Grp.Sub.onestep", "H_sub one-step criterion",
        one_step_subgroup_criterion_formula(grpG, S_sub, incl_sym))
    t40, thm_sub_id = prove_subgroup_contains_identity(t39, grpG, S_sub, incl_sym, sub_ne, sub_1step)
    @test verification_class(thm_sub_id) == KernelChecked
end
