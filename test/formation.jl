@testset "ALG0, ALG1 & ALG-C — Formation, Nonemptiness, Qualification & Identity" begin
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G = algebraic_carrier(t0, "Test.G", "Carrier G")
    t2, H = algebraic_carrier(t1, "Test.H", "Carrier H")

    # ALG0-A boundary verification: ProductSetTerm is a FormalTerm, not an admitted SetDeclaration
    prod_term = product_set(G.symbol, G.symbol)
    @test prod_term isa ProductSetTerm
    @test_throws MethodError map_candidate(t2, "Test.direct_mu", "Direct product op", prod_term, prod_term, G.decl)

    # ALG0-B: Abstract Setoid Product Presentation succeeds via pure Tier A public API
    t3, opG = binary_operation(t2, G, "Test.opG", "Binary op on G")
    mG = magma(t3, G, opG)
    @test algebra_carrier(mG) == G
    @test operation(mG) == opG

    # Carrier mismatch rejected
    @test_throws ArgumentError magma(H, opG)

    # ALG-C02: Direct Julia type constructors CANNOT bypass qualification checks
    t4, bogus_ax = declare_axiom(t3, "Test.bogus", "Unrelated axiom",
        forall_in(G.symbol, x -> element_equality_formula(G.symbol, x, x)))
    @test_throws MethodError Semigroup(mG, bogus_ax)
    @test_throws MethodError Magma(H, opG)
    @test_throws ArgumentError semigroup(t4, mG, bogus_ax)

    # Foreign TheorySnapshot rejected
    t_foreign = TheorySnapshot(SemanticSetCore())
    @test_throws UnknownDeclarationReferenceError semigroup(t_foreign, mG, bogus_ax)

    # Valid Semigroup -> Monoid (with explicit nonemptiness!) -> Group
    t5, sgG = declare_semigroup(t4, mG, "Test.sgG", "Semigroup G")
    @test forget_to_magma(sgG) == mG

    t6, monG = declare_monoid(t5, sgG, "Test.monG", "Monoid G")
    @test forget_to_semigroup(monG) == sgG
    @test canonicalize(statement(monG.nonempty)) == canonicalize(carrier_nonempty_formula(G.symbol))

    # ALG-C01: Wrong nonemptiness evidence rejected (cannot qualify empty carrier as Monoid)
    @test_throws ArgumentError monoid(t6, sgG, bogus_ax, monG.identity_map, monG.identity_resp_ref,
        monG.identity_constant, monG.left_identity, monG.right_identity)

    # Wrong identity evidence rejected
    @test_throws ArgumentError monoid(t6, sgG, monG.nonempty, monG.identity_map, monG.identity_resp_ref,
        monG.identity_constant, bogus_ax, monG.right_identity)

    t7, grpG = declare_group(t6, monG, "Test.grpG", "Group G")
    @test forget_to_monoid(grpG) == monG
    @test_throws MethodError Group(monG, grpG.inverse_map, grpG.inverse_sym, grpG.inverse_resp_ref, bogus_ax, bogus_ax)

    # Wrong inverse evidence rejected
    @test_throws ArgumentError group(t7, monG, grpG.inverse_map, grpG.inverse_resp_ref, bogus_ax, grpG.right_inverse)

    # ALG-C03: Two distinct operations on the SAME carrier coexist cleanly in one TheorySnapshot
    t8, opG2 = binary_operation(t7, G, "Test.opG2", "Second binary op on G")
    mG2 = magma(t8, G, opG2)
    @test structure_identity(mG) != structure_identity(mG2)
    @test operation_key(opG) != operation_key(opG2)
    t9, thm_id1 = prove_identity_uniqueness(t8, mG)
    t10, thm_id2 = prove_identity_uniqueness(t9, mG2)
    @test verification_class(thm_id1) == KernelChecked
    @test verification_class(thm_id2) == KernelChecked
    @test declaration_ref(thm_id1) != declaration_ref(thm_id2)
end
