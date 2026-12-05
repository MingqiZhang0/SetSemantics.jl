@testset "ALG0 & ALG1 — Formation, Product Presentation & Negative Structure Checks" begin
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G = algebraic_carrier(t0, "Test.G", "Carrier G")
    t2, H = algebraic_carrier(t1, "Test.H", "Carrier H")

    # ALG0-A boundary verification: ProductSetTerm is a FormalTerm, not an admitted SetDeclaration,
    # so map_candidate genuinely rejects it (no bypass).
    prod_term = product_set(G.symbol, G.symbol)
    @test prod_term isa ProductSetTerm
    @test_throws MethodError map_candidate(t2, "Test.direct_mu", "Direct product op", prod_term, prod_term, G.decl)

    # ALG0-B: Abstract Setoid Product Presentation succeeds via pure Tier A public API
    t3, opG = binary_operation(t2, G, "Test.opG", "Binary op on G")
    mG = magma(G, opG)
    @test algebra_carrier(mG) == G
    @test operation(mG) == opG

    # Carrier mismatch rejected
    @test_throws ArgumentError magma(H, opG)

    # Magma does not automatically become Semigroup; unrelated axiom rejected
    t4, bogus_ax = declare_axiom(t3, "Test.bogus", "Unrelated axiom",
        forall_in(G.symbol, x -> element_equality_formula(G.symbol, x, x)))
    @test_throws ArgumentError semigroup(t4, mG, bogus_ax)

    # Valid Semigroup -> Monoid -> Group
    t5, sgG = declare_semigroup(t4, mG, "Test.sgG", "Semigroup G")
    @test forget_to_magma(sgG) == mG

    t6, monG = declare_monoid(t5, sgG, "Test.monG", "Monoid G")
    @test forget_to_semigroup(monG) == sgG

    # Wrong identity evidence rejected
    @test_throws ArgumentError monoid(t6, sgG, monG.identity_map, monG.identity_resp_ref, monG.identity_constant, bogus_ax, monG.right_identity)

    t7, grpG = declare_group(t6, monG, "Test.grpG", "Group G")
    @test forget_to_monoid(grpG) == monG

    # Wrong inverse evidence rejected
    @test_throws ArgumentError group(t7, monG, grpG.inverse_map, grpG.inverse_resp_ref, bogus_ax, grpG.right_inverse)
end
