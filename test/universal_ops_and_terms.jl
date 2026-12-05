@testset "ALG-U0..U3 & ALG-R — Universal Operations, Terms & Ring/Module Stress Test" begin
    t0 = TheorySnapshot(SemanticSetCore())
    t1, R = algebraic_carrier(t0, "Ring.R", "Ring carrier R")
    t2, M = algebraic_carrier(t1, "Ring.M", "Module carrier M")
    t3, C = algebraic_carrier(t2, "Ring.C", "Third carrier C")

    # ALG-U2: Singleton carrier & Nullary operation (0 : 1 → R)
    t4, one = declare_singleton_carrier(t3, "Ring.one", "Terminal singleton 1")
    t5, zero_op = declare_nullary_operation(t4, one, R, "Ring.zero", "Zero constant 0")
    @test arity(zero_op) == 0
    @test output_sort(operation_signature(zero_op)).decl == R.decl

    # ALG-U0: Unary operation (- : R → R)
    t6, neg_op = unary_operation(t5, R, R, "Ring.neg", "Additive inverse -")
    @test arity(neg_op) == 1
    @test input_sorts(operation_signature(neg_op))[1].decl == R.decl

    # ALG-R: Two binary operations (+ and *) on the SAME carrier R
    t7, add_op = binary_operation(t6, R, "Ring.add", "Ring addition +")
    t8, mul_op = binary_operation(t7, R, "Ring.mul", "Ring multiplication *")
    @test arity(add_op) == 2
    @test arity(mul_op) == 2

    # Additive abelian group + multiplicative monoid sharing carrier R
    m_add = magma(t8, R, add_op)
    t9, sg_add = declare_semigroup(t8, m_add, "Ring.add_sg", "Additive semigroup")
    t10, mon_add = declare_monoid(t9, sg_add, "Ring.add_mon", "Additive monoid")
    t11, grp_add = declare_group(t10, mon_add, "Ring.add_grp", "Additive group")
    t12, ab_add = declare_abelian_group(t11, grp_add, "Ring.add_ab", "Additive abelian group")

    m_mul = magma(t12, R, mul_op)
    t13, sg_mul = declare_semigroup(t12, m_mul, "Ring.mul_sg", "Multiplicative semigroup")
    # Reuse the verified nonemptiness evidence from mon_add!
    t14, mon_mul = declare_monoid(t13, sg_mul, "Ring.mul_mon", "Multiplicative monoid"; nonempty=mon_add.nonempty)
    @test structure_identity(mon_add) != structure_identity(mon_mul)

    # Distributivity formula formation over both operations
    ldist = left_distributivity_formula(add_op, mul_op)
    rdist = right_distributivity_formula(add_op, mul_op)
    @test ldist isa FormalFormula
    @test rdist isa FormalFormula
    t15, ldist_ax = declare_axiom(t14, "Ring.left_dist", "Left distributivity", ldist)
    @test lookup(t15, declaration_ref(ldist_ax)) == ldist_ax

    # ALG-U1: Heterogeneous binary operation (scalar multiplication R × M → M)
    t16, smul = heterogeneous_binary_operation(t15, R, M, M, "Mod.smul", "Scalar multiplication")
    @test arity(smul) == 2
    @test input_sorts(operation_signature(smul))[1].decl == R.decl
    @test input_sorts(operation_signature(smul))[2].decl == M.decl
    @test output_sort(operation_signature(smul)).decl == M.decl

    # ALG-U1: Ternary operation (R × M × C → M)
    t17, tern = ternary_operation(t16, R, M, C, M, "Tern.op", "Ternary op")
    @test arity(tern) == 3

    # ALG-U3: Algebraic terms & elaboration
    a = alg_var("a", R); b = alg_var("b", R); c = alg_var("c", R)
    v = alg_var("v", M); w = alg_var("w", C)

    # Sort mismatch & arity mismatch rejected
    @test_throws ArgumentError alg_app(add_op, a, v)
    @test_throws ArgumentError alg_app(add_op, a)
    @test_throws ArgumentError alg_app(smul, v, a)

    # Nested mixed-operation term: a · (b + c) = (a · b) + (a · c)
    lhs_dist = alg_app(mul_op, a, alg_app(add_op, b, c))
    rhs_dist = alg_app(add_op, alg_app(mul_op, a, b), alg_app(mul_op, a, c))
    f_dist = elaborate_term_equation(lhs_dist, rhs_dist)
    @test f_dist isa FormalFormula

    # Nested heterogeneous term: (a · b) * v = a * (b * v)
    lhs_act = alg_app(smul, alg_app(mul_op, a, b), v)
    rhs_act = alg_app(smul, a, alg_app(smul, b, v))
    f_act = elaborate_term_equation(lhs_act, rhs_act)
    @test f_act isa FormalFormula

    # Nullary + unary term: -(0) = 0
    zero_t = alg_app(zero_op)
    f_neg0 = elaborate_term_equation(alg_app(neg_op, zero_t), zero_t)
    @test f_neg0 isa FormalFormula

    # Ternary term: tern(a, v, w) = v
    f_tern = elaborate_term_equation(alg_app(tern, a, v, w), v)
    @test f_tern isa FormalFormula
end
