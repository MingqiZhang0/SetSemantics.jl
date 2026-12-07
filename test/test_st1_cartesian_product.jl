using Test
using SetSemantics
using Algebra

@testset "JMC-ST1: Constructed Cartesian Products, Public Carrier Interface & Direct Product Algebras" begin
    t0 = TheorySnapshot()
    t0, A = algebraic_carrier(t0, "alg.st1.A", "A")
    t0, B = algebraic_carrier(t0, "alg.st1.B", "B")
    t0, C = algebraic_carrier(t0, "alg.st1.C", "C")

    @testset "ST1-E: Auto-generated ProductPresentation & Binary Operation Consumption" begin
        t1, pres, prod_res = constructed_product_presentation(t0, A, "alg.st1.AxA", "A × A")
        @test pres isa ProductPresentation
        @test pres.product_carrier.decl isa AbstractCarrierDeclaration
        @test carrier_provenance_kind(pres.product_carrier) === :foundation_constructed

        # Binary operation directly consumes the ST1-constructed ProductPresentation
        t2, mul_op = binary_operation(t1, pres, "alg.st1.mul", "mul")
        @test mul_op isa BinaryOperation
        @test mul_op.presentation == pres
    end

    @testset "ST1-F: Generic Direct Product of User-Defined Idempotent Unary Algebras + Re-consumption" begin
        t1, fA = unary_operation(t0, A, A, "alg.st1.fA", "fA")
        t1, fB = unary_operation(t1, B, B, "alg.st1.fB", "fB")

        idemp_A_f = forall_in(A.symbol; name=:a, kind=ObjectKind) do a, ctx
            fa = apply_term(fA.op_sym, a; context=ctx)
            element_equality_formula(A.symbol, apply_term(fA.op_sym, fa; context=ctx), fa;
                formation_context=ctx)
        end
        idemp_B_f = forall_in(B.symbol; name=:b, kind=ObjectKind) do b, ctx
            fb = apply_term(fB.op_sym, b; context=ctx)
            element_equality_formula(B.symbol, apply_term(fB.op_sym, fb; context=ctx), fb;
                formation_context=ctx)
        end
        t1, idemp_A = declare_axiom(t1, "alg.st1.idemp_A", "IdempA", idemp_A_f)
        t1, idemp_B = declare_axiom(t1, "alg.st1.idemp_B", "IdempB", idemp_B_f)

        dp = construct_direct_product_unary_algebra(
            t1, A, fA, B, fB, "alg.st1.AxB_dp", "A × B";
            f_A_idempotent=idemp_A, f_B_idempotent=idemp_B)
        @test dp.product_carrier.decl isa AbstractCarrierDeclaration
        @test carrier_provenance_kind(dp.product_carrier) === :foundation_constructed
        @test dp.totality_theorem isa Theorem
        @test dp.functionality_theorem isa Theorem
        @test dp.idempotent_theorem isa Theorem
        @test verification_class(dp.totality_theorem) === KernelChecked
        @test verification_class(dp.functionality_theorem) === KernelChecked
        @test verification_class(dp.idempotent_theorem) === KernelChecked

        # Re-consumption: P × C (recursive product on the direct product carrier!)
        dp_c = construct_cartesian_product_carrier(
            dp.theory, dp.product_carrier, C, "alg.st1.AxB_x_C", "(A × B) × C")
        @test dp_c.product_carrier.decl isa AbstractCarrierDeclaration
        @test declaration_ref(dp.product_carrier.decl) in carrier_dependencies(dp_c.product_carrier.decl)
    end
end
