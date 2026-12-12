using Test
using SetSemantics
using Algebra

# Helper: build a formal UnitalRing in a fresh TheorySnapshot
function _make_formal_unital_ring(prefix::String="p3a_r"; t=TheorySnapshot(SemanticSetCore()))
    t, R_car = algebraic_carrier(t, "$(prefix).R", "Ring $(prefix)")
    t, add_op = binary_operation(t, R_car, "$(prefix).add", "add")
    t, mul_op = binary_operation(t, R_car, "$(prefix).mul", "mul")
    t, add_sg = declare_semigroup(t, magma(t, R_car, add_op), "$(prefix).add_sg", "add sg")
    t, add_mon = declare_monoid(t, add_sg, "$(prefix).add_mon", "add mon")
    t, add_grp = declare_group(t, add_mon, "$(prefix).add_grp", "add grp")
    t, add_ag = declare_abelian_group(t, add_grp, "$(prefix).add_ag", "add ag")
    t, mul_sg = declare_semigroup(t, magma(t, R_car, mul_op), "$(prefix).mul_sg", "mul sg")
    t, r = declare_ring(t, add_ag, mul_sg, "$(prefix).ring", "ring")
    t, ur = declare_unital_ring(t, r, "$(prefix).uring", "unital ring")
    return t, ur, R_car, add_op, mul_op
end

# Helper: build effective RingRoleBindings for Z/nZ
function _make_zmodn_bindings(n::Int; name::String="Z/$(n)Z")
    t = TheorySnapshot(SemanticSetCore())
    t, S_car = algebraic_carrier(t, "zmod$(n).S", name)
    t, sc = declare_singleton_carrier(t, "zmod$(n).1", "1")
    t, z_op = declare_nullary_operation(t, sc, S_car, "zmod$(n).0", "0")
    t, o_op = declare_nullary_operation(t, sc, S_car, "zmod$(n).one", "1")
    t, neg_op = unary_operation(t, S_car, S_car, "zmod$(n).neg", "-")
    t, add_op = binary_operation(t, S_car, "zmod$(n).add", "+")
    t, mul_op = binary_operation(t, S_car, "zmod$(n).mul", "*")

    elems = collect(0:(n-1))
    ec = finite_carrier_representation(t, S_car, elems;
        eq_decider=(x, y) -> mod(x - y, n) == 0 ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, (x, y) -> mod(x + y, n))
    eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, (x, y) -> mod(x * y, n))
    eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, x -> mod(-x, n))
    eff_z   = callback_operation_realization(t, z_op, EffectiveCarrier[], ec, () -> 0)
    eff_o   = callback_operation_realization(t, o_op, EffectiveCarrier[], ec, () -> mod(1, n))

    spec = generative_theory_spec(t, AlgebraicCarrier[S_car],
        UniversalOperation[z_op, o_op, neg_op, add_op, mul_op], EquationalLaw[])
    rep = effective_representation(spec, [ec], [eff_z, eff_o, eff_neg, eff_add, eff_mul])
    b = ring_role_bindings(ec, eff_add, eff_mul, 0;
        neg_op=eff_neg, one_val=mod(1, n), has_one=true, ring_name=name)
    return (theory=t, spec=spec, rep=rep, bindings=b, carrier=S_car,
            add_op=add_op, mul_op=mul_op, neg_op=neg_op, zero_op=z_op, one_op=o_op)
end

# Helper: build effective RingRoleBindings for M_2(F_2) (noncommutative, 16 elements)
function _make_m2_f2_bindings()
    t = TheorySnapshot(SemanticSetCore())
    t, S_car = algebraic_carrier(t, "m2f2.S", "M_2(F_2)")
    t, add_op = binary_operation(t, S_car, "m2f2.add", "+")
    t, mul_op = binary_operation(t, S_car, "m2f2.mul", "*")
    t, neg_op = unary_operation(t, S_car, S_car, "m2f2.neg", "-")

    elems = [(a, b, c, d) for a in 0:1, b in 0:1, c in 0:1, d in 0:1][:]
    m_add(A, B) = (xor(A[1], B[1]), xor(A[2], B[2]), xor(A[3], B[3]), xor(A[4], B[4]))
    m_mul(A, B) = (
        mod(A[1]*B[1] + A[2]*B[3], 2), mod(A[1]*B[2] + A[2]*B[4], 2),
        mod(A[3]*B[1] + A[4]*B[3], 2), mod(A[3]*B[2] + A[4]*B[4], 2))
    ec = finite_carrier_representation(t, S_car, elems)
    eff_add = freeze_operation_callback(t, add_op, [ec, ec], ec, m_add)
    eff_mul = freeze_operation_callback(t, mul_op, [ec, ec], ec, m_mul)
    eff_neg = freeze_operation_callback(t, neg_op, [ec], ec, A -> A)
    return ring_role_bindings(ec, eff_add, eff_mul, (0, 0, 0, 0);
        neg_op=eff_neg, one_val=(1, 0, 0, 1), has_one=true, ring_name="M_2(F_2)")
end

@testset "Algebra Phase 3A: Ring-Theoretic Properties, Units, Zero Divisors, Domains & Fields" begin

    @testset "1. KernelChecked Formal Theorems & ST0 Formal Carriers" begin
        t, ur, R_car, add_op, mul_op = _make_formal_unital_ring("p3a_thm")

        # U1: 1 is a unit
        t, thm_u1 = prove_one_is_unit(t, ur)
        @test thm_u1 isa Theorem

        # U2: unit inverse uniqueness
        t, thm_u2 = prove_unit_inverse_uniqueness(t, ur)
        @test thm_u2 isa Theorem

        # ST0 formal unit carrier R× = {a ∈ R : Unit(a)} (recovered after ST0 ImpliesFormula fix)
        t_pre_u = t
        t, u_car, u_inc, u_compat = construct_formal_unit_carrier(t_pre_u, ur)
        @test u_compat isa Theorem
        @test u_car isa AlgebraicCarrier
        @test u_inc isa SubcarrierInclusion
        @test u_inc.sub_carrier == u_car
        @test u_inc.parent_carrier == algebra_carrier(ur)

        # ST0 formal center carrier Z(R) = {a ∈ R : ∀r ∈ R, a·r = r·a} (recovered after ST0 ImpliesFormula fix)
        t_pre_z = t
        t, z_car, z_inc, z_compat = construct_formal_center_carrier(t_pre_z, ur.ring)
        @test z_compat isa Theorem
        @test z_car isa AlgebraicCarrier
        @test z_inc isa SubcarrierInclusion
        @test z_inc.sub_carrier == z_car
        @test z_inc.parent_carrier == algebra_carrier(ur.ring)

        # Constructive IntegralDomain: disjunctive NZD ⇒ negated NZD
        t, cr = declare_commutative_ring(t, ur, "p3a_thm.cr", "CR")
        t, id = declare_integral_domain(t, cr, "p3a_thm.id", "ID")
        t, thm_d2n = prove_disjunctive_nzd_implies_negated(t, id)
        @test thm_d2n isa Theorem

        # DivisionRing F2: nonzero right cancellation & F6: commutative DivisionRing is Field
        t, dr = declare_division_ring(t, ur, "p3a_thm.dr", "DR")
        t, thm_rc = prove_division_ring_nonzero_right_cancellation(t, dr)
        @test thm_rc isa Theorem
        fld = prove_commutative_division_ring_is_field(t, dr, cr.mul_commutativity)
        @test fld isa Field

        # UnitalRingHomomorphism preserves units
        t, ur2, _, _, _ = _make_formal_unital_ring("p3a_s"; t=t)
        t, rh = declare_ring_homomorphism(t, ur.ring, ur2.ring, "p3a_hom", "f")
        t, p1_ev = declare_axiom(t, "p3a_hom.one", "f(1)=1", unital_one_preservation_formula(ur, ur2, rh.additive_hom.map_sym))
        uh = unital_ring_homomorphism(t, ur, ur2, rh, p1_ev)
        t, thm_hpu = prove_unital_hom_preserves_units(t, uh)
        @test thm_hpu isa Theorem

        # Constructive logic table records classical vs constructive boundaries
        @test any(e -> e.from == :disjunctive_nzd && e.to == :negated_nzd && e.constructively_provable, CONSTRUCTIVE_LOGIC_IMPLICATIONS)
        @test any(e -> e.from == :negated_nzd && e.to == :disjunctive_nzd && !e.constructively_provable, CONSTRUCTIVE_LOGIC_IMPLICATIONS)
    end

    @testset "2. Finite Ring Contrast: Z/2Z, Z/5Z, Z/4Z, Z/6Z, Z/8Z, Z/12Z" begin
        for n in (2, 5)
            z = _make_zmodn_bindings(n)
            rep = inspect_ring_properties(z.bindings)
            @test rep.ring_axioms.status == :VERIFIED
            @test rep.is_commutative.status == :VERIFIED
            @test rep.is_nontrivial.status == :VERIFIED
            @test rep.is_integral_domain.status == :VERIFIED
            @test rep.is_division_ring.status == :VERIFIED
            @test rep.is_field.status == :VERIFIED
            @test rep.unit_group.order == n - 1
            @test verify_unit_group(rep.unit_group).status == :VERIFIED
            @test isempty(rep.left_zero_divisors)
            @test isempty(rep.right_zero_divisors)
            # F8: finite integral domain -> field construction
            f8 = finite_integral_domain_to_field(z.bindings)
            @test f8.status == :VERIFIED
            @test length(f8.inverses) == n - 1
        end

        for n in (4, 6, 8, 12)
            z = _make_zmodn_bindings(n)
            rep = inspect_ring_properties(z.bindings)
            @test rep.ring_axioms.status == :VERIFIED
            @test rep.is_commutative.status == :VERIFIED
            @test rep.is_nontrivial.status == :VERIFIED
            @test rep.is_integral_domain.status == :REFUTED
            @test rep.is_division_ring.status == :REFUTED
            @test rep.is_field.status == :REFUTED
            @test !isempty(rep.left_zero_divisors)
        end

        # Z/12Z unit group: {1, 5, 7, 11}, order 4
        z12 = _make_zmodn_bindings(12)
        ug12 = construct_unit_group(z12.bindings)
        @test ug12.status == :VERIFIED
        @test ug12.order == 4
        @test Set(ug12.elements) == Set([1, 5, 7, 11])
        @test verify_unit_group(ug12).status == :VERIFIED

        # Z/6Z: 2 and 3 are zero divisors
        z6 = _make_zmodn_bindings(6)
        w2 = check_left_zero_divisor(z6.bindings, 2)
        @test w2.status == :ZERO_DIVISOR
        @test w2.witness == 3
        @test w2.direction == :left_factor

        # Z/8Z: 2 is nilpotent with minimal index 3 (2^3 = 8 ≡ 0 mod 8)
        z8 = _make_zmodn_bindings(8)
        nil2 = check_nilpotent(z8.bindings, 2)
        @test nil2.status == :NILPOTENT
        @test nil2.nilpotency_index == 3
        nil3 = check_nilpotent(z8.bindings, 3)
        @test nil3.status == :NOT_NILPOTENT
        @test nil3.cycle_detected
    end

    @testset "3. Noncommutative Matrix Ring M_2(F_2)" begin
        b = _make_m2_f2_bindings()
        rep = inspect_ring_properties(b)
        @test rep.ring_axioms.status == :VERIFIED
        @test rep.is_unital.status == :VERIFIED
        @test rep.is_nontrivial.status == :VERIFIED
        @test rep.is_commutative.status == :REFUTED
        @test rep.is_division_ring.status == :REFUTED
        @test rep.is_field.status == :REFUTED

        # GL_2(F_2) has order 6
        @test rep.unit_group.order == 6
        @test verify_unit_group(rep.unit_group).status == :VERIFIED

        # E_11 = (1,0,0,0), E_22 = (0,0,0,1) satisfy E_11 * E_22 = 0
        e11 = (1, 0, 0, 0); e12 = (0, 1, 0, 0)
        zd_e11 = check_left_zero_divisor(b, e11)
        @test zd_e11.status == :ZERO_DIVISOR
        # E_12 is nilpotent with index 2
        nil_e12 = check_nilpotent(b, e12)
        @test nil_e12.status == :NILPOTENT
        @test nil_e12.nilpotency_index == 2
        # Center Z(M_2(F_2)) = {0, I}
        @test rep.center.status == :VERIFIED
        @test Set(rep.center.elements) == Set([(0, 0, 0, 0), (1, 0, 0, 1)])
        @test rep.center.is_subring_verified
        @test rep.center.is_commutative_verified
    end

    @testset "4. Quotient Rings via Phase 2C: Z/12Z/(4) vs Z/12Z/(3)" begin
        z12 = _make_zmodn_bindings(12)

        # Case A: Z/12Z / (4) ≅ Z/4Z -> NOT a field
        q4 = analyze_quotient_ring(z12.spec, z12.rep, z12.bindings, [4];
            add_op=z12.add_op, mul_op=z12.mul_op, zero_op=z12.zero_op, neg_op=z12.neg_op, one_op=z12.one_op)
        @test length(q4.quotient_bindings.carrier.elements) == 4
        @test q4.report.ring_axioms.status == :VERIFIED
        @test q4.report.is_field.status == :REFUTED
        @test q4.report.is_integral_domain.status == :REFUTED

        # Case B: Z/12Z / (3) ≅ Z/3Z -> IS a field!
        q3 = analyze_quotient_ring(z12.spec, z12.rep, z12.bindings, [3];
            add_op=z12.add_op, mul_op=z12.mul_op, zero_op=z12.zero_op, neg_op=z12.neg_op, one_op=z12.one_op)
        @test length(q3.quotient_bindings.carrier.elements) == 3
        @test q3.report.ring_axioms.status == :VERIFIED
        @test q3.report.is_field.status == :VERIFIED
        @test q3.report.is_integral_domain.status == :VERIFIED
    end

    @testset "5. Field-to-GEN4C Linear Solving Bridge & Non-Field Rejection" begin
        # Positive: Z/5Z verified field -> VerifiedFiniteFieldDomain -> GEN4C solve_exact_linear_system
        z5 = _make_zmodn_bindings(5)
        rep5 = inspect_ring_properties(z5.bindings)
        @test rep5.is_field.status == :VERIFIED
        # System over F_5: 2x + y = 1, x + 2y = 2  (det = 3 ≢ 0 mod 5) => x = 0, y = 1
        sol5 = solve_linear_system_over_ring(rep5, [2 1; 1 2], [1, 2])
        @test sol5.status == :UNIQUE_SOLUTION
        @test sol5.solve_result.solution_space.particular == Any[0, 1]
        @test verify_linear_solution(
            ExactLinearSystem{VerifiedFiniteFieldDomain, Any}(sol5.domain, Any[2 1; 1 2], Any[1, 2],
                sol5.solve_result.solution_space.unknowns, ScalarConstraint[], Dict{Symbol, Any}()),
            sol5.solve_result.solution_space.particular)

        # Negative: Z/4Z is NOT a field -> rejected with :UNSUPPORTED (never runs Gauss-Jordan!)
        z4 = _make_zmodn_bindings(4)
        rep4 = inspect_ring_properties(z4.bindings)
        @test rep4.is_field.status == :REFUTED
        @test_throws ArgumentError effective_coefficient_domain(rep4)
        sol4 = solve_linear_system_over_ring(rep4, reshape([2], 1, 1), [1])
        @test sol4.status == :UNSUPPORTED
    end

    @testset "6. Negative Acceptance Tests (Section 39)" begin
        # 6a. Zero ring Z/1Z must NOT be classified as a field or integral domain
        z1 = _make_zmodn_bindings(1; name="ZeroRing")
        rep1 = inspect_ring_properties(z1.bindings)
        @test rep1.ring_axioms.status == :VERIFIED
        @test rep1.is_nontrivial.status == :REFUTED
        @test rep1.is_integral_domain.status == :REFUTED
        @test rep1.is_division_ring.status == :REFUTED
        @test rep1.is_field.status == :REFUTED

        # 6b. Infinite / incomplete carrier (Z) must return :UNKNOWN for zero divisors & non-nilpotency
        t = TheorySnapshot(SemanticSetCore())
        t, Z_car = algebraic_carrier(t, "negZ.Z", "Z")
        t, ao = binary_operation(t, Z_car, "negZ.add", "+")
        t, mo = binary_operation(t, Z_car, "negZ.mul", "*")
        ec_Z = general_carrier_representation(t, Z_car, BigInt; eq_decider=(x, y) -> x == y ? :EQUAL : :NOT_EQUAL)
        eff_add_Z = callback_operation_realization(t, ao, [ec_Z, ec_Z], ec_Z, (x, y) -> x + y)
        eff_mul_Z = callback_operation_realization(t, mo, [ec_Z, ec_Z], ec_Z, (x, y) -> x * y)
        bZ = ring_role_bindings(ec_Z, eff_add_Z, eff_mul_Z, BigInt(0); one_val=BigInt(1), has_one=true, ring_name="Z")
        @test check_left_zero_divisor(bZ, BigInt(2)).status == :UNKNOWN
        @test check_unit(bZ, BigInt(2)).status == :UNKNOWN
        @test check_nilpotent(bZ, BigInt(2); max_power=10).status == :UNKNOWN
        @test inspect_ring_properties(bZ).ring_axioms.status == :UNKNOWN

        # 6c. Stale evidence binding check: evidence from Z/5Z does NOT match Z/4Z
        z5 = _make_zmodn_bindings(5); z4 = _make_zmodn_bindings(4)
        rep5 = inspect_ring_properties(z5.bindings)
        @test verify_evidence_binding(rep5.is_field, z5.bindings.fingerprint)
        @test !verify_evidence_binding(rep5.is_field, z4.bindings.fingerprint)
    end

    @testset "7. Post-Freeze Generativity Experiment: User-Defined F_2 × F_2" begin
        # User defines F_2 × F_2 purely via carrier + operations; ZERO core code changes!
        t = TheorySnapshot(SemanticSetCore())
        t, S_car = algebraic_carrier(t, "f2xf2.S", "F_2 x F_2")
        t, ao = binary_operation(t, S_car, "f2xf2.add", "+")
        t, mo = binary_operation(t, S_car, "f2xf2.mul", "*")

        elems = [(0, 0), (1, 0), (0, 1), (1, 1)]
        ec = finite_carrier_representation(t, S_car, elems)
        eff_add = freeze_operation_callback(t, ao, [ec, ec], ec, (u, v) -> (xor(u[1], v[1]), xor(u[2], v[2])))
        eff_mul = freeze_operation_callback(t, mo, [ec, ec], ec, (u, v) -> (u[1] * v[1], u[2] * v[2]))
        b = ring_role_bindings(ec, eff_add, eff_mul, (0, 0); one_val=(1, 1), has_one=true, ring_name="F_2 x F_2")

        rep = inspect_ring_properties(b)
        @test rep.ring_axioms.status == :VERIFIED
        @test rep.is_commutative.status == :VERIFIED
        @test rep.is_nontrivial.status == :VERIFIED
        @test rep.unit_group.elements == Any[(1, 1)]
        @test length(rep.idempotents) == 4          # all 4 elements are idempotent!
        @test length(rep.nilpotents) == 1           # only (0,0) is nilpotent
        @test length(rep.left_zero_divisors) == 2   # (1,0) and (0,1)
        @test rep.is_integral_domain.status == :REFUTED
        @test rep.is_field.status == :REFUTED
    end
end
