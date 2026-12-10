using Test
using SetSemantics
using Algebra

@testset "JMC-GEN4B: General Noncommutative Symbolic Computation & Operator Algebra" begin

    @testset "1. Coefficient Domains & Mathematical Generator Identity" begin
        Q = RationalDomain()
        Z = IntegerDomain()
        F2 = FiniteFieldPrimeDomain(2)
        F5 = FiniteFieldPrimeDomain(5)
        SP = ScalarPolyDomain()

        @test coeff_is_field(Q) && !coeff_is_field(Z) && coeff_is_field(F2) && !coeff_is_field(SP)
        @test coeff_characteristic(Q) == 0 && coeff_characteristic(F2) == 2 && coeff_characteristic(F5) == 5

        # Units: Z only has ±1; Q[params] only has nonzero constants
        @test coeff_isunit(Z, BigInt(1)) && coeff_isunit(Z, BigInt(-1))
        @test !coeff_isunit(Z, BigInt(2))
        @test_throws DomainError coeff_inv(Z, BigInt(2))

        @test coeff_isunit(SP, scalar_const(3))
        @test !coeff_isunit(SP, scalar_var("λ"))
        @test_throws DomainError coeff_inv(SP, scalar_var("λ"))

        @test coeff_mul(F5, BigInt(3), coeff_inv(F5, BigInt(3))) == 1
        @test coeff_iszero(F2, coeff_add(F2, BigInt(1), BigInt(1)))

        # Generator identity ignores display_name and respects (id, algebra_id, theory_id, sort_key)
        gA1 = nc_generator("op.A"; display_name="A", algebra_id="alg1", theory_id=UInt64(11))
        gA2 = nc_generator("op.A"; display_name="A", algebra_id="alg2", theory_id=UInt64(22))
        gA1_alias = nc_generator("op.A"; display_name="Alpha", algebra_id="alg1", theory_id=UInt64(11))
        @test gA1 != gA2
        @test gA1 == gA1_alias
        @test_throws ArgumentError (gnc_gen(Q, gA1) + gnc_gen(Q, gA2))
        @test_throws ArgumentError (gnc_gen(Q, gA1) * gnc_gen(Q, gA2))

        # Noncommutative order strictly preserved
        gX = nc_generator("X"; algebra_id="free")
        gY = nc_generator("Y"; algebra_id="free")
        X = gnc_gen(Q, gX); Y = gnc_gen(Q, gY)
        @test X * Y != Y * X
        @test !iszero(nc_commutator(X, Y))
        @test nc_commutator(X, Y) == X * Y - Y * X
        @test nc_anticommutator(X, Y) == X * Y + Y * X
        @test (X + Y)^2 == X*X + X*Y + Y*X + Y*Y
    end

    @testset "2. Presentations, Orientation, Trace Verification & Negative Cases" begin
        Z = IntegerDomain()
        gA = nc_generator("A"; algebra_id="neg")
        gB = nc_generator("B"; algebra_id="neg")
        A = gnc_gen(Z, gA); B = gnc_gen(Z, gB)
        ord = DegLexOrder([gA, gB])

        # Reject :finite_model_only relation in abstract presentation
        r_fm = nc_relation_eq("fm", "finite_only", A^2, gnc_one(Z); source_kind=:finite_model_only)
        @test_throws ArgumentError presented_nc_algebra("p_fm", "FM", Z, [gA, gB], [r_fm])

        # Non-unit leading coefficient in Z: 2*B*A - A*B = 0 cannot be oriented!
        r_nonunit = nc_relation("r2", "two_BA_eq_AB", 2 * B * A - A * B)
        @test orient_relation(r_nonunit, ord) === nothing
        pres_z = presented_nc_algebra("p_z", "ZAlg", Z, [gA, gB], [r_nonunit])
        sys_z = build_rewrite_system(pres_z, ord)
        @test isempty(sys_z.rules)
        @test length(sys_z.unoriented_relations) == 1
        @test !check_confluence(sys_z).is_confluent

        # Cycle detection with manual non-decreasing rules: AB -> BA and BA -> AB
        Q = RationalDomain()
        Aq = gnc_gen(Q, gA); Bq = gnc_gen(Q, gB)
        r_comm = nc_relation_eq("comm", "AB_eq_BA", Aq * Bq, Bq * Aq)
        pres_cyc = presented_nc_algebra("p_cyc", "Cyclic", Q, [gA, gB], [r_comm])
        rule_ab = make_manual_rule(r_comm, (gA, gB), Bq * Aq, ord; presentation_hash=pres_cyc.presentation_hash)
        rule_ba = make_manual_rule(r_comm, (gB, gA), Aq * Bq, ord; presentation_hash=pres_cyc.presentation_hash)
        @test !rule_ab.is_order_decreasing
        @test rule_ba.is_order_decreasing
        sys_cyc = build_rewrite_system(pres_cyc, ord; custom_rules=[rule_ab, rule_ba])
        @test !sys_cyc.is_terminating
        res_cyc = reduce_nc_poly(sys_cyc, Aq * Bq)
        @test res_cyc.status == :INCONCLUSIVE
        @test res_cyc.form_status == :reduced_expression

        # Stale trace & stale certificate rejection
        pres_ok = presented_nc_algebra("p_ok", "OK", Q, [gA, gB], [r_comm])
        sys_ok = build_rewrite_system(pres_ok, ord)
        cert_ok = check_confluence(sys_ok)
        @test cert_ok.is_confluent
        nf_ok = normal_form(sys_ok, Bq * Aq; cert=cert_ok)
        @test nf_ok.form_status == :certified_normal_form
        @test verify_rewrite_trace(sys_ok, nf_ok.trace).valid

        # Modify presentation (add A^2 = I) -> old cert & trace MUST be rejected!
        r_a2 = nc_relation_eq("a2", "A2_eq_I", Aq^2, gnc_one(Q))
        pres_mod = presented_nc_algebra("p_ok", "OK", Q, [gA, gB], [r_comm, r_a2])
        sys_mod = build_rewrite_system(pres_mod, ord)
        @test !verify_rewrite_trace(sys_mod, nf_ok.trace).valid
        nf_stale = normal_form(sys_mod, Bq * Aq; cert=cert_ok)
        @test nf_stale.form_status == :irreducible_expression
        @test !nf_stale.certificate_used
    end

    @testset "3. Critical Pairs & Bounded Completion (xy -> z, yz -> w)" begin
        Q = RationalDomain()
        gx = nc_generator("x"; algebra_id="comp")
        gy = nc_generator("y"; algebra_id="comp")
        gz = nc_generator("z"; algebra_id="comp")
        gw = nc_generator("w"; algebra_id="comp")
        x = gnc_gen(Q, gx); y = gnc_gen(Q, gy); z = gnc_gen(Q, gz); w = gnc_gen(Q, gw)

        # DegLexOrder: w ≺ z ≺ y ≺ x so xy > z, yz > w, and xw > zz (length 2, x > z)
        ord = DegLexOrder([gw, gz, gy, gx])
        r1 = nc_relation_eq("r1", "xy_eq_z", x * y, z)
        r2 = nc_relation_eq("r2", "yz_eq_w", y * z, w)
        pres = presented_nc_algebra("comp", "CompletionDemo", Q, [gw, gz, gy, gx], [r1, r2])
        sys = build_rewrite_system(pres, ord)

        # Before completion: overlap xyz -> zz vs xw is unresolved!
        cert0 = check_confluence(sys)
        @test !cert0.is_confluent
        @test cert0.total_critical_pairs >= 1
        @test length(cert0.unresolved_pairs) == 1
        # Without confluence, equality of zz and xw is :UNKNOWN (never :NOT_EQUAL!)
        @test decide_nc_equality(sys, z * z, x * w).decision == :UNKNOWN

        # Run bounded completion -> discovers xw -> zz and certifies confluence!
        comp = complete_rewrite_system(sys; max_new_rules=10)
        @test comp.status == :COMPLETE
        @test comp.certificate !== nothing && comp.certificate.is_confluent
        @test length(comp.derived_relations) == 1
        @test comp.derived_relations[1].source_kind == :derived_critical_pair
        @test decide_nc_equality(comp.system, z * z, x * w; cert=comp.certificate).decision == :EQUAL
        @test decide_nc_equality(comp.system, x, y; cert=comp.certificate).decision == :NOT_EQUAL
    end

    @testset "4. Clifford-Type Algebras (2-gen & 3-gen) via Generic Engine" begin
        SP = ScalarPolyDomain()
        gA = nc_generator("A"; algebra_id="cl3")
        gB = nc_generator("B"; algebra_id="cl3")
        gC = nc_generator("C"; algebra_id="cl3")
        A = gnc_gen(SP, gA); B = gnc_gen(SP, gB); C = gnc_gen(SP, gC); I = gnc_one(SP)
        ord = DegLexOrder([gA, gB, gC])

        rels = [
            nc_relation_eq("A2", "A2_eq_I", A^2, I),
            nc_relation_eq("B2", "B2_eq_I", B^2, I),
            nc_relation_eq("C2", "C2_eq_I", C^2, I),
            nc_relation_eq("AB", "AB_anticomm", B * A, -A * B),
            nc_relation_eq("AC", "AC_anticomm", C * A, -A * C),
            nc_relation_eq("BC", "BC_anticomm", C * B, -B * C),
        ]
        pres = presented_nc_algebra("cl3", "Clifford3", SP, [gA, gB, gC], rels)
        sys = build_rewrite_system(pres, ord)
        cert = check_confluence(sys)
        @test cert.is_confluent

        # 8 irreducible basis words: I, A, B, C, AB, AC, BC, ABC
        basis = enumerate_irreducible_words(sys, 5)
        @test length(basis) == 8

        # (αA + βB + γC)^2 = (α^2 + β^2 + γ^2) I
        α = scalar_var("α"); β = scalar_var("β"); γ = scalar_var("γ")
        H = α * A + β * B + γ * C
        nf = normal_form(sys, H^2; cert=cert)
        @test nf.form_status == :certified_normal_form
        @test nf.polynomial == (α * α + β * β + γ * γ) * I
        @test verify_rewrite_trace(sys, nf.trace).valid

        # ABCABC = -I
        nf_abc2 = normal_form(sys, (A * B * C)^2; cert=cert)
        @test nf_abc2.polynomial == -I
    end

    @testset "5. Weyl-Type Algebra (ab - ba = I) via Generic Engine" begin
        Q = RationalDomain()
        ga = nc_generator("a"; algebra_id="weyl")
        gb = nc_generator("b"; algebra_id="weyl")
        a = gnc_gen(Q, ga); b = gnc_gen(Q, gb); I = gnc_one(Q)
        # Order b ≺ a so ab > ba and ab -> ba + I
        ord = DegLexOrder([gb, ga])
        r_ccr = nc_relation_eq("ccr", "ab_minus_ba_eq_I", a * b - b * a, I)
        pres = presented_nc_algebra("weyl", "WeylAlgebra", Q, [gb, ga], [r_ccr])
        sys = build_rewrite_system(pres, ord)
        cert = check_confluence(sys)
        @test cert.is_confluent

        @test normal_form(sys, a^2 * b; cert=cert).polynomial == b * a^2 + 2 * a
        @test normal_form(sys, a * b^2; cert=cert).polynomial == b^2 * a + 2 * b
        nf_a2b2 = normal_form(sys, a^2 * b^2; cert=cert)
        @test nf_a2b2.polynomial == b^2 * a^2 + 4 * b * a + 2 * I
        @test verify_rewrite_trace(sys, nf_a2b2.trace).valid

        # Number operator n = ba: [n, a] = -a, [n, b] = b, n^2 = b^2 a^2 + n
        n = b * a
        @test normal_form(sys, nc_commutator(n, a); cert=cert).polynomial == -a
        @test normal_form(sys, nc_commutator(n, b); cert=cert).polynomial == b
        @test normal_form(sys, n^2; cert=cert).polynomial == b^2 * a^2 + n
    end

    @testset "6. Quantum-Plane (yx = λxy) via Generic Engine" begin
        SP = ScalarPolyDomain()
        gx = nc_generator("x"; algebra_id="qplane")
        gy = nc_generator("y"; algebra_id="qplane")
        x = gnc_gen(SP, gx); y = gnc_gen(SP, gy)
        λ = scalar_var("λ")

        # Forward order x ≺ y: yx - λxy = 0 has leading coeff 1 (unit!) -> yx -> λxy
        ord_fwd = DegLexOrder([gx, gy])
        r_qp = nc_relation_eq("qp", "yx_eq_lambda_xy", y * x, λ * x * y)
        pres_fwd = presented_nc_algebra("qplane", "QuantumPlane", SP, [gx, gy], [r_qp])
        sys_fwd = build_rewrite_system(pres_fwd, ord_fwd)
        cert_fwd = check_confluence(sys_fwd)
        @test cert_fwd.is_confluent
        @test normal_form(sys_fwd, y * x^2; cert=cert_fwd).polynomial == (λ * λ) * x^2 * y
        @test normal_form(sys_fwd, y^2 * x; cert=cert_fwd).polynomial == (λ * λ) * x * y^2
        @test normal_form(sys_fwd, y^2 * x^3; cert=cert_fwd).polynomial == (λ * λ * λ * λ * λ * λ) * x^3 * y^2

        # Reverse order y ≺ x: leading word is xy with coeff -λ (NOT a unit in Q[λ]!) -> MUST refuse!
        ord_rev = DegLexOrder([gy, gx])
        @test orient_relation(r_qp, ord_rev) === nothing
    end

    @testset "7. Two-Mode Fermion CAR, Number Operators, Bilinears, Hamiltonian & Jordan-Wigner" begin
        SP = ScalarPolyDomain()
        gd1 = nc_generator("d1"; display_name="d₁", algebra_id="car2")
        gd2 = nc_generator("d2"; display_name="d₂", algebra_id="car2")
        gc1 = nc_generator("c1"; display_name="c₁", algebra_id="car2")
        gc2 = nc_generator("c2"; display_name="c₂", algebra_id="car2")
        d = [gnc_gen(SP, gd1), gnc_gen(SP, gd2)]
        c = [gnc_gen(SP, gc1), gnc_gen(SP, gc2)]
        I = gnc_one(SP); Z = gnc_zero(SP)

        # Normal ordering: d1 ≺ d2 ≺ c1 ≺ c2
        ord = DegLexOrder([gd1, gd2, gc1, gc2])
        rels = NCRelation{ScalarPolyDomain, ScalarPoly}[]
        # CAR relations
        for i in 1:2, j in 1:2
            if i == j
                # Derived from c_i c_i + c_i c_i = 0 in char 0 (2 is invertible in Q[params])
                push!(rels, nc_relation_eq("c$(i)_nil", "c$(i)^2=0", c[i] * c[i], Z;
                    source_kind=:derived_characteristic_zero, dependencies=["CAR_cc"]))
                push!(rels, nc_relation_eq("d$(i)_nil", "d$(i)^2=0", d[i] * d[i], Z;
                    source_kind=:derived_characteristic_zero, dependencies=["CAR_dd"]))
            elseif i > j
                push!(rels, nc_relation_eq("cc_$(i)$(j)", "c$(i)c$(j)+c$(j)c$(i)=0", nc_anticommutator(c[i], c[j]), Z))
                push!(rels, nc_relation_eq("dd_$(i)$(j)", "d$(i)d$(j)+d$(j)d$(i)=0", nc_anticommutator(d[i], d[j]), Z))
            end
            δ = (i == j) ? I : Z
            push!(rels, nc_relation_eq("cd_$(i)$(j)", "c$(i)d$(j)+d$(j)c$(i)=δ_$(i)$(j)I", nc_anticommutator(c[i], d[j]), δ))
        end

        pres = presented_nc_algebra("car2", "FermionCAR_2Mode", SP, [gd1, gd2, gc1, gc2], rels)
        sys = build_rewrite_system(pres, ord)
        cert = check_confluence(sys)
        @test cert.is_confluent

        # 2^(2*2) = 16 irreducible normal-ordered basis words!
        basis = enumerate_irreducible_words(sys, 6)
        @test length(basis) == 16

        # Number operators n_i = d_i c_i
        n = [d[1] * c[1], d[2] * c[2]]
        for i in 1:2
            @test normal_form(sys, n[i]^2; cert=cert).polynomial == n[i]
        end
        @test iszero(normal_form(sys, nc_commutator(n[1], n[2]); cert=cert).polynomial)
        for i in 1:2, j in 1:2
            exp_c = (i == j) ? -c[j] : Z
            exp_d = (i == j) ? d[j] : Z
            @test normal_form(sys, nc_commutator(n[i], c[j]); cert=cert).polynomial == exp_c
            @test normal_form(sys, nc_commutator(n[i], d[j]); cert=cert).polynomial == exp_d
        end

        # Total number operator N = n1 + n2
        N = n[1] + n[2]
        for i in 1:2
            @test normal_form(sys, nc_commutator(N, c[i]); cert=cert).polynomial == -c[i]
            @test normal_form(sys, nc_commutator(N, d[i]); cert=cert).polynomial == d[i]
        end
        for i in 1:2, j in 1:2
            @test iszero(normal_form(sys, nc_commutator(N, d[i] * c[j]); cert=cert).polynomial)
        end
        @test normal_form(sys, nc_commutator(N, d[1] * d[2]); cert=cert).polynomial == 2 * d[1] * d[2]
        @test normal_form(sys, nc_commutator(N, c[1] * c[2]); cert=cert).polynomial == -2 * c[1] * c[2]

        # Quadratic fermion bilinears E_ij = d_i c_j: [E_ij, E_kl] = δ_jk E_il - δ_il E_kj
        E = [d[i] * c[j] for i in 1:2, j in 1:2]
        for i in 1:2, j in 1:2, k in 1:2, l in 1:2
            lhs = normal_form(sys, nc_commutator(E[i, j], E[k, l]); cert=cert).polynomial
            rhs = ((j == k) ? E[i, l] : Z) - ((i == l) ? E[k, j] : Z)
            @test lhs == rhs
        end

        # Condensed-matter Hamiltonian H = ε1 n1 + ε2 n2 + t d1 c2 + s d2 c1
        ε1 = scalar_var("ε1"); ε2 = scalar_var("ε2"); t_hop = scalar_var("t"); s_hop = scalar_var("s")
        H = ε1 * n[1] + ε2 * n[2] + t_hop * d[1] * c[2] + s_hop * d[2] * c[1]
        eq_NH = decide_nc_equality(sys, nc_commutator(N, H), Z; cert=cert)
        @test eq_NH.decision == :EQUAL && eq_NH.trace_verified

        # Pairing Hamiltonian H_pair = Δ d1 d2 + Γ c2 c1
        Δ = scalar_var("Δ"); Γ = scalar_var("Γ")
        H_pair = Δ * d[1] * d[2] + Γ * c[2] * c[1]
        nf_NHp = normal_form(sys, nc_commutator(N, H_pair); cert=cert)
        # In normal order (c2 c1 -> -c1 c2), 2Δ d1 d2 - 2Γ c2 c1 == 2Δ d1 d2 + 2Γ c1 c2
        @test nf_NHp.polynomial == (2 * Δ) * d[1] * d[2] + (2 * Γ) * c[1] * c[2]
        @test decide_nc_equality(sys, nc_commutator(N, H_pair), (2 * Δ) * d[1] * d[2] + (-2 * Γ) * c[2] * c[1]; cert=cert).decision == :EQUAL
        @test decide_nc_equality(sys, nc_commutator(N, H_pair), Z; cert=cert).decision == :NOT_EQUAL

        # Equation of motion: [c1, H] = ε1 c1 + t c2, [c2, H] = s c1 + ε2 c2
        @test normal_form(sys, nc_commutator(c[1], H); cert=cert).polynomial == ε1 * c[1] + t_hop * c[2]
        @test normal_form(sys, nc_commutator(c[2], H); cert=cert).polynomial == s_hop * c[1] + ε2 * c[2]

        # Independent exact 4x4 Jordan-Wigner Fock space matrix verification (Rational{BigInt})
        I2 = Rational{BigInt}[1 0; 0 1]
        Z2 = Rational{BigInt}[1 0; 0 -1]
        a_m = Rational{BigInt}[0 1; 0 0]
        ad_m = Rational{BigInt}[0 0; 1 0]
        c1_m = kron(a_m, I2); c2_m = kron(Z2, a_m)
        d1_m = kron(ad_m, I2); d2_m = kron(Z2, ad_m)
        I4 = kron(I2, I2); Z4 = zeros(Rational{BigInt}, 4, 4)

        @test c1_m * d1_m + d1_m * c1_m == I4
        @test c2_m * d2_m + d2_m * c2_m == I4
        @test c1_m * d2_m + d2_m * c1_m == Z4
        @test c1_m * c2_m + c2_m * c1_m == Z4
        n1_m = d1_m * c1_m; n2_m = d2_m * c2_m; N_m = n1_m + n2_m
        @test n1_m^2 == n1_m && n2_m^2 == n2_m
        H_m = 2 * n1_m + 3 * n2_m + 5 * d1_m * c2_m + 7 * d2_m * c1_m
        @test N_m * H_m - H_m * N_m == Z4
        @test c1_m * H_m - H_m * c1_m == 2 * c1_m + 5 * c2_m
    end

    @testset "8. Post-Freeze User Unknown Algebra (Zero Production Code Changes)" begin
        # User defines x^2 = x, y^2 = 0, yx = xy + y
        Q = RationalDomain()
        gx = nc_generator("x"; algebra_id="user_unknown")
        gy = nc_generator("y"; algebra_id="user_unknown")
        x = gnc_gen(Q, gx); y = gnc_gen(Q, gy); Z = gnc_zero(Q)
        ord = DegLexOrder([gx, gy])
        rels = [
            nc_relation_eq("r_x2", "x2_eq_x", x^2, x),
            nc_relation_eq("r_y2", "y2_eq_0", y^2, Z),
            nc_relation_eq("r_yx", "yx_eq_xy_plus_y", y * x, x * y + y),
        ]
        pres = presented_nc_algebra("user_unknown", "UserUnknownAlg", Q, [gx, gy], rels)
        sys = build_rewrite_system(pres, ord)
        # Overlap (yx)x = y(x^2) = yx = xy + y vs (xy + y)x = x(yx) + yx = x(xy+y) + xy+y = x^2 y + 2xy + y = 3xy + y!
        # So completion discovers 2xy = 0 -> xy = 0 in Q!
        comp = complete_rewrite_system(sys; max_new_rules=10)
        @test comp.status == :COMPLETE
        @test comp.certificate.is_confluent
        @test decide_nc_equality(comp.system, x * y, Z; cert=comp.certificate).decision == :EQUAL
        @test decide_nc_equality(comp.system, y * x, y; cert=comp.certificate).decision == :EQUAL
        # Irreducible basis: I, x, y (3-dimensional!)
        @test length(enumerate_irreducible_words(comp.system, 5)) == 3
    end

    @testset "9. Formal Theory Bridge & KernelChecked Proof Connection" begin
        t = TheorySnapshot(SemanticSetCore())
        t, Alg = algebraic_carrier(t, "br.Alg", "Alg")
        t, add_op = binary_operation(t, Alg, "br.add", "+")
        t, mul_op = binary_operation(t, Alg, "br.mul", "*")
        t, T_sing = declare_singleton_carrier(t, "br.T", "Unit")
        t, one_op = declare_nullary_operation(t, T_sing, Alg, "br.I", "I")
        t, A_op = declare_nullary_operation(t, T_sing, Alg, "br.A", "A")
        t, B_op = declare_nullary_operation(t, T_sing, Alg, "br.B", "B")

        x = alg_var("x", Alg)
        A_t = alg_app(A_op); B_t = alg_app(B_op); I_t = alg_app(one_op)
        t, l_id_l = declare_equational_law(t, "br.id_l", "left_id", alg_app(mul_op, I_t, x), x)
        t, l_A2 = declare_equational_law(t, "br.A2", "A2_eq_I", alg_app(mul_op, A_t, A_t), I_t)

        spec = generative_theory_spec(t, [Alg], [add_op, mul_op, one_op, A_op, B_op], [l_id_l, l_A2])
        roles = AlgebraicRoleBindings(add_op, mul_op, nothing, nothing, one_op, nothing, nothing, nothing)

        br = presentation_from_theory_spec(spec, roles, [A_op, B_op]; id="br", name="BridgeAlg")
        sys = build_rewrite_system(br.presentation, DegLexOrder(br.generators))
        cert = check_confluence(sys)
        @test cert.is_confluent

        gA = br.gen_by_opkey[operation_key(A_op)]
        gB = br.gen_by_opkey[operation_key(B_op)]
        dom = br.presentation.domain
        nf = normal_form(sys, gnc_gen(dom, gA)^2 * gnc_gen(dom, gB); cert=cert)
        @test nf.polynomial == gnc_gen(dom, gB)

        # Reconstruct formal AlgTerm from GeneralNCPoly and compile KernelChecked theorem!
        rhs_term = nc_poly_to_alg_term(nf.polynomial, roles)
        @test rhs_term !== nothing && alg_term_equal(rhs_term, B_t)
        lhs_term = alg_app(mul_op, alg_app(mul_op, A_t, A_t), B_t)
        trace = guided_equational_proof(spec, lhs_term, [
            ("A2_eq_I", :ltr, [1]),
            ("left_id", :ltr, Int[]),
        ])
        @test trace !== nothing && alg_term_equal(trace.rhs, rhs_term)
        t_out, thm = compile_equational_proof(spec, trace)
        @test thm isa Theorem
        @test t_out isa TheorySnapshot
    end

end
