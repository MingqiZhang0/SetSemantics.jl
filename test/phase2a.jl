@testset "Algebra.jl Phase 2A — Qualification, Group Equations, Semiring, Ring, Field & Module" begin

    @testset "P2A-C01..C03 — Sibling TheorySnapshot Counterexample, Identity Correspondence & Structure Identity" begin
        # Sibling TheorySnapshot counterexample:
        # T0: carrier + op + product presentation
        # T1: T0 + full Group
        # T2: T0 + commutativity only (NO group axioms!)
        t0 = TheorySnapshot()
        t0, S = algebraic_carrier(t0, "Sib.S", "Sibling carrier S")
        t0, op = binary_operation(t0, S, "Sib.op", "Sibling op")
        m0 = magma(t0, S, op)

        t1, sg1 = declare_semigroup(t0, m0, "Sib.sg", "SG")
        t1, mon1 = declare_monoid(t1, sg1, "Sib.mon", "Mon")
        t1, G1 = declare_group(t1, mon1, "Sib.G", "G")

        t2, comm2 = declare_axiom(t0, "Sib.comm2", "Commutativity in T2", commutativity_formula(op))

        # MUST reject qualifying G1 (from T1) as AbelianGroup in T2!
        @test_throws Exception abelian_group(t2, G1, comm2)

        # P2A-C02: Nullary <-> Monoid identity correspondence + UnaryOperation adapters
        t1, sing = declare_singleton_carrier(t1, "Sib.One", "Singleton 1")
        t1, c_null = declare_nullary_operation(t1, sing, S, "Sib.c", "Constant e")
        corr_f = nullary_constant_correspondence_formula(sing.carrier.symbol, S.symbol, c_null.op_sym, mon1.identity_sym)
        t1, corr_ax = declare_axiom(t1, "Sib.corr", "c(t) = e(x)", corr_f)
        ic = qualify_identity_correspondence(t1, c_null, mon1, corr_ax)
        @test ic isa IdentityCorrespondence

        inv_u = qualify_inverse_unary_operation(t1, G1)
        id_u  = qualify_identity_unary_operation(t1, mon1)
        @test inv_u isa UnaryOperation && id_u isa UnaryOperation
        @test arity(inv_u) == 1 && arity(id_u) == 1

        # P2A-C03: structure_identity includes product presentation & evidence refs
        sid = structure_identity(G1)
        @test sid.kind === :Group
        @test haskey(sid.monoid.semigroup.magma, :pair_exists)
        @test haskey(sid.monoid, :identity_constant)
    end

    @testset "P2A-G — Group Linear Equations & Full One-Step Subgroup Criterion" begin
        t = TheorySnapshot()
        t, S = algebraic_carrier(t, "GE.S", "Group S")
        t, op = binary_operation(t, S, "GE.op", "Group op")
        t, sg = declare_semigroup(t, magma(t, S, op), "GE.sg", "SG")
        t, mon = declare_monoid(t, sg, "GE.mon", "Mon")
        t, G = declare_group(t, mon, "GE.G", "G")

        t, lcancel = prove_left_cancellation(t, G)
        t, rcancel = prove_right_cancellation(t, G)
        t, inv_uniq = prove_inverse_uniqueness(t, mon)
        t, dinv = prove_double_inverse(t, G, inv_uniq)

        t, leq_ex = prove_left_equation_existence(t, G)
        t, leq_un = prove_left_equation_uniqueness(t, G, lcancel)
        t, req_ex = prove_right_equation_existence(t, G)
        t, req_un = prove_right_equation_uniqueness(t, G, rcancel)

        @test verification_class(leq_ex) == KernelChecked
        @test verification_class(leq_un) == KernelChecked
        @test verification_class(req_ex) == KernelChecked
        @test verification_class(req_un) == KernelChecked

        # Full One-Step Subgroup Criterion (identity + inverse + multiplication closure + functionality)
        t, H = algebraic_carrier(t, "GE.H", "Subgroup carrier H")
        cand = map_candidate(t, "GE.incl", "Inclusion ι : H → G", H.decl, H.decl, S.decl)
        obs = Tuple(assume_obligation(t, cand, first(o)) for o in required_obligations(t, cand))
        t, incl_decl = admit_mathematical(t, cand, obs)
        incl_resp = only(filter(r -> r.label == "map.respectfulness", admission_assumption_refs(t, incl_decl)))
        incl_sym = formal_symbol(incl_decl)

        t, inj_ax = declare_axiom(t, "GE.H.inj", "ι injective", injective_map_formula(H.symbol, S.symbol, incl_sym))
        t, ne_H = declare_axiom(t, "GE.H.ne", "H nonempty", carrier_nonempty_formula(H.symbol))
        t, onestep = declare_axiom(t, "GE.H.onestep", "One-step criterion", one_step_subgroup_criterion_formula(G, H, incl_sym))

        t, id_thm = prove_subgroup_contains_identity(t, G, H, incl_sym, ne_H, onestep)
        t, inv_thm = prove_subgroup_closed_inv(t, G, H, incl_sym, id_thm, onestep)
        t, mul_thm = prove_subgroup_closed_mul(t, G, H, incl_sym, inv_thm, onestep, dinv)

        @test verification_class(id_thm) == KernelChecked
        @test verification_class(inv_thm) == KernelChecked
        @test verification_class(mul_thm) == KernelChecked

        sg_struct = subgroup_structure(t, G, H, incl_decl, incl_resp, inj_ax, ne_H, id_thm, mul_thm, inv_thm)
        t, fn_thm = prove_subgroup_induced_mul_functional(t, sg_struct)
        @test verification_class(fn_thm) == KernelChecked
    end

    @testset "P2A-SR, R, RT, RM — Semiring, Ring, UnitalRing, CommutativeRing, Ring Theorems & Homomorphism" begin
        t = TheorySnapshot()
        t, R_car = algebraic_carrier(t, "Rng.R", "Ring carrier R")
        t, add_op = binary_operation(t, R_car, "Rng.add", "Addition +")
        t, mul_op = binary_operation(t, R_car, "Rng.mul", "Multiplication ·")

        # Build additive AbelianGroup
        t, add_sg = declare_semigroup(t, magma(t, R_car, add_op), "Rng.add_sg", "Add SG")
        t, add_mon = declare_monoid(t, add_sg, "Rng.add_mon", "Add Mon")
        t, add_G = declare_group(t, add_mon, "Rng.add_G", "Add G")
        t, add_AG = declare_abelian_group(t, add_G, "Rng.add_AG", "Add AG")

        # Build multiplicative Semigroup
        t, mul_sg = declare_semigroup(t, magma(t, R_car, mul_op), "Rng.mul_sg", "Mul SG")

        # Ring (no zero absorption axiom!)
        t, R = declare_ring(t, add_AG, mul_sg, "Rng.R", "Ring R")
        @test R isa Ring
        @test algebra_carrier(R).decl == R_car.decl

        # Prove additive cancellation & double inverse
        t, add_lc = prove_left_cancellation(t, add_G)
        t, add_rc = prove_right_cancellation(t, add_G)
        t, add_iu = prove_inverse_uniqueness(t, add_mon)
        t, add_di = prove_double_inverse(t, add_G, add_iu)

        # RT1–RT5: KernelChecked Ring Theorems!
        t, rt1 = prove_ring_right_zero_absorption(t, R, add_lc)
        t, rt2 = prove_ring_left_zero_absorption(t, R, add_lc)
        t, rt3 = prove_ring_left_negation(t, R, rt2, add_rc)
        t, rt4 = prove_ring_right_negation(t, R, rt1, add_rc)
        t, rt5 = prove_ring_neg_times_neg(t, R, rt3, rt4, add_di)

        @test verification_class(rt1) == KernelChecked
        @test verification_class(rt2) == KernelChecked
        @test verification_class(rt3) == KernelChecked
        @test verification_class(rt4) == KernelChecked
        @test verification_class(rt5) == KernelChecked

        # UnitalRing, RT7 (zero ring collapse), CommutativeRing, and forget_to_semiring (using PROVED rt1, rt2!)
        t, UR = declare_unital_ring(t, R, "Rng.UR", "UnitalRing R")
        t, rt7 = prove_zero_ring_collapse(t, UR, rt1)
        @test verification_class(rt7) == KernelChecked

        sr_from_ur = forget_to_semiring(t, UR, rt2, rt1)
        @test sr_from_ur isa Semiring

        t, CR = declare_commutative_ring(t, UR, "Rng.CR", "CommutativeRing R")
        @test CR isa CommutativeRing

        # RingHomomorphism f : R → R (inherits f(0)=0 and f(-a)=-f(a) from GroupHomomorphism!)
        t, rh = declare_ring_homomorphism(t, R, R, "Rng.f", "Ring endomorphism f")
        t, f0_thm = prove_homomorphism_preserves_identity(t, rh.additive_hom, add_lc)
        t, fneg_thm = prove_homomorphism_preserves_inverse(t, rh.additive_hom, f0_thm, add_iu)
        @test verification_class(f0_thm) == KernelChecked
        @test verification_class(fneg_thm) == KernelChecked

        # Standalone Semiring
        t, S_car = algebraic_carrier(t, "SR.S", "Semiring carrier S")
        t, s_add = binary_operation(t, S_car, "SR.add", "SR +")
        t, s_mul = binary_operation(t, S_car, "SR.mul", "SR ·")
        t, s_asg = declare_semigroup(t, magma(t, S_car, s_add), "SR.asg", "SR add sg")
        t, s_amon = declare_monoid(t, s_asg, "SR.amon", "SR add mon")
        t, s_acmon = declare_commutative_monoid(t, s_amon, "SR.acmon", "SR add cmon")
        t, s_msg = declare_semigroup(t, magma(t, S_car, s_mul), "SR.msg", "SR mul sg")
        t, s_mmon = declare_monoid(t, s_msg, "SR.mmon", "SR mul mon"; nonempty=s_amon.nonempty)
        t, SR = declare_semiring(t, s_acmon, s_mmon, "SR.SR", "Semiring S")
        t, CSR = declare_commutative_semiring(t, SR, "SR.CSR", "CommutativeSemiring S")
        @test SR isa Semiring && CSR isa CommutativeSemiring
    end

    @testset "P2A-F, M, MT, L — IntegralDomain, DivisionRing, Field, LeftModule, RightModule, VectorSpace & Heterogeneous Proofs" begin
        t = TheorySnapshot()
        # Scalar Field F
        t, F_car = algebraic_carrier(t, "Mod.F", "Field carrier F")
        t, f_add = binary_operation(t, F_car, "Mod.f_add", "F +")
        t, f_mul = binary_operation(t, F_car, "Mod.f_mul", "F ·")
        t, f_asg = declare_semigroup(t, magma(t, F_car, f_add), "Mod.f_asg", "F add sg")
        t, f_amon = declare_monoid(t, f_asg, "Mod.f_amon", "F add mon")
        t, f_aG = declare_group(t, f_amon, "Mod.f_aG", "F add G")
        t, f_aAG = declare_abelian_group(t, f_aG, "Mod.f_aAG", "F add AG")
        t, f_msg = declare_semigroup(t, magma(t, F_car, f_mul), "Mod.f_msg", "F mul sg")
        t, f_R = declare_ring(t, f_aAG, f_msg, "Mod.f_R", "F ring")
        t, f_UR = declare_unital_ring(t, f_R, "Mod.f_UR", "F unital ring")
        t, f_CR = declare_commutative_ring(t, f_UR, "Mod.f_CR", "F comm ring")
        t, f_ID = declare_integral_domain(t, f_CR, "Mod.f_ID", "F integral domain")
        t, f_DR = declare_division_ring(t, f_UR, "Mod.f_DR", "F division ring")
        t, F = declare_field(t, f_DR, "Mod.F_field", "Field F")

        @test f_ID isa IntegralDomain && f_DR isa DivisionRing && F isa Field

        # KernelChecked DivisionRing/Field theorem: nonzero left cancellation!
        t, dr_lc = prove_division_ring_nonzero_left_cancellation(t, f_DR)
        @test verification_class(dr_lc) == KernelChecked

        # Distinct vector carrier M (AbelianGroup)
        t, M_car = algebraic_carrier(t, "Mod.M", "Module carrier M")
        t, m_add = binary_operation(t, M_car, "Mod.m_add", "M +")
        t, m_asg = declare_semigroup(t, magma(t, M_car, m_add), "Mod.m_asg", "M add sg")
        t, m_amon = declare_monoid(t, m_asg, "Mod.m_amon", "M add mon")
        t, m_aG = declare_group(t, m_amon, "Mod.m_aG", "M add G")
        t, m_aAG = declare_abelian_group(t, m_aG, "Mod.m_aAG", "M add AG")

        # Heterogeneous left scalar action F × M → M
        t, lact = heterogeneous_binary_operation(t, F_car, M_car, M_car, "Mod.lact", "Left scalar action")
        t, LM = declare_left_module(t, f_UR, m_aAG, lact, "Mod.LM", "Left F-module M")
        @test LM isa LeftModule

        # MT1 & MT2: KernelChecked Heterogeneous Module Theorems!
        t, m_lc = prove_left_cancellation(t, m_aG)
        t, mt1 = prove_module_zero_scalar(t, LM, m_lc)
        t, mt2 = prove_module_zero_vector(t, LM, m_lc)
        @test verification_class(mt1) == KernelChecked
        @test verification_class(mt2) == KernelChecked

        # RightModule (distinct M × F → M action) & Bimodule
        t, ract = heterogeneous_binary_operation(t, M_car, F_car, M_car, "Mod.ract", "Right scalar action")
        t, RM = declare_right_module(t, f_UR, m_aAG, ract, "Mod.RM", "Right F-module M")
        @test RM isa RightModule
        t, compat_ax = declare_axiom(t, "Mod.bimod_compat", "Bimodule compatibility", bimodule_compatibility_formula(lact, ract))
        BM = bimodule(t, LM, RM, compat_ax)
        @test BM isa Bimodule

        # VectorSpace over Field F
        VS = vector_space(t, F, LM)
        @test VS isa VectorSpace

        # ModuleHomomorphism & LinearMap
        t, m_hom = declare_group_homomorphism(t, m_aG, m_aG, "Mod.T", "Linear endomorphism T")
        t, sp_ax = declare_axiom(t, "Mod.T.sp", "T scalar preservation", scalar_preservation_formula(lact, lact, m_hom.map_sym))
        MH = module_homomorphism(t, LM, LM, m_hom, sp_ax)
        LMAP = linear_map(t, VS, VS, MH)
        @test MH isa ModuleHomomorphism && LMAP isa LinearMap
    end
end
