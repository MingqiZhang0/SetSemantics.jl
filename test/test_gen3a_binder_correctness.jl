using Test
using SetSemantics
using Algebra

const _bind_fa = Algebra._bind_forall_in
const _bind_ex = Algebra._bind_exists_in

@testset "GEN3A Binder Correctness (Stage B & Stage C)" begin
    # Set up a minimal formal theory with two sorts S, T, a map f: S -> T,
    # a relation R on S x T, and a product carrier S x T.
    th = TheorySnapshot(SemanticSetCore())
    th, S_car = algebraic_carrier(th, "binder.S", "S")
    th, T_car = algebraic_carrier(th, "binder.T", "T")
    S = S_car.symbol
    T = T_car.symbol
    th, f_op = unary_operation(th, S_car, T_car, "binder.f", "f")
    f_sym = f_op.op_sym
    R_sym = formal_relation("binder.R", S, T)
    ST = product_set(S, T)

    @testset "A. Single ForAllIn" begin
        x = ParameterTerm("x", ObjectKind)
        ctx = FormationContext(membership_formula(x, S))
        body = element_equality_formula(S, x, x; formation_context=ctx)
        got = _bind_fa(S, x, body)
        ref = forall_in(S) do xv, c
            element_equality_formula(S, xv, xv; formation_context=c)
        end
        @test got == ref
        @test is_closed(got)
        @test isempty(free_variables(got))
    end

    @testset "B. Single ExistsIn" begin
        x = ParameterTerm("x", ObjectKind)
        ctx = FormationContext(membership_formula(x, S))
        body = element_equality_formula(S, x, x; formation_context=ctx)
        got = _bind_ex(S, x, body)
        ref = exists_in(S) do xv, c
            element_equality_formula(S, xv, xv; formation_context=c)
        end
        @test got == ref
        @test is_closed(got)
        @test isempty(free_variables(got))
    end

    @testset "C. Mixed ForAllIn and ExistsIn" begin
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        mx = membership_formula(x, S)
        my = membership_formula(y, S)
        ctx = FormationContext(mx, my)
        inner = element_equality_formula(S, x, y; formation_context=ctx)
        ex_f = _bind_ex(S, y, inner; context=FormationContext(mx))
        got = _bind_fa(S, x, ex_f)
        ref = forall_in(S) do xv, c1
            exists_in(S; context=c1) do yv, c2
                element_equality_formula(S, xv, yv; formation_context=c2)
            end
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "D. Bound variable index shift under outer binder" begin
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        z = ParameterTerm("z", ObjectKind)
        mx, my, mz = membership_formula(x, S), membership_formula(y, S), membership_formula(z, S)
        ctx = FormationContext(mx, my, mz)
        inner = and_formula(
            element_equality_formula(S, x, y; formation_context=ctx),
            element_equality_formula(S, y, z; formation_context=ctx))
        f1 = _bind_fa(S, z, inner; context=FormationContext(mx, my))
        f2 = _bind_fa(S, y, f1; context=FormationContext(mx))
        got = _bind_fa(S, x, f2)
        ref = forall_in(S) do xv, c1
            forall_in(S; context=c1) do yv, c2
                forall_in(S; context=c2) do zv, c3
                    and_formula(
                        element_equality_formula(S, xv, yv; formation_context=c3),
                        element_equality_formula(S, yv, zv; formation_context=c3))
                end
            end
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "E. Repeated ParameterTerm occurrences" begin
        x = ParameterTerm("x", ObjectKind)
        ctx = FormationContext(membership_formula(x, S))
        inner = and_formula(
            element_equality_formula(S, x, x; formation_context=ctx),
            implies_formula(
                element_equality_formula(S, x, x; formation_context=ctx),
                element_equality_formula(S, x, x; formation_context=ctx)))
        got = _bind_fa(S, x, inner)
        ref = forall_in(S) do xv, c
            and_formula(
                element_equality_formula(S, xv, xv; formation_context=c),
                implies_formula(
                    element_equality_formula(S, xv, xv; formation_context=c),
                    element_equality_formula(S, xv, xv; formation_context=c)))
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "F. Capture avoidance across nested quantifiers" begin
        # Outer parameter x appears inside an inner quantifier over y
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        mx, my = membership_formula(x, S), membership_formula(y, S)
        ctx = FormationContext(mx, my)
        inner = implies_formula(
            element_equality_formula(S, x, y; formation_context=ctx),
            element_equality_formula(S, y, x; formation_context=ctx))
        mid = _bind_fa(S, y, inner; context=FormationContext(mx))
        got = _bind_fa(S, x, mid)
        ref = forall_in(S) do xv, c1
            forall_in(S; context=c1) do yv, c2
                implies_formula(
                    element_equality_formula(S, xv, yv; formation_context=c2),
                    element_equality_formula(S, yv, xv; formation_context=c2))
            end
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "G. MapApplicationTerm qualification preservation" begin
        x = ParameterTerm("x", ObjectKind)
        ctx = FormationContext(membership_formula(x, S))
        fx = apply_term(f_sym, x; context=ctx)
        inner = element_equality_formula(T, fx, fx; formation_context=ctx)
        got = _bind_fa(S, x, inner)
        ref = forall_in(S) do xv, c
            fxv = apply_term(f_sym, xv; context=c)
            element_equality_formula(T, fxv, fxv; formation_context=c)
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "H. ElementEqualityFormula qualification preservation" begin
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        mx, my = membership_formula(x, S), membership_formula(y, S)
        ctx = FormationContext(mx, my)
        eq = element_equality_formula(S, x, y; formation_context=ctx)
        got = _bind_fa(S, x, _bind_fa(S, y, eq; context=FormationContext(mx)))
        ref = forall_in(S) do xv, c1
            forall_in(S; context=c1) do yv, c2
                element_equality_formula(S, xv, yv; formation_context=c2)
            end
        end
        @test got == ref
        @test got.body.body isa ElementEqualityFormula
        @test got.body.body.left_qualification == membership_formula(BoundVariableTerm(1, ObjectKind), S)
        @test got.body.body.right_qualification == membership_formula(BoundVariableTerm(0, ObjectKind), S)
    end

    @testset "I. RelationFormula qualification preservation" begin
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        mx, my = membership_formula(x, S), membership_formula(y, T)
        ctx = FormationContext(mx, my)
        rf = relation_formula(R_sym, x, y; formation_context=ctx)
        got = _bind_fa(S, x, _bind_ex(T, y, rf; context=FormationContext(mx)))
        ref = forall_in(S) do xv, c1
            exists_in(T; context=c1) do yv, c2
                relation_formula(R_sym, xv, yv; formation_context=c2)
            end
        end
        @test got == ref
        @test got.body.body isa RelationFormula
        @test is_closed(got)
    end

    @testset "J. PairTerm and product carrier dependency" begin
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        mx, my = membership_formula(x, S), membership_formula(y, T)
        ctx = FormationContext(mx, my)
        pr = pair_term(ST, x, y; context=ctx)
        eq = element_equality_formula(ST, pr, pr; formation_context=ctx)
        got = _bind_fa(S, x, _bind_fa(T, y, eq; context=FormationContext(mx)))
        ref = forall_in(S) do xv, c1
            forall_in(T; context=c1) do yv, c2
                prv = pair_term(ST, xv, yv; context=c2)
                element_equality_formula(ST, prv, prv; formation_context=c2)
            end
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "K. Invalid domain / kind mismatch rejected (fail closed)" begin
        x = ParameterTerm("x", ObjectKind)
        ctx = FormationContext(membership_formula(x, S))
        body = element_equality_formula(S, x, x; formation_context=ctx)
        # Non-SetKind domain must be rejected
        @test_throws ArgumentError _bind_fa(x, x, body)
        # Mismatched parameter kind (SetKind param with ObjectKind occurrence) must fail closed
        s_param = ParameterTerm("x", SetKind)
        @test_throws ArgumentError _bind_fa(S, s_param, body)
    end

    @testset "L. Multi-sort binding" begin
        x = ParameterTerm("x", ObjectKind)
        y = ParameterTerm("y", ObjectKind)
        mx, my = membership_formula(x, S), membership_formula(y, T)
        ctx = FormationContext(mx, my)
        fx = apply_term(f_sym, x; context=ctx)
        inner = implies_formula(
            relation_formula(R_sym, x, y; formation_context=ctx),
            element_equality_formula(T, fx, y; formation_context=ctx))
        got = _bind_fa(S, x, _bind_fa(T, y, inner; context=FormationContext(mx)))
        ref = forall_in(S) do xv, c1
            forall_in(T; context=c1) do yv, c2
                implies_formula(
                    relation_formula(R_sym, xv, yv; formation_context=c2),
                    element_equality_formula(T, apply_term(f_sym, xv; context=c2), yv; formation_context=c2))
            end
        end
        @test got == ref
        @test is_closed(got)
    end

    @testset "M. Non-closed free parameter preserved cleanly" begin
        x = ParameterTerm("x", ObjectKind)
        z = ParameterTerm("z_free", ObjectKind)
        mx, mz = membership_formula(x, S), membership_formula(z, S)
        ctx = FormationContext(mx, mz)
        inner = element_equality_formula(S, x, z; formation_context=ctx)
        got = _bind_fa(S, x, inner; context=FormationContext(mz))
        @test !is_closed(got)
        @test free_variables(got) == (z,)
    end

    @testset "KernelChecked proof on bound formula" begin
        # Prove ∀ x ∈ S, (x = x) → (x = x) using the bound formula
        x = ParameterTerm("x", ObjectKind)
        ctx = FormationContext(membership_formula(x, S))
        eq = element_equality_formula(S, x, x; formation_context=ctx)
        target = _bind_fa(S, x, implies_formula(eq, eq))
        @test is_closed(target)
        # Build trivial kernel-checked proof: ∀x∈S, (x=x)→(x=x)
        p_x = ParameterTerm("pf_x", ObjectKind)
        inst_body = substitute_bound(target.body, p_x)
        b = Algebra._CertBuilder()
        body_node = Algebra._imp_intro!(b, inst_body.antecedent, Algebra._hyp!(b, 2))
        root_node = Algebra._forall_intro!(b, target, p_x, body_node)
        cert = Algebra._prune_certificate(b, root_node)
        pf = checked_proof(th, target, (), cert)
        @test pf isa CheckedProofArtifact
        @test pf.target == target
    end

    @testset "Stage C: Multi-depth binding (depths 1, 4, 8)" begin
        for depth in (1, 4, 8)
            t0 = time()
            ps = [ParameterTerm("d_$(depth)_$i", ObjectKind) for i in 1:depth]
            mems = [membership_formula(p, S) for p in ps]
            ctx_all = FormationContext(mems...)
            f = element_equality_formula(S, ps[1], ps[end]; formation_context=ctx_all)
            for i in depth:-1:1
                rem_ctx = i > 1 ? FormationContext(mems[1:i-1]...) : nothing
                f = _bind_fa(S, ps[i], f; context=rem_ctx)
            end
            dt = time() - t0
            @test is_closed(f)
            @test isempty(free_variables(f))
            @test dt < 30.0
        end
    end
end
