@testset "Production IR Finite Oracle & Fresh-Process TheoryBundle Replay" begin
    # -------------------------------------------------------------------------
    # 1. Production IR Finite Evaluator (ALG-C05):
    #    Directly evaluates actual production FormalFormulas over finite models!
    # -------------------------------------------------------------------------
    function eval_term(t::FormalTerm, env::Dict{Any, Any}, interp::Dict{Any, Any})
        if t isa MapApplicationTerm
            f = interp[t.map]
            return f(eval_term(t.argument, env, interp))
        elseif haskey(env, t)
            return env[t]
        elseif haskey(interp, t)
            return interp[t]
        else
            error("Unbound term in finite evaluator: $(typeof(t)) -> $(t)")
        end
    end

    function eval_formula(f::FormalFormula, env::Dict{Any, Any}, interp::Dict{Any, Any})
        if f isa ForAllInFormula
            dom = interp[f.domain]
            p = ParameterTerm("eval_fa_$(length(env))", ObjectKind)
            body = substitute_bound(f.body, p)
            for v in dom
                env2 = copy(env); env2[p] = v
                eval_formula(body, env2, interp) || return false
            end
            return true
        elseif f isa ExistsInFormula
            dom = interp[f.domain]
            p = ParameterTerm("eval_ex_$(length(env))", ObjectKind)
            body = substitute_bound(f.body, p)
            for v in dom
                env2 = copy(env); env2[p] = v
                eval_formula(body, env2, interp) && return true
            end
            return false
        elseif f isa ImpliesFormula
            return !eval_formula(f.antecedent, env, interp) || eval_formula(f.consequent, env, interp)
        elseif f isa AndFormula
            return eval_formula(f.left, env, interp) && eval_formula(f.right, env, interp)
        elseif f isa ElementEqualityFormula
            return eval_term(f.left, env, interp) == eval_term(f.right, env, interp)
        else
            error("Unsupported FormalFormula in finite evaluator: $(typeof(f))")
        end
    end

    # Build production formulas on an abstract Group G
    t0 = TheorySnapshot(SemanticSetCore())
    t1, G_car = algebraic_carrier(t0, "Orac.G", "Oracle G")
    t2, opG   = binary_operation(t1, G_car, "Orac.opG", "Op G")
    t3, sgG   = declare_semigroup(t2, magma(t2, G_car, opG), "Orac.sgG", "SG G")
    t4, monG  = declare_monoid(t3, sgG, "Orac.monG", "Mon G")
    t5, grpG  = declare_group(t4, monG, "Orac.grpG", "Grp G")

    function make_interp(elems, binop, e_fn, inv_fn)
        pairs = [(a, b) for a in elems for b in elems]
        return Dict{Any, Any}(
            G_car.symbol => elems,
            opG.presentation.product_carrier.symbol => pairs,
            opG.presentation.proj1_sym => (p -> p[1]),
            opG.presentation.proj2_sym => (p -> p[2]),
            opG.op_sym => (p -> binop(p[1], p[2])),
            monG.identity_sym => e_fn,
            grpG.inverse_sym => inv_fn,
        )
    end

    f_ne    = carrier_nonempty_formula(G_car.symbol)
    f_assoc = associativity_formula(opG)
    f_comm  = commutativity_formula(opG)
    f_econst = Algebra.constant_map_formula(G_car.symbol, monG.identity_sym)
    f_lid   = Algebra.monoid_left_identity_formula(opG, monG.identity_sym)
    f_linv  = left_inverse_formula(opG, monG.identity_sym, grpG.inverse_sym)
    f_pinv  = product_inverse_formula(grpG)

    # Empty carrier counterexample (ALG-C01!):
    # Vacuous universal axioms hold on [], but carrier_nonempty_formula FAILS!
    empty_interp = make_interp(Any[], (a, b) -> a, x -> x, x -> x)
    @test eval_formula(f_assoc, Dict{Any,Any}(), empty_interp) == true
    @test eval_formula(f_lid,   Dict{Any,Any}(), empty_interp) == true
    @test eval_formula(f_ne,    Dict{Any,Any}(), empty_interp) == false

    # Abelian group Z_3 = (0, 1, 2, + mod 3)
    Z3 = [0, 1, 2]
    z3_interp = make_interp(Z3, (a, b) -> mod(a + b, 3), x -> 0, x -> mod(-x, 3))
    @test eval_formula(f_ne,     Dict{Any,Any}(), z3_interp) == true
    @test eval_formula(f_assoc,  Dict{Any,Any}(), z3_interp) == true
    @test eval_formula(f_comm,   Dict{Any,Any}(), z3_interp) == true
    @test eval_formula(f_econst, Dict{Any,Any}(), z3_interp) == true
    @test eval_formula(f_lid,    Dict{Any,Any}(), z3_interp) == true
    @test eval_formula(f_linv,   Dict{Any,Any}(), z3_interp) == true
    @test eval_formula(f_pinv,   Dict{Any,Any}(), z3_interp) == true

    # Wrong constant identity map on Z_3: e(x) = x is NOT constant
    bad_e_interp = make_interp(Z3, (a, b) -> mod(a + b, 3), x -> x, x -> mod(-x, 3))
    @test eval_formula(f_econst, Dict{Any,Any}(), bad_e_interp) == false

    # Non-abelian group S_3: assoc & product_inverse hold, commutativity FAILS!
    S3 = [(1,2,3), (1,3,2), (2,1,3), (2,3,1), (3,1,2), (3,2,1)]
    comp_perm(p, q) = (p[q[1]], p[q[2]], p[q[3]])
    inv_perm(p) = only(filter(q -> comp_perm(p, q) == (1,2,3), S3))
    s3_interp = make_interp(S3, comp_perm, x -> (1,2,3), inv_perm)
    @test eval_formula(f_ne,    Dict{Any,Any}(), s3_interp) == true
    @test eval_formula(f_assoc, Dict{Any,Any}(), s3_interp) == true
    @test eval_formula(f_comm,  Dict{Any,Any}(), s3_interp) == false
    @test eval_formula(f_pinv,  Dict{Any,Any}(), s3_interp) == true

    # Non-associative magma (Z_3, - mod 3): associativity FAILS
    sub3_interp = make_interp(Z3, (a, b) -> mod(a - b, 3), x -> 0, x -> x)
    @test eval_formula(f_assoc, Dict{Any,Any}(), sub3_interp) == false

    # -------------------------------------------------------------------------
    # 2. Portable TheoryBundle (Tags 1-9) + Fresh-Process Replay (including
    #    homomorphism_preserves_identity and Phase 1B theorems!)
    # -------------------------------------------------------------------------
    r0 = TheorySnapshot(SemanticSetCore())
    r1, RG = algebraic_carrier(r0, "Replay.G", "Group G")
    r2, RopG = binary_operation(r1, RG, "Replay.opG", "Op G")
    rmG = magma(r2, RG, RopG)
    r3, thm_id   = prove_identity_uniqueness(r2, rmG)
    r4, rsgG     = declare_semigroup(r3, rmG, "Replay.sgG", "SG G")
    r5, rmonG    = declare_monoid(r4, rsgG, "Replay.monG", "Mon G")
    r6, thm_inv  = prove_inverse_uniqueness(r5, rmonG)
    r7, rgrpG    = declare_group(r6, rmonG, "Replay.grpG", "Grp G")
    r8, thm_lcan = prove_left_cancellation(r7, rgrpG)
    r9, thm_rcan = prove_right_cancellation(r8, rgrpG)
    r10, thm_pinv = prove_product_inverse(r9, rgrpG, thm_inv)
    r11, hom_f   = declare_group_homomorphism(r10, rgrpG, rgrpG, "Replay.f", "Endo f")
    r12, thm_hid = prove_homomorphism_preserves_identity(r11, hom_f, thm_lcan)
    r13, thm_hinv = prove_homomorphism_preserves_inverse(r12, hom_f, thm_hid, thm_inv)

    bundle = TheoryBundle(r13)
    bytes = encode_bundle(bundle)
    expected_digest = string(theory_digest(r13))

    # In-process replay
    replayed_inproc = replay_bundle(bytes).theory
    @test string(theory_digest(replayed_inproc)) == expected_digest

    # Fresh-process replay in an independent Julia subprocess
    mktempdir() do tmpdir
        bundle_path = joinpath(tmpdir, "algebra_phase1b.bundle")
        write(bundle_path, bytes)
        replay_keys = (
            semantic_key(thm_id),
            semantic_key(thm_inv),
            semantic_key(thm_lcan),
            semantic_key(thm_rcan),
            semantic_key(thm_pinv),
            semantic_key(thm_hid),
            semantic_key(thm_hinv),
        )
        script = """
        using SetSemantics
        bytes = read($(repr(bundle_path)))
        res = replay_bundle(bytes)
        t = res.theory
        println("DIGEST=", theory_digest(t))
        for k in $(repr(replay_keys))
            d = only(filter(x -> semantic_key(x) == k, declarations(t)))
            println(k, "=", verification_class(d))
        end
        """
        proj = Base.active_project()
        cmd = `$(Base.julia_cmd()) --project=$proj --startup-file=no -e $script`
        out = read(cmd, String)
        @test occursin("DIGEST=$(expected_digest)", out)
        for k in replay_keys
            @test occursin("$(k)=KernelChecked", out)
        end
    end
end
