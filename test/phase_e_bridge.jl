using Test
using SetSemantics

# Phase E adversarial bridge corpus: runtime evidence must stay evidence,
# formal proof must stay proof, and the bridge must never blur the two.

struct _BridgeEndpointSet
    token::Base.RefValue{Nothing}
    accepts::Bool
end
_BridgeEndpointSet(accepts::Bool) = _BridgeEndpointSet(Ref(nothing), accepts)

struct _BridgeEqSet
    accepts::Bool
end

struct _BridgeThrowingSet end
struct _BridgeForeignTerm <: SetSemantics.FormalTerm end
struct _BridgeForeignFormula <: SetSemantics.FormalFormula end

SetSemantics.same_context(a::_BridgeEndpointSet, b::_BridgeEndpointSet) =
    a.token === b.token ?
        Judgment(Affirmed; provenance="same bridge endpoint context") :
        Judgment(Denied; provenance="distinct bridge endpoint contexts are incompatible")
SetSemantics.membership(x::Int, s::_BridgeEndpointSet) =
    Judgment(s.accepts ? Affirmed : Denied; provenance="bridge endpoint membership")

# Julia software equality claims these are identical; the bridge must not care.
Base.:(==)(::_BridgeEqSet, ::_BridgeEqSet) = true
Base.isequal(::_BridgeEqSet, ::_BridgeEqSet) = true
Base.hash(::_BridgeEqSet, h::UInt) = h
SetSemantics.membership(x::Int, s::_BridgeEqSet) =
    Judgment(s.accepts ? Affirmed : Denied; provenance="eq-set membership")

SetSemantics.membership(x, ::_BridgeThrowingSet) =
    error("provider programmer error, not mathematical uncertainty")

function _bridge_assume_all(theory, candidate)
    return Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
end

function _bridge_world()
    root = TheorySnapshot()
    t, X_decl = declare_set(root, "bridge.X", "X", ObjectKind,
        _bridge_assume_all(root, set_candidate(root, "bridge.X", "X", ObjectKind)))
    t, Y_decl = declare_set(t, "bridge.Y", "Y", ObjectKind,
        _bridge_assume_all(t, set_candidate(t, "bridge.Y", "Y", ObjectKind)))
    t, f_decl = declare_map(t, "bridge.f", "f", X_decl, X_decl, Y_decl,
        _bridge_assume_all(t, map_candidate(t, "bridge.f", "f", X_decl, X_decl, Y_decl)))
    t, R_decl = declare_relation(t, "bridge.R", "R", X_decl, X_decl,
        _bridge_assume_all(t, relation_candidate(t, "bridge.R", "R", X_decl, X_decl)))
    t, a_decl = declare_object(t, "bridge.a", "a")
    t, copy_decl = define_object(t, "bridge.copy", "a copy", formal_symbol(a_decl))

    X_sym = formal_symbol(X_decl)
    Y_sym = formal_symbol(Y_decl)
    a_sym = formal_symbol(a_decl)
    f_sym = formal_symbol(f_decl)
    R_sym = formal_symbol(R_decl)

    p = membership_formula(a_sym, X_sym)
    t, A_decl = declare_axiom(t, "bridge.A", "Axiom A", p)
    t, T_decl = declare_theorem(t, "bridge.T", "Theorem T", p,
        checked_proof(t, p, (TopLevelAxiomPremise(declaration_ref(A_decl)),),
            ProofCertificate((HypothesisNode(1),), 1)))

    bottom = BottomFormula()
    logic = ImpliesFormula(bottom, bottom)
    t, logic_decl = prove_theorem(t, "bridge.logic", "Pure logic", logic, (),
        ProofCertificate((HypothesisNode(1), ImplicationIntroNode(bottom, 1)), 2))

    respect_ref = only(filter(ref -> ref.label == "map.respectfulness",
        admission_assumption_refs(t, f_decl)))
    respect_formula = required_obligations(t, f_decl)[2][2]
    t, respect_decl = declare_theorem(t, "bridge.respect", "Respectfulness",
        respect_formula,
        checked_proof(t, respect_formula,
            (AdmissionAssumptionPremise(respect_ref),),
            ProofCertificate((HypothesisNode(1),), 1)))

    t, conjecture_decl = declare_conjecture(t, "bridge.C", "Conjecture", p)

    membership_context = FormationContext(membership_formula(a_sym, X_sym))
    equality = element_equality_formula(X_sym, a_sym, a_sym;
        formation_context=membership_context)
    relation_atom = relation_formula(R_sym, a_sym, a_sym;
        formation_context=membership_context)
    application = apply_term(f_sym, a_sym; context=FormationContext(
        membership_formula(a_sym, f_sym.actual_domain)))
    product = product_set(X_sym, X_sym)
    pair = pair_term(product, a_sym, a_sym; context=membership_context)
    universal = forall_in(X_sym) do x
        membership_formula(x, X_sym)
    end

    return (theory=t, root=root,
        X_decl=X_decl, Y_decl=Y_decl, f_decl=f_decl, R_decl=R_decl,
        a_decl=a_decl, copy_decl=copy_decl, A_decl=A_decl, T_decl=T_decl,
        logic_decl=logic_decl, respect_decl=respect_decl,
        conjecture_decl=conjecture_decl,
        X_sym=X_sym, Y_sym=Y_sym, a_sym=a_sym, f_sym=f_sym, R_sym=R_sym,
        p=p, logic=logic, equality=equality, relation_atom=relation_atom,
        application=application, product=product, pair=pair, universal=universal,
        X_rt=PredicateSet(:bridge_X, x -> x isa Int && x > 0),
        Y_rt=PredicateSet(:bridge_Y, x -> x isa Int),
        X_bad_rt=PredicateSet(:bridge_X_bad, x -> x isa Int && x > 100),
        X_unknown_rt=PredicateSet(:bridge_X_unknown,
            x -> Judgment(Unknown; provenance="no membership decision procedure")))
end

const _BRIDGE = _bridge_world()
const _BRIDGE_F_RT = SetSemantics.Map(_BRIDGE.X_rt, _BRIDGE.Y_rt, x -> x + 1)
const _BRIDGE_R_RT = SetSemantics.Relation(_BRIDGE.X_rt, _BRIDGE.X_rt, (x, y) -> x == y)

function _bridge_good_interpretation()
    i = RuntimeInterpretation(_BRIDGE.theory)
    i, _ = assume_set_binding(i, _BRIDGE.X_decl, _BRIDGE.X_rt)
    i, _ = assume_set_binding(i, _BRIDGE.Y_decl, _BRIDGE.Y_rt)
    i, _ = assume_object_binding(i, _BRIDGE.a_decl, 1)
    i, _ = assume_map_binding(i, _BRIDGE.f_decl, _BRIDGE_F_RT)
    i, _ = assume_relation_binding(i, _BRIDGE.R_decl, _BRIDGE_R_RT)
    return i
end

function _bridge_bad_interpretation()
    i = RuntimeInterpretation(_BRIDGE.theory)
    i, _ = assume_set_binding(i, _BRIDGE.X_decl, _BRIDGE.X_bad_rt)
    i, _ = assume_object_binding(i, _BRIDGE.a_decl, 1)
    return i
end

function _bridge_unknown_interpretation()
    i = RuntimeInterpretation(_BRIDGE.theory)
    i, _ = assume_set_binding(i, _BRIDGE.X_decl, _BRIDGE.X_unknown_rt)
    i, _ = assume_object_binding(i, _BRIDGE.a_decl, 1)
    return i
end

@testset "Phase E interpretation substrate" begin
    world = _BRIDGE
    i0 = RuntimeInterpretation(world.theory)
    @test interpretation_theory(i0) === world.theory
    @test theory_digest(i0) == theory_digest(world.theory)
    @test isempty(bindings(i0))
    @test (@inferred portability(i0)) === SessionLocal
    @test !is_portable(i0)

    handle = RuntimeHandle(world.X_rt)
    @test portability(handle) === SessionLocal
    @test !is_portable(handle)
    @test runtime_value(handle) === world.X_rt

    i1, x_binding = assume_set_binding(i0, world.X_decl, world.X_rt)
    @test isempty(bindings(i0))
    @test length(bindings(i1)) == 1
    @test (@inferred formal_ref(x_binding)) == declaration_ref(world.X_decl)
    @test (@inferred binding_category(x_binding)) === SetBinding
    @test portability(x_binding) === SessionLocal
    @test !is_portable(x_binding)
    @test runtime_binding(i1, declaration_ref(world.X_decl)) === x_binding
    @test runtime_binding(i1, world.X_decl) === x_binding
    @test runtime_value(i1, declaration_ref(world.X_decl)) === world.X_rt
    @test_throws MissingRuntimeBindingError runtime_binding(i0,
        declaration_ref(world.X_decl))

    # The same raw runtime object may be wrapped by separate handles and bound
    # in separate interpretations without any mathematical identification.
    twin_a, _ = assume_set_binding(i0, world.X_decl, RuntimeHandle(world.X_rt))
    twin_b, _ = assume_set_binding(i0, world.X_decl, RuntimeHandle(world.X_rt))
    @test runtime_handle(runtime_binding(twin_a, world.X_decl)) !==
        runtime_handle(runtime_binding(twin_b, world.X_decl))

    # Binding categories must match the resolved declaration exactly.
    @test_throws RuntimeBindingKindError assume_set_binding(i0, world.a_decl, 1)
    @test_throws RuntimeBindingKindError assume_object_binding(i0, world.X_decl,
        world.X_rt)
    @test_throws RuntimeBindingKindError assume_map_binding(i0, world.X_decl,
        world.X_rt)
    @test_throws RuntimeBindingKindError assume_set_binding(i0, world.f_decl,
        _BRIDGE_F_RT)
    @test_throws RuntimeBindingKindError assume_relation_binding(i0, world.f_decl,
        _BRIDGE_F_RT)
    @test_throws RuntimeBindingKindError assume_object_binding(i0, world.R_decl,
        _BRIDGE_R_RT)
    @test_throws RuntimeBindingKindError assume_set_binding(i0, world.A_decl,
        world.X_rt)
    @test_throws RuntimeBindingKindError assume_object_binding(i0, world.T_decl, 1)
    @test_throws RuntimeBindingKindError assume_set_binding(i0,
        world.conjecture_decl, world.X_rt)

    # A Definition is an admitted ObjectKind denotation and may be object-bound.
    i_copy, copy_binding = assume_object_binding(i0, world.copy_decl, 1)
    @test binding_category(copy_binding) === ObjectBinding

    # Duplicate binding of one formal denotation is rejected.
    @test_throws RuntimeBindingConflictError assume_set_binding(i1, world.X_decl,
        world.X_rt)
    @test_throws RuntimeBindingConflictError assume_set_binding(i1,
        declaration_ref(world.X_decl), world.X_rt)

    # A reference outside the exact theory ancestry is a configuration error.
    branch, _ = declare_object(world.root, "bridge.other", "other")
    branch_interpretation = RuntimeInterpretation(branch)
    @test_throws RuntimeBindingTheoryError assume_set_binding(
        branch_interpretation, declaration_ref(world.X_decl), world.X_rt)
    @test_throws RuntimeBindingTheoryError realize_term(branch_interpretation,
        world.X_sym)
    early, _ = declare_set(world.root, "bridge.early", "early", ObjectKind,
        _bridge_assume_all(world.root, set_candidate(world.root, "bridge.early",
            "early", ObjectKind)))
    early_interpretation = RuntimeInterpretation(early)
    @test_throws RuntimeBindingTheoryError assume_object_binding(
        early_interpretation, declaration_ref(world.a_decl), 1)

    # Axiom/theorem/conjecture declarations are not denotational bindings.
    @test_throws RuntimeBindingKindError assume_object_binding(i0,
        world.logic_decl, 1)

    # No global registry: a fresh interpretation of the same theory is empty.
    fresh = RuntimeInterpretation(world.theory)
    @test isempty(bindings(fresh))
    @test_throws MissingRuntimeBindingError observe(fresh, world.p)
end

@testset "Phase E structural binding checks" begin
    world = _BRIDGE
    i = RuntimeInterpretation(world.theory)
    i, _ = assume_set_binding(i, world.X_decl, world.X_rt)
    i, _ = assume_set_binding(i, world.Y_decl, world.Y_rt)

    checked_i, map_binding = checked_map_binding(i, world.f_decl, _BRIDGE_F_RT)
    @test is_affirmed(check_binding(checked_i, map_binding))

    checked_i2, relation_binding = checked_relation_binding(i, world.R_decl,
        _BRIDGE_R_RT)
    @test is_affirmed(check_binding(checked_i2, relation_binding))

    # Unknown endpoint identity rejects a checked binding but not an assumed one.
    foreign_source = PredicateSet(:bridge_foreign, x -> x isa Int)
    unknown_map = SetSemantics.Map(foreign_source, world.Y_rt, x -> x)
    @test_throws RuntimeBindingConflictError checked_map_binding(i, world.f_decl,
        unknown_map)
    assumed_i, assumed_map = assume_map_binding(i, world.f_decl, unknown_map)
    @test is_unknown(check_binding(assumed_i, assumed_map))

    # Denied endpoint identity is a structural contradiction.
    denied_source = _BridgeEndpointSet(true)
    denied_target = _BridgeEndpointSet(true)
    denied_map = SetSemantics.Map(denied_source, world.Y_rt, x -> x)
    denied_i, _ = assume_set_binding(RuntimeInterpretation(world.theory),
        world.X_decl, denied_target)
    denied_i, _ = assume_set_binding(denied_i, world.Y_decl, world.Y_rt)
    denied_i, denied_binding = assume_map_binding(denied_i, world.f_decl,
        denied_map)
    @test is_denied(check_binding(denied_i, denied_binding))
    @test_throws RuntimeBindingConflictError checked_map_binding(denied_i,
        world.f_decl, denied_map)

    # Object and set bindings have no structural check.
    object_i, object_binding = assume_object_binding(i, world.a_decl, 1)
    @test is_not_applicable(check_binding(object_i, object_binding))
    @test is_not_applicable(check_binding(i, runtime_binding(i, world.X_decl)))

    # A structural check needs the formal endpoint bindings to exist.
    partial_i, _ = assume_set_binding(RuntimeInterpretation(world.theory),
        world.X_decl, world.X_rt)
    partial_i, partial_binding = assume_map_binding(partial_i, world.f_decl,
        _BRIDGE_F_RT)
    @test_throws MissingRuntimeBindingError check_binding(partial_i,
        partial_binding)
end

@testset "Phase E runtime term realization" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()

    @test realize_term(i, world.a_sym) == 1
    @test realize_term(i, world.X_sym) === world.X_rt
    @test realize_term(i, world.f_sym) === _BRIDGE_F_RT
    @test realize_term(i, world.R_sym) === _BRIDGE_R_RT
    @test realize_term(i, RuntimeConstantTerm(:tag, ObjectKind)) === :tag
    @test realize_term(i, world.application) == 2
    @test realize_term(i, world.pair) == (1, 1)

    product_rt = realize_term(i, world.product)
    @test is_affirmed(membership((1, 1), product_rt))
    @test is_denied(membership((-1, 1), product_rt))
    @test is_not_applicable(membership(:not_a_pair, product_rt))

    @test realize_term(i, ParameterTerm("bridge.p", ObjectKind);
        parameters=("bridge.p" => 42,)) == 42
    @test_throws RuntimeEvaluationError realize_term(i,
        ParameterTerm("bridge.p", ObjectKind))
    @test realize_term(i, BoundVariableTerm(0, ObjectKind); bound=(7,)) == 7
    @test_throws RuntimeEvaluationError realize_term(i,
        BoundVariableTerm(0, ObjectKind))

    @test_throws MissingRuntimeBindingError realize_term(
        RuntimeInterpretation(world.theory), world.a_sym)
    ghost = DeclaredConstantTerm("bridge.ghost", ObjectKind)
    @test_throws RuntimeBindingTheoryError realize_term(i, ghost)

    # Realization goes through the map protocol; protocol errors propagate.
    negative = RuntimeConstantTerm(-5, ObjectKind)
    bad_application = apply_term(world.f_sym, negative;
        context=FormationContext(membership_formula(negative,
            world.f_sym.actual_domain)))
    @test_throws OutsideSourceError realize_term(i, bad_application)
end

@testset "Phase E runtime observations" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()

    obs = observe(i, world.p)
    @test obs isa RuntimeObservation
    @test portability(obs) === SessionLocal
    @test !is_portable(obs)
    @test is_affirmed(judgment(obs))
    @test is_established(judgment(obs))
    @test observation_operation(obs) === :membership
    @test observation_formula(obs) == world.p
    @test Tuple(b.reference for b in observation_bindings(obs)) ==
        (declaration_ref(world.a_decl), declaration_ref(world.X_decl))

    denied_obs = observe(_bridge_bad_interpretation(), world.p)
    @test is_denied(judgment(denied_obs))

    unknown_obs = observe(_bridge_unknown_interpretation(), world.p)
    @test is_unknown(judgment(unknown_obs))
    @test observation_operation(unknown_obs) === :membership

    subset_refl = observe(i, subset_formula(world.X_sym, world.X_sym))
    @test is_affirmed(judgment(subset_refl))
    @test observation_operation(subset_refl) === :subseteq
    subset_cross = observe(i, subset_formula(world.X_sym, world.Y_sym))
    @test is_unknown(judgment(subset_cross))

    relation_obs = observe(i, world.relation_atom)
    @test is_affirmed(judgment(relation_obs))
    @test observation_operation(relation_obs) === :relates
    two = RuntimeConstantTerm(2, ObjectKind)
    relation_denied = observe(i, SetSemantics._make_relation_formula(
        world.R_sym, world.a_sym, two,
        membership_formula(world.a_sym, world.R_sym.left_set),
        membership_formula(two, world.R_sym.right_set)))
    @test is_denied(judgment(relation_denied))

    equality_obs = observe(i, world.equality)
    @test is_unknown(judgment(equality_obs))
    @test observation_operation(equality_obs) === :equal_in

    conjunction = observe(i, and_formula(world.p, world.p))
    @test is_affirmed(judgment(conjunction))
    @test observation_operation(conjunction) === :and
    denied_conjunct = observe(i, and_formula(world.p,
        runtime_membership_formula(-1, world.X_sym)))
    @test is_denied(judgment(denied_conjunct))

    # Quantifiers and other compound forms are not evaluated: Unknown, never
    # enumeration, never Denied.
    quantified = observe(i, world.universal)
    @test is_unknown(judgment(quantified))
    @test observation_operation(quantified) === :unevaluated
    for formula in (or_formula(world.p, world.p),
            implies_formula(world.p, world.p), BottomFormula())
        local_obs = observe(i, formula)
        @test is_unknown(judgment(local_obs))
        @test observation_operation(local_obs) === :unevaluated
    end

    # A runtime-constant formula is session-local evidence even when affirmed.
    runtime_formula = runtime_membership_formula(1, world.X_sym)
    @test portability(runtime_formula) === SessionLocal
    runtime_obs = observe(i, runtime_formula)
    @test is_affirmed(judgment(runtime_obs))
    @test portability(runtime_obs) === SessionLocal

    # Missing bindings are configuration errors, not mathematical outcomes.
    @test_throws MissingRuntimeBindingError observe(
        RuntimeInterpretation(world.theory), world.p)

    # Provider programmer errors propagate; they are not Unknown.
    throwing_formula = runtime_membership_formula(1,
        RuntimeConstantTerm(_BridgeThrowingSet(), SetKind))
    @test_throws ErrorException observe(i, throwing_formula)
end

@testset "Phase E formal judgments" begin
    world = _BRIDGE
    theory = world.theory

    theorem_judgment = formal_judgment(theory, world.T_decl)
    @test is_affirmed(theorem_judgment)
    @test is_assumption_dependent(theorem_judgment)

    logic_judgment = formal_judgment(theory, world.logic_decl)
    @test is_affirmed(logic_judgment)
    @test is_established(logic_judgment)

    axiom_judgment = formal_judgment(theory, world.A_decl)
    @test is_affirmed(axiom_judgment)
    @test is_assumption_dependent(axiom_judgment)

    admission_judgment = formal_judgment(theory, world.respect_decl)
    @test is_affirmed(admission_judgment)
    @test is_assumption_dependent(admission_judgment)

    @test formal_judgment(theory, declaration_ref(world.T_decl)) ==
        theorem_judgment

    @test_throws ArgumentError formal_judgment(theory, world.conjecture_decl)
    @test_throws ArgumentError formal_judgment(theory, world.X_decl)
    @test_throws ArgumentError formal_judgment(theory, world.copy_decl)
    @test_throws UnknownDeclarationReferenceError formal_judgment(world.root,
        world.T_decl)

    # Kernel checking does not erase assumption provenance.
    @test verification_class(world.T_decl) === KernelChecked
    @test !is_established(theorem_judgment)
end

@testset "Phase E interpreted formal support" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()

    support = interpret_theorem(i, world.T_decl)
    @test portability(support) === SessionLocal
    @test !is_portable(support)
    @test formal_ref(support) == declaration_ref(world.T_decl)
    @test statement(support) == world.p
    @test is_affirmed(judgment(support))
    @test is_assumption_dependent(judgment(support))
    @test is_assumption_dependent(formal_judgment(support))
    @test Tuple(b.reference for b in support_bindings(support)) ==
        (declaration_ref(world.a_decl), declaration_ref(world.X_decl))

    # Even an assumption-free formal theorem reads through binding assumptions.
    logic_support = interpret_theorem(i, world.logic_decl)
    @test is_established(formal_judgment(logic_support))
    @test is_assumption_dependent(judgment(logic_support))
    @test isempty(support_bindings(logic_support))

    axiom_support = interpret_theorem(i, world.A_decl)
    @test is_assumption_dependent(judgment(axiom_support))

    @test_throws MissingRuntimeBindingError interpret_theorem(
        RuntimeInterpretation(world.theory), world.T_decl)
    @test_throws MethodError interpret_theorem(i, world.conjecture_decl)
    alien_theory, alien = declare_object(world.root, "bridge.alien", "alien")
    @test_throws UnknownDeclarationReferenceError interpret_theorem(i,
        declaration_ref(alien))
end

@testset "Phase E comparison diagnostics" begin
    world = _BRIDGE
    good = _bridge_good_interpretation()

    agreement = compare(interpret_theorem(good, world.T_decl),
        observe(good, world.p))
    @test comparison_status(agreement) === Agreement
    @test portability(agreement) === SessionLocal
    @test !is_portable(agreement)

    bad = _bridge_bad_interpretation()
    conflict = compare(interpret_theorem(bad, world.T_decl), observe(bad,
        world.p))
    @test comparison_status(conflict) === Conflict

    unknown = _bridge_unknown_interpretation()
    undetermined = compare(interpret_theorem(unknown, world.T_decl),
        observe(unknown, world.p))
    @test comparison_status(undetermined) === Undetermined

    # Different propositions are not comparable.
    mismatch = compare(interpret_theorem(good, world.T_decl),
        observe(good, subset_formula(world.X_sym, world.X_sym)))
    @test comparison_status(mismatch) === NotComparable

    # A nominally different interpretation is not comparable even with the
    # same theory and the same raw runtime objects.
    rebuilt = _bridge_good_interpretation()
    cross = compare(interpret_theorem(good, world.T_decl), observe(rebuilt,
        world.p))
    @test comparison_status(cross) === NotComparable

    # Conflict is diagnostic: the theory is untouched and not inconsistent.
    @test comparison_status(conflict) === Conflict
    @test consistency_status(world.theory) === NoKnownContradiction
    @test theory_digest(world.theory) == theory_digest(_BRIDGE.theory)

    # Agreement is diagnostic: it does not change verification status.
    @test verification_class(world.T_decl) === KernelChecked
    @test is_assumption_dependent(formal_judgment(world.theory, world.T_decl))
end

@testset "Phase E flagship three-interpretation benchmark" begin
    world = _BRIDGE
    theory = world.theory
    formula = world.p

    good = _bridge_good_interpretation()
    bad = _bridge_bad_interpretation()
    unknown = _bridge_unknown_interpretation()

    formal = formal_judgment(theory, world.T_decl)
    @test is_affirmed(formal) && is_assumption_dependent(formal)

    good_support = interpret_theorem(good, world.T_decl)
    good_observation = observe(good, formula)
    good_comparison = compare(good_support, good_observation)
    @test is_affirmed(judgment(good_observation))
    @test comparison_status(good_comparison) === Agreement

    bad_support = interpret_theorem(bad, world.T_decl)
    bad_observation = observe(bad, formula)
    bad_comparison = compare(bad_support, bad_observation)
    @test is_denied(judgment(bad_observation))
    @test comparison_status(bad_comparison) === Conflict

    unknown_support = interpret_theorem(unknown, world.T_decl)
    unknown_observation = observe(unknown, formula)
    unknown_comparison = compare(unknown_support, unknown_observation)
    @test is_unknown(judgment(unknown_observation))
    @test comparison_status(unknown_comparison) === Undetermined

    # One exact theory, three session-local interpretations.
    @test theory_digest(good) == theory_digest(bad) ==
        theory_digest(unknown) == theory_digest(theory)
    @test formal_ref(good_support) == formal_ref(bad_support) ==
        formal_ref(unknown_support) == declaration_ref(world.T_decl)
    @test is_assumption_dependent(judgment(good_support)) &&
        is_assumption_dependent(judgment(bad_support)) &&
        is_assumption_dependent(judgment(unknown_support))

    explained = explain(good_comparison)
    @test explained.status === Agreement
    @test explained.theory == theory_digest(theory)
    @test explain(good_observation).operation === :membership
    @test !isempty(explain(good_support).runtime_bindings)
end

@testset "Phase E proof-promotion firewall" begin
    world = _BRIDGE
    theory = world.theory
    i = _bridge_good_interpretation()
    obs = observe(i, world.p)
    @test is_affirmed(judgment(obs))
    runtime_judgment = judgment(obs)
    certificate = ProofCertificate((HypothesisNode(1),), 1)

    # Runtime artifacts cannot be proof premises.
    @test_throws ArgumentError checked_proof(theory, world.p, (obs,), certificate)
    @test_throws ArgumentError checked_proof(theory, world.p,
        (runtime_judgment,), certificate)

    # Runtime artifacts cannot become axioms, theorems, or obligation proofs.
    @test_throws MethodError declare_axiom(theory, "bridge.z1", "z", obs)
    @test_throws MethodError declare_axiom(theory, "bridge.z2", "z",
        runtime_judgment)
    @test_throws MethodError declare_theorem(theory, "bridge.z3", "z", obs,
        checked_proof(theory, world.p,
            (TopLevelAxiomPremise(declaration_ref(world.A_decl)),), certificate))
    @test_throws MethodError prove_obligation(theory, world.f_decl,
        "map.respectfulness", obs)
    @test_throws MethodError prove_obligation(theory, world.f_decl,
        "map.respectfulness", runtime_judgment)

    # No conversion path from runtime evidence into proof artifacts.
    @test !applicable(convert, Theorem, obs)
    @test !applicable(convert, Axiom, obs)
    @test !applicable(convert, CheckedProofArtifact, obs)
    @test !applicable(convert, ProvenObligation, obs)
    @test !applicable(formal_judgment, theory, obs)
    @test !applicable(interpret_theorem, i, obs)
    @test !isdefined(SetSemantics, :axiom_from_judgment)

    # The bridge cannot be smuggled into the portable artifact path.
    @test_throws MethodError TheoryBundle(obs)
    @test_throws MethodError SetSemantics._wformal(IOBuffer(), obs)
    @test_throws MethodError SetSemantics._wformal(IOBuffer(), runtime_judgment)
end

@testset "Phase E portability firewall and Phase D regression" begin
    world = _BRIDGE
    theory = world.theory

    bytes_before = encode_bundle(TheoryBundle(theory))
    good = _bridge_good_interpretation()
    bad = _bridge_bad_interpretation()
    support = interpret_theorem(good, world.T_decl)
    observation = observe(bad, world.p)
    comparison = compare(interpret_theorem(bad, world.T_decl),
        observe(bad, world.p))

    # Bridge state never contaminates formal serialization.
    @test encode_bundle(TheoryBundle(theory)) == bytes_before
    replayed = replay_bundle(bytes_before)
    @test theory_digest(replayed.theory) == theory_digest(theory)

    # Session-local formal syntax still cannot enter portable proofs.
    local_target = MembershipFormula(RuntimeConstantTerm(1, ObjectKind),
        world.X_sym)
    @test_throws ArgumentError checked_proof(theory, local_target, (),
        ProofCertificate((HypothesisNode(1),), 1))
    @test_throws ArgumentError SetSemantics._wformal(IOBuffer(),
        RuntimeConstantTerm(1))

    for artifact in (good, runtime_binding(good, world.X_decl),
            runtime_handle(runtime_binding(good, world.X_decl)),
            observation, support, comparison)
        @test portability(artifact) === SessionLocal
        @test !is_portable(artifact)
    end

    # Portable theory replay in a fresh process is unaffected by the bridge.
    mktempdir() do directory
        artifact_path = joinpath(directory, "theory.bundle")
        write(artifact_path, bytes_before)
        depot = joinpath(directory, "depot")
        expected = string(theory_digest(theory))
        script = "using SetSemantics; result = replay_bundle(read(ARGS[1])); " *
            "string(theory_digest(result.theory)) == ARGS[2] || error(\"replay mismatch\")"
        command = `$(Base.julia_cmd()) --project=$(dirname(@__DIR__)) --startup-file=no -e $script $artifact_path $expected`
        @test success(addenv(command, "JULIA_DEPOT_PATH" => depot,
            "JULIA_PKG_PRECOMPILE_AUTO" => "0"))
    end
end

@testset "Phase E Julia-equality separation" begin
    world = _BRIDGE

    # Julia ==, isequal, and hash claim these providers are identical; the
    # bridge must still observe them as distinct runtime interpretations.
    affirming = RuntimeInterpretation(world.theory)
    affirming, _ = assume_set_binding(affirming, world.X_decl,
        _BridgeEqSet(true))
    affirming, _ = assume_object_binding(affirming, world.a_decl, 1)
    denying = RuntimeInterpretation(world.theory)
    denying, _ = assume_set_binding(denying, world.X_decl, _BridgeEqSet(false))
    denying, _ = assume_object_binding(denying, world.a_decl, 1)

    @test _BridgeEqSet(true) == _BridgeEqSet(false)
    @test is_affirmed(judgment(observe(affirming, world.p)))
    @test is_denied(judgment(observe(denying, world.p)))
    @test comparison_status(compare(interpret_theorem(denying, world.T_decl),
        observe(denying, world.p))) === Conflict

    # Mathematical equality never falls back to Julia ==.
    i = _bridge_good_interpretation()
    equality_obs = observe(i, world.equality)
    @test is_unknown(judgment(equality_obs))
    @test equal_in(1, 1, world.X_rt) |> is_unknown
end

@testset "Phase E bridge inference spot checks" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()
    binding = runtime_binding(i, world.X_decl)
    @test (@inferred portability(i)) === SessionLocal
    @test (@inferred portability(binding)) === SessionLocal
    @test (@inferred formal_ref(binding)) == declaration_ref(world.X_decl)
    @test (@inferred binding_category(binding)) === SetBinding
    @test (@inferred theory_digest(i)) == theory_digest(world.theory)
    comparison = compare(interpret_theorem(i, world.T_decl), observe(i, world.p))
    @test (@inferred comparison_status(comparison)) === Agreement
end

@testset "Phase E exact formal signature sealing" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()
    @test realize_term(i, world.a_sym) == 1
    @test realize_term(i, world.X_sym) === world.X_rt
    @test realize_term(i, world.f_sym) === _BRIDGE_F_RT
    @test realize_term(i, world.R_sym) === _BRIDGE_R_RT

    forged_set = DeclaredConstantTerm(semantic_id(world.X_decl), ObjectKind)
    forged_object = DeclaredConstantTerm(semantic_id(world.a_decl), SetKind)
    for symbol in (forged_set, forged_object)
        @test_throws RuntimeBindingTheoryError realize_term(i, symbol)
    end
    @test_throws RuntimeBindingTheoryError observe(i,
        MembershipFormula(world.a_sym, forged_object))

    f = world.f_sym
    forged_maps = (
        FormalMapSymbol(f.semantic_id, world.Y_sym, f.actual_domain,
            f.target_set, f.argument_kind, f.result_kind),
        FormalMapSymbol(f.semantic_id, f.source_set, world.Y_sym,
            f.target_set, f.argument_kind, f.result_kind),
        FormalMapSymbol(f.semantic_id, f.source_set, f.actual_domain,
            world.X_sym, f.argument_kind, f.result_kind),
        FormalMapSymbol(f.semantic_id, f.source_set, f.actual_domain,
            f.target_set, SetKind, f.result_kind),
        FormalMapSymbol(f.semantic_id, f.source_set, f.actual_domain,
            f.target_set, f.argument_kind, SetKind),
    )
    for symbol in forged_maps
        @test_throws RuntimeBindingTheoryError realize_term(i, symbol)
    end
    forged_application = apply_term(first(forged_maps), world.a_sym;
        context=FormationContext(membership_formula(world.a_sym,
            first(forged_maps).actual_domain)))
    @test_throws RuntimeBindingTheoryError realize_term(i, forged_application)

    R = world.R_sym
    forged_relations = (
        FormalRelationSymbol(R.semantic_id, world.Y_sym, R.right_set,
            R.left_kind, R.right_kind),
        FormalRelationSymbol(R.semantic_id, R.left_set, world.Y_sym,
            R.left_kind, R.right_kind),
        FormalRelationSymbol(R.semantic_id, R.left_set, R.right_set,
            SetKind, R.right_kind),
        FormalRelationSymbol(R.semantic_id, R.left_set, R.right_set,
            R.left_kind, SetKind),
    )
    for symbol in forged_relations
        @test_throws RuntimeBindingTheoryError realize_term(i, symbol)
    end
    forged_relation_atom = relation_formula(first(forged_relations),
        world.a_sym, world.a_sym; formation_context=FormationContext(
            membership_formula(world.a_sym, world.Y_sym),
            membership_formula(world.a_sym, world.X_sym)))
    @test_throws RuntimeBindingTheoryError observe(i, forged_relation_atom)

    @test_throws RuntimeBindingTheoryError realize_term(i,
        DeclaredConstantTerm("ghost.object", ObjectKind))
    @test_throws RuntimeBindingTheoryError realize_term(i,
        DeclaredConstantTerm("ghost.set", SetKind))
    @test_throws RuntimeBindingTheoryError realize_term(i,
        FormalMapSymbol("ghost.map", world.X_sym, world.X_sym, world.Y_sym))
    @test_throws RuntimeBindingTheoryError realize_term(i,
        FormalRelationSymbol("ghost.relation", world.X_sym, world.X_sym))
    @test realize_term(i, RuntimeConstantTerm(7)) == 7
    @test realize_term(i, ParameterTerm("p", ObjectKind); parameters=(p=9,)) == 9
    @test realize_term(i, BoundVariableTerm(0, ObjectKind); bound=(11,)) == 11
end

@testset "Phase E recursive exact formal tree" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()
    ghost = DeclaredConstantTerm("ghost.context", SetKind)
    product = product_set(ghost, ghost)
    pair = pair_term(product, world.a_sym, world.a_sym;
        context=FormationContext(membership_formula(world.a_sym, ghost)))
    @test_throws RuntimeBindingTheoryError realize_term(i, pair)

    bad_atom = membership_formula(world.a_sym, ghost)
    for formula in (ImpliesFormula(bad_atom, BottomFormula()),
            OrFormula(BottomFormula(), bad_atom),
            AndFormula(BottomFormula(), bad_atom),
            forall_in(ghost) do x
                membership_formula(x, ghost)
            end,
            exists_in(ghost) do x
                membership_formula(x, ghost)
            end)
        @test_throws RuntimeBindingTheoryError observe(i, formula)
    end
    for quantifier in (forall_in(world.X_sym) do x
            membership_formula(x, ghost)
        end, exists_in(world.X_sym) do x
            membership_formula(x, ghost)
        end)
        @test_throws RuntimeBindingTheoryError observe(i, quantifier)
    end
    nested_ghost_map = FormalMapSymbol("ghost.map", world.X_sym,
        world.X_sym, world.Y_sym)
    nested_application = apply_term(nested_ghost_map, world.a_sym;
        context=FormationContext(membership_formula(world.a_sym, world.X_sym)))
    @test_throws RuntimeBindingTheoryError observe(i,
        ImpliesFormula(membership_formula(nested_application,
            world.Y_sym), BottomFormula()))

    valid_implication = ImpliesFormula(world.p, world.p)
    unbound = RuntimeInterpretation(world.theory)
    result = observe(unbound, valid_implication)
    @test is_unknown(judgment(result))
    @test observation_operation(result) === :unevaluated
    @test isempty(observation_bindings(result))
    for formula in (world.universal, exists_in(world.X_sym) do x
            membership_formula(x, world.X_sym)
        end)
        result = observe(unbound, formula)
        @test is_unknown(judgment(result))
        @test isempty(observation_bindings(result))
    end

    hidden_parameter = ImpliesFormula(
        membership_formula(ParameterTerm("missing", ObjectKind), world.X_sym),
        BottomFormula())
    @test_throws RuntimeEvaluationError observe(i, hidden_parameter)
    @test observation_operation(observe(i, hidden_parameter;
        parameters=(missing=1,))) === :unevaluated
    @test_throws RuntimeEvaluationError realize_term(i, _BridgeForeignTerm())
    @test_throws RuntimeEvaluationError observe(i, _BridgeForeignFormula())
    provider_first = AndFormula(
        membership_formula(RuntimeConstantTerm(1),
            RuntimeConstantTerm(_BridgeThrowingSet(), SetKind)), bad_atom)
    @test_throws RuntimeBindingTheoryError observe(i, provider_first)
end

@testset "Phase E bridge constructor sealing" begin
    world = _BRIDGE
    i = _bridge_good_interpretation()
    binding = runtime_binding(i, world.X_decl)
    observation = observe(i, world.p)
    support = interpret_theorem(i, world.T_decl)
    comparison = compare(support, observation)
    @test !applicable(RuntimeBinding, formal_ref(binding),
        binding_category(binding), runtime_handle(binding))
    @test !applicable(RuntimeInterpretation, world.theory, bindings(i), i.identity)
    @test !applicable(RuntimeObservation, world.p, judgment(observation), i,
        observation_bindings(observation), observation_operation(observation))
    @test !applicable(InterpretedFormalSupport, formal_ref(support),
        statement(support), formal_judgment(support), judgment(support),
        world.theory, i, support_bindings(support), support.formal_axioms,
        support.formal_admission_assumptions)
    @test !applicable(BridgeComparison, support, observation,
        comparison_status(comparison), comparison.detail)
    @test RuntimeHandle(1) isa RuntimeHandle
    @test !(:_BRIDGE_ARTIFACT_SEAL in names(SetSemantics))
end
