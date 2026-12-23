@testset "conservative definitions and research declarations" begin
    root = TheorySnapshot()
    first, object = declare_object(root, "research.object", "a")
    theory, definition = define_object(first, "research.alias", "alias", formal_symbol(object))
    @test definition_body(definition) == formal_symbol(object)
    @test formal_symbol(definition).kind === ObjectKind
    @test dependencies(definition) == (declaration_ref(object),)
    @test verification_class(definition) === DefinitionChecked
    @test verification_class(last(theory_entries(theory)).admission) === DefinitionChecked
    @test lookup(theory, declaration_ref(definition)) === definition
    @test SS._validate_snapshot(theory)

    renamed, renamed_definition = define_object(first, "research.alias", "other name",
        formal_symbol(object))
    @test semantic_id(definition) == semantic_id(renamed_definition)
    @test theory_digest(theory) == theory_digest(renamed)
    @test display_name(definition) != display_name(renamed_definition)
    @test_throws DuplicateSemanticKeyError define_object(theory, "research.alias", "again",
        formal_symbol(object))
    @test_throws ArgumentError define_object(first, "research.badkind", "S",
        DeclaredConstantTerm(semantic_id(object), SetKind))
    @test_throws ArgumentError define_object(first, "research.unknown", "x",
        DeclaredConstantTerm("missing", ObjectKind))
    @test_throws ArgumentError define_object(first, "research.self", "x",
        DeclaredConstantTerm("research.self", ObjectKind))
    @test_throws ArgumentError define_object(first, "research.runtime", "x",
        RuntimeConstantTerm(17))
    @test_throws ArgumentError define_object(first, "research.parameter", "x",
        ParameterTerm("p", ObjectKind))
    @test_throws ArgumentError define_object(first, "research.bound", "x",
        BoundVariableTerm(0, ObjectKind))

    proposition = implies_formula(BottomFormula(), BottomFormula())
    axiom_theory, axiom = declare_axiom(theory, "research.axiom", "A", proposition)
    conjecture_theory, conjecture = declare_conjecture(theory, "research.conjecture",
        "C", proposition)
    @test statement(axiom) == proposition
    @test statement(conjecture) == proposition
    @test verification_class(axiom) === Assumed
    @test verification_class(conjecture) === Unverified
    @test verification_class(last(theory_entries(axiom_theory))) === Assumed
    @test verification_class(last(theory_entries(conjecture_theory))) === Unverified
    @test SS._validate_snapshot(axiom_theory)
    @test SS._validate_snapshot(conjecture_theory)
    @test semantic_id(axiom) != semantic_id(conjecture)
    @test_throws UnknownDeclarationReferenceError lookup(axiom_theory,
        declaration_ref(conjecture))
    @test_throws ArgumentError declare_axiom(root, "research.free", "free",
        membership_formula(ParameterTerm("p", ObjectKind),
            DeclaredConstantTerm("unknown-set", SetKind)))
    reused_axiom = extend(first, axiom)
    @test lookup(reused_axiom, declaration_ref(axiom)) === axiom
    @test SS._validate_snapshot(reused_axiom)
    @test !hasfield(Definition, :parent_theory_digest)
    @test !hasfield(Axiom, :parent_theory_digest)
    @test !hasfield(Conjecture, :parent_theory_digest)
    sibling, sibling_object = declare_object(root, "research.sibling", "s")
    sibling_with_object = extend(sibling, object)
    sibling_with_definition = extend(sibling_with_object, definition)
    @test lookup(sibling_with_definition, declaration_ref(definition)) === definition
    @test declaration_ref(lookup(sibling_with_definition,
        declaration_ref(object))) == declaration_ref(object)
    @test semantic_digest(last(theory_entries(sibling_with_definition)).admission) !=
        semantic_digest(last(theory_entries(theory)).admission)
    @test semantic_digest(last(theory_entries(sibling_with_definition))) !=
        semantic_digest(last(theory_entries(theory)))
    @test theory_digest(sibling_with_definition) != theory_digest(theory)
    @test SS._validate_snapshot(sibling_with_definition)
end
