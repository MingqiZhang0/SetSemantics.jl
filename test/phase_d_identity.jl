struct _ForeignPhaseDDeclaration <: AbstractDeclaration end

@testset "Phase D trust and semantic identity foundations" begin
    @test VerificationClass !== EvidenceBasis
    @test KernelChecked isa VerificationClass
    @test DefinitionChecked isa VerificationClass
    @test Assumed isa VerificationClass
    @test Unverified isa VerificationClass

    foundation = SemanticSetCore()
    @test foundation_id(foundation) == "setsemantics.foundation.semantic-set-core.v1"
    @test foundation_label(foundation) == "Semantic Set Core"
    @test semantic_digest(foundation) == semantic_digest(SemanticSetCore())
    @test length(String(semantic_digest(foundation))) == 64
    @test occursin(r"^[0-9a-f]{64}$", String(semantic_digest(foundation)))

    symbol_a = SymbolDescriptor("core.real_numbers", "ℝ")
    symbol_b = SymbolDescriptor("core.real_numbers", "real numbers")
    symbol_c = SymbolDescriptor("core.complex_numbers", "ℝ")
    @test semantic_digest(symbol_a) == semantic_digest(symbol_b)
    @test semantic_digest(symbol_a) != semantic_digest(symbol_c)
    @test_throws ArgumentError SymbolDescriptor("", "unnamed")

    ref = DeclarationRef("decl-id", SemanticDigest("a"^64))
    @test ref.semantic_id == "decl-id"
    @test semantic_digest(ref) == SemanticDigest("a"^64)
    @test_throws ArgumentError SemanticDigest("A"^64)
    @test_throws ArgumentError SemanticDigest("f"^63)

    X = DeclaredConstantTerm("set-X", SetKind)
    D = DeclaredConstantTerm("domain-D", SetKind)
    Y = DeclaredConstantTerm("set-Y", SetKind)
    a = DeclaredConstantTerm("object-a", ObjectKind)
    f = formal_map("map-f", X, D, Y)
    app = apply_term(f, a; context=FormationContext(membership_formula(a, D)))
    nested = and_formula(subset_formula(D, X), membership_formula(app, Y))

    @test declaration_ids(nested) ==
        ("domain-D", "map-f", "object-a", "set-X", "set-Y")
    @test semantic_digest(nested) == semantic_digest(nested)
    @test (@inferred semantic_digest(nested)) isa SemanticDigest
    @test semantic_digest(nested) != semantic_digest(and_formula(
        subset_formula(D, X), membership_formula(app, X)))
    @test semantic_digest(canonicalize(forall_in(X) do x
        membership_formula(x, X)
    end)) == semantic_digest(canonicalize(forall_in(X; name=:renamed) do value
        membership_formula(value, X)
    end))

    L = DeclaredConstantTerm("left-endpoint", SetKind)
    R = DeclaredConstantTerm("right-endpoint", SetKind)
    lx = DeclaredConstantTerm("left-object", ObjectKind)
    ry = DeclaredConstantTerm("right-object", ObjectKind)
    relation = formal_relation("raw-relation", L, R)
    relation_atom = relation_formula(relation, lx, ry;
        formation_context=FormationContext(membership_formula(lx, L),
            membership_formula(ry, R)))
    @test declaration_ids(relation_atom) == ("left-endpoint", "left-object",
        "raw-relation", "right-endpoint", "right-object")

    product = product_set(L, R)
    pair = pair_term(product, lx, ry;
        context=FormationContext(membership_formula(lx, L), membership_formula(ry, R)))
    @test declaration_ids(pair) == ("left-endpoint", "left-object",
        "right-endpoint", "right-object")

    opaque = RuntimeConstantTerm(17)
    @test_throws ArgumentError semantic_digest(membership_formula(opaque, X))
    @test_throws ArgumentError declaration_ids(membership_formula(opaque, X))
    @test_throws ArgumentError semantic_digest(_ForeignFormalTerm(ObjectKind))

    root = TheorySnapshot()
    first, object_x = declare_object(root, "example.object_x", "x")
    renamed_first, renamed_x = declare_object(root, "example.object_x", "object x")
    second, object_y = declare_object(first, "example.object_y", "y")
    other_branch, branch_object = declare_object(root, "example.object_y", "y")

    @test SS._validate_snapshot(root)
    @test SS._validate_snapshot(first)
    @test SS._validate_snapshot(second)
    @test declarations(root) == ()
    @test length(declarations(first)) == 1
    @test length(declarations(second)) == 2
    @test theory_digest(root) != theory_digest(first)
    @test theory_digest(first) != theory_digest(second)
    @test semantic_id(object_x) == semantic_id(renamed_x)
    @test semantic_digest(object_x) == semantic_digest(renamed_x)
    @test theory_digest(first) == theory_digest(renamed_first)
    @test display_name(object_x) != display_name(renamed_x)
    @test semantic_id(object_y) != semantic_id(branch_object)
    @test theory_digest(second) != theory_digest(other_branch)
    @test lookup(second, declaration_ref(object_x)) === object_x
    @test lookup(second, semantic_id(object_y)) === object_y
    @test lookup(second, "not-a-declaration") === nothing
    @test_throws UnknownDeclarationReferenceError lookup(second,
        DeclarationRef(semantic_id(object_x), SemanticDigest("b"^64)))
    @test_throws DuplicateSemanticKeyError declare_object(first, "example.object_x", "x₂")
    @test_throws ArgumentError extend(first, branch_object)
    @test declaration_ids(formal_symbol(object_x)) == (semantic_id(object_x),)
    @test (@inferred theory_digest(first)) isa SemanticDigest
    @test is_portable(first)
    @test portability(object_x) === Portable
    @test verification_class(object_x) === Unverified
    @test dependencies(object_x) == ()
    @test (@inferred verification_class(object_x)) === Unverified
    @test (@inferred portability(object_x)) === Portable
    @test (@inferred SS.foundation(first)) === foundation
    @test (@inferred dependencies(object_x)) == ()
    @test (@inferred declare_object(root, "example.inferred", "z")) isa
        Tuple{TheorySnapshot,ObjectDeclaration}
    @test_throws ArgumentError extend(root, _ForeignPhaseDDeclaration())

    raw_map = formal_map("raw-map", X, D, Y)
    @test is_portable(raw_map)
    @test lookup(root, "raw-map") === nothing
    @test all(id -> lookup(root, id) === nothing, declaration_ids(raw_map))
end
