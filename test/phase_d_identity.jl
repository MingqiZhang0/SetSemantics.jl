struct _ForeignPhaseDDeclaration <: AbstractDeclaration end
struct _SessionLocalPhaseDDeclaration <: AbstractDeclaration end
SS.portability(::_SessionLocalPhaseDDeclaration) = SessionLocal
SS.is_portable(::_SessionLocalPhaseDDeclaration) = false

@testset "Phase D trust and semantic identity foundations" begin
    @test VerificationClass !== EvidenceBasis
    @test AdmissionChecked isa VerificationClass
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
    @test semantic_id(object_y) == semantic_id(branch_object)
    @test semantic_digest(object_y) == semantic_digest(branch_object)
    @test declaration_ref(object_y) == declaration_ref(branch_object)
    @test theory_digest(second) != theory_digest(other_branch)
    @test lookup(second, declaration_ref(object_x)) === object_x
    @test lookup(second, semantic_id(object_y)) === object_y
    @test lookup(second, "not-a-declaration") === nothing
    @test_throws UnknownDeclarationReferenceError lookup(second,
        DeclarationRef(semantic_id(object_x), SemanticDigest("b"^64)))
    @test_throws DuplicateSemanticKeyError declare_object(first, "example.object_x", "x₂")
    reused = extend(first, branch_object)
    @test lookup(reused, declaration_ref(branch_object)) === branch_object
    @test SS._validate_snapshot(reused)
    @test !hasfield(ObjectDeclaration, :parent_theory_digest)
    @test semantic_digest(only(theory_entries(other_branch)).admission) !=
        semantic_digest(last(theory_entries(reused)).admission)
    @test semantic_digest(only(theory_entries(other_branch))) !=
        semantic_digest(last(theory_entries(reused)))
    @test theory_digest(other_branch) != theory_digest(reused)
    @test declaration_ids(formal_symbol(object_x)) == (semantic_id(object_x),)
    @test (@inferred theory_digest(first)) isa SemanticDigest
    @test is_portable(first)
    @test portability(object_x) === Portable
    @test verification_class(object_x) === AdmissionChecked
    @test dependencies(object_x) == ()
    @test (@inferred verification_class(object_x)) === AdmissionChecked
    @test (@inferred portability(object_x)) === Portable
    @test (@inferred SS.foundation(first)) === foundation
    @test (@inferred dependencies(object_x)) == ()
    @test (@inferred declare_object(root, "example.inferred", "z")) isa
        Tuple{TheorySnapshot,ObjectDeclaration}
    @test_throws ArgumentError extend(root, _ForeignPhaseDDeclaration())
    @test_throws ArgumentError extend(root, _SessionLocalPhaseDDeclaration())

    ta, a_decl = declare_object(root, "branch.A", "A")
    tb, b_decl = declare_object(root, "branch.B", "B")
    tax, xa = declare_object(ta, "branch.X", "X")
    tbx, xb = declare_object(tb, "branch.X", "𝑋")
    @test semantic_id(xa) == semantic_id(xb)
    @test semantic_digest(xa) == semantic_digest(xb)
    @test declaration_ref(xa) == declaration_ref(xb)
    @test theory_digest(tax) != theory_digest(tbx)
    @test lookup(tax, declaration_ref(xb)) === xa
    @test_throws UnknownDeclarationReferenceError lookup(ta, declaration_ref(xb))

    direct, xd = declare_object(root, "chain.X", "X")
    chain = root
    for i in 1:7
        chain, _ = declare_object(chain, "chain.U$(i)", "U$(i)")
    end
    indirect, xi = declare_object(chain, "chain.X", "X")
    @test semantic_id(xd) == semantic_id(xi)
    @test semantic_digest(xd) == semantic_digest(xi)
    @test theory_digest(direct) != theory_digest(indirect)

    tab, b_after_a = declare_object(ta, "branch.B", "B")
    tba, a_after_b = declare_object(tb, "branch.A", "A")
    @test semantic_id(a_decl) == semantic_id(a_after_b)
    @test semantic_id(b_decl) == semantic_id(b_after_a)
    @test theory_digest(tab) != theory_digest(tba)

    a_ref, b_ref = declaration_ref(a_decl), declaration_ref(b_decl)
    id_a = SS._declaration_identity(foundation, "TestCategory", "D", "content", [a_ref])
    id_b = SS._declaration_identity(foundation, "TestCategory", "D", "content", [b_ref])
    @test id_a != id_b
    @test SS._declaration_semantic_digest(foundation, "TestCategory", "D", "content", [a_ref]) !=
        SS._declaration_semantic_digest(foundation, "TestCategory", "D", "content", [b_ref])
    @test SS._declaration_identity(foundation, "TestCategory", "D", "content", [a_ref, b_ref]) ==
        SS._declaration_identity(foundation, "TestCategory", "D", "content", [b_ref, a_ref])
    @test SS._declaration_identity(foundation, "TestCategory", "D", "content", [a_ref]) !=
        SS._declaration_identity(foundation, "TestCategory", "other", "content", [a_ref])
    @test SS._declaration_identity(foundation, "TestCategory", "D", "content", [a_ref]) !=
        SS._declaration_identity(foundation, "TestCategory", "D", "other content", [a_ref])
    @test SS._declaration_identity(foundation, "TestCategory", "D", "content", [a_ref]) !=
        SS._declaration_identity(foundation, "OtherCategory", "D", "content", [a_ref])
    @test_throws ArgumentError SS.ObjectDeclaration("forged", "f", "ss2:fake",
        semantic_digest(foundation), SemanticDigest("a"^64),
        SS._OBJECT_DECLARATION_SEAL)
    @test_throws MethodError SS.TheorySnapshot(foundation, root, object_x,
        SemanticDigest("a"^64), SS._THEORY_SNAPSHOT_SEAL)
    entry = only(theory_entries(first))
    @test entry.declaration === object_x
    @test verification_class(entry.admission) === AdmissionChecked
    @test semantic_digest(entry) != semantic_digest(object_x)
    @test_throws ArgumentError SS.TheoryEntry(object_x, entry.admission,
        SemanticDigest("a"^64), SS._THEORY_ENTRY_SEAL)
    @test entry.admission.declaration == declaration_ref(object_x)
    @test entry.admission.parent_theory_digest == theory_digest(root)
    @test_throws ArgumentError SS.TheorySnapshot(foundation, tb, entry,
        SS._theory_digest(foundation, theory_digest(tb), semantic_digest(entry)),
        SS._THEORY_SNAPSHOT_SEAL)
    @test_throws ArgumentError SS.AdmissionArtifact(declaration_ref(object_x),
        theory_digest(root), AdmissionChecked, SemanticDigest("a"^64),
        SemanticDigest("b"^64),
        SS._ADMISSION_ARTIFACT_SEAL)
    @test_throws ArgumentError SS.TheorySnapshot(foundation, root, entry,
        SemanticDigest("a"^64), SS._THEORY_SNAPSHOT_SEAL)
    @test_throws DuplicateSemanticKeyError declare_object(ta, "branch.A", "different")

    raw_map = formal_map("raw-map", X, D, Y)
    @test is_portable(raw_map)
    @test lookup(root, "raw-map") === nothing
    @test all(id -> lookup(root, id) === nothing, declaration_ids(raw_map))
end
