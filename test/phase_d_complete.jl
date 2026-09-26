using Test
using SetSemantics

struct _ForeignObligation <: SetSemantics.AbstractObligationEvidence end
struct _ForeignDeclaration <: AbstractDeclaration end
struct _ForeignProofNode <: SetSemantics._KernelProofNode end

function _assume_all(theory, candidate)
    return Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
end

function _find_bytes(haystack::Vector{UInt8}, needle::Vector{UInt8})
    for index in 1:(length(haystack) - length(needle) + 1)
        haystack[index:index + length(needle) - 1] == needle && return index
    end
    return nothing
end

function _prove_all_from_bottom(theory, candidate, bottom_axiom)
    return Tuple(begin
        proof = checked_proof(theory, formula,
            (TopLevelAxiomPremise(declaration_ref(bottom_axiom)),),
            ProofCertificate((HypothesisNode(1), FalseElimNode(1, formula)), 2))
        prove_obligation(theory, candidate, label, proof)
    end for (label, formula) in required_obligations(theory, candidate))
end

@testset "Phase D explicit IR and proof-node codec tags" begin
    set = DeclaredConstantTerm("codec.S", SetKind)
    object = DeclaredConstantTerm("codec.o", ObjectKind)
    parameter = ParameterTerm("codec.p", ObjectKind)
    member = MembershipFormula(object, set)
    map = FormalMapSymbol("codec.m", set, set, set, ObjectKind, ObjectKind)
    relation = FormalRelationSymbol("codec.r", set, set, ObjectKind, ObjectKind)
    product = ProductSetTerm(set, set)
    equality = SetSemantics._make_element_equality(set, object, object,
        member, member)
    relation_atom = SetSemantics._make_relation_formula(relation, object,
        object, member, member)
    universal = forall_in(set; name=:x) do x
        membership_formula(x, set)
    end
    existential = exists_in(set; name=:x) do x
        membership_formula(x, set)
    end
    nodes = (BoundVariableTerm(0, ObjectKind), parameter, object, map,
        relation, SetSemantics._make_map_application(map, object, member),
        SetSemantics._make_pair(product, object, object, member, member),
        product, BottomFormula(), member, SubsetFormula(set, set), equality,
        relation_atom, AndFormula(member, member), OrFormula(member, member),
        ImpliesFormula(member, member), universal, existential)
    for node in nodes
        io = IOBuffer()
        SetSemantics._wformal(io, node)
        bytes = take!(io)
        reader = SetSemantics._reader(bytes, ReplayLimits())
        restored = SetSemantics._rformal(reader)
        @test semantic_digest(restored) == semantic_digest(node)
        @test reader.position == length(bytes) + 1
    end

    bottom = BottomFormula()
    proof_nodes = (HypothesisNode(1), AndIntroNode(1, 2),
        AndElimLeftNode(1), AndElimRightNode(1),
        OrIntroLeftNode(1, bottom), OrIntroRightNode(bottom, 1),
        OrElimNode(1, 2, 3), ImplicationIntroNode(bottom, 1),
        ImplicationElimNode(1, 2), FalseElimNode(1, bottom),
        ForAllIntroNode(bottom, parameter, 1), ForAllElimNode(1, object),
        ExistsIntroNode(bottom, object, 1), ExistsElimNode(1, parameter, 2))
    for node in proof_nodes
        io = IOBuffer()
        SetSemantics._wproofnode(io, node)
        bytes = take!(io)
        restored = SetSemantics._rproofnode(SetSemantics._reader(bytes,
            ReplayLimits()))
        io2 = IOBuffer()
        SetSemantics._wproofnode(io2, restored)
        @test take!(io2) == bytes
    end
end

@testset "Phase D mathematical admission, proofs, provenance, and replay" begin
    root = TheorySnapshot()
    set_candidate_a = set_candidate(root, "S", "Set S", ObjectKind)
    @test element_kind(set_candidate_a) === ObjectKind
    @test length(required_obligations(set_candidate_a)) == 3
    @test_throws ArgumentError admit_mathematical(root, set_candidate_a, ())
    set_evidence = _assume_all(root, set_candidate_a)
    @test_throws ArgumentError admit_mathematical(root, set_candidate_a,
        (set_evidence[1], set_evidence[1], set_evidence[3]))
    @test_throws ArgumentError admit_mathematical(root, set_candidate_a,
        (set_evidence[1], set_evidence[2], _ForeignObligation()))
    @test_throws ArgumentError extend(root, _ForeignDeclaration())
    @test_throws ArgumentError ProofCertificate((_ForeignProofNode(),), 1)
    set_theory, set_decl = admit_mathematical(root, set_candidate_a, set_evidence)
    @test portability(set_theory) === Portable
    @test length(admission_assumption_refs(set_theory, set_decl)) == 3

    unrelated, _ = declare_object(root, "unrelated", "Unrelated")
    set_candidate_b = set_candidate(unrelated, "S", "Renamed S", ObjectKind)
    alternate, alternate_set = admit_mathematical(unrelated, set_candidate_b,
        _assume_all(unrelated, set_candidate_b))
    @test declaration_ref(set_decl) == declaration_ref(alternate_set)
    @test theory_digest(set_theory) != theory_digest(alternate)
    @test theory_entries(set_theory)[1].admission.digest !=
        theory_entries(alternate)[2].admission.digest
    @test_throws UnknownDeclarationReferenceError lookup(root, declaration_ref(set_decl))

    bottom_parent, bottom_axiom = declare_axiom(root, "bottom", "Bottom",
        BottomFormula())
    @test consistency_status(bottom_parent) === KnownInconsistent
    proven_set_candidate = set_candidate(bottom_parent, "S", "Proven S", ObjectKind)
    proven_set_theory, proven_set = admit_mathematical(bottom_parent,
        proven_set_candidate, _prove_all_from_bottom(bottom_parent,
            proven_set_candidate, bottom_axiom))
    @test declaration_ref(proven_set) == declaration_ref(set_decl)
    @test theory_entries(proven_set_theory)[2].admission.evidence_digest !=
        theory_entries(set_theory)[1].admission.evidence_digest
    @test isempty(admission_assumption_dependencies(proven_set_theory, proven_set))
    @test declaration_ref(bottom_axiom) in axiom_dependencies(proven_set_theory,
        proven_set)
    set_kind_candidate = set_candidate(root, "Sets", "Sets", SetKind)
    set_kind_theory, set_kind_decl = admit_mathematical(root, set_kind_candidate,
        _assume_all(root, set_kind_candidate))
    @test element_kind(set_kind_decl) === SetKind
    @test theory_digest(replay_bundle(encode_bundle(TheoryBundle(set_kind_theory))).theory) ==
        theory_digest(set_kind_theory)

    assumed_map_candidate = map_candidate(set_theory, "comparison_map",
        "Comparison map", set_decl, set_decl, set_decl)
    assumed_map_theory, assumed_map = admit_mathematical(set_theory,
        assumed_map_candidate, _assume_all(set_theory, assumed_map_candidate))
    bottom_map_parent, bottom_map_axiom = declare_axiom(set_theory,
        "map_bottom", "Bottom for map", BottomFormula())
    proven_map_candidate = map_candidate(bottom_map_parent, "comparison_map",
        "Proven comparison map", set_decl, set_decl, set_decl)
    proven_map_theory, proven_map = admit_mathematical(bottom_map_parent,
        proven_map_candidate, _prove_all_from_bottom(bottom_map_parent,
            proven_map_candidate, bottom_map_axiom))
    @test declaration_ref(assumed_map) == declaration_ref(proven_map)
    @test theory_entries(assumed_map_theory)[2].admission.evidence_digest !=
        theory_entries(proven_map_theory)[3].admission.evidence_digest

    assumed_relation_candidate = relation_candidate(set_theory,
        "comparison_relation", "Comparison relation", set_decl, set_decl)
    assumed_relation_theory, assumed_relation = admit_mathematical(set_theory,
        assumed_relation_candidate, _assume_all(set_theory,
            assumed_relation_candidate))
    bottom_relation_parent, bottom_relation_axiom = declare_axiom(set_theory,
        "relation_bottom", "Bottom for relation", BottomFormula())
    proven_relation_candidate = relation_candidate(bottom_relation_parent,
        "comparison_relation", "Proven comparison relation", set_decl, set_decl)
    proven_relation_theory, proven_relation = admit_mathematical(
        bottom_relation_parent, proven_relation_candidate,
        _prove_all_from_bottom(bottom_relation_parent, proven_relation_candidate,
            bottom_relation_axiom))
    @test declaration_ref(assumed_relation) == declaration_ref(proven_relation)
    @test theory_entries(assumed_relation_theory)[2].admission.evidence_digest !=
        theory_entries(proven_relation_theory)[3].admission.evidence_digest

    t, object = declare_object(set_theory, "o", "Object o")
    p = membership_formula(formal_symbol(object), formal_symbol(set_decl))
    t, definition = define_object(t, "o_copy", "Object copy", formal_symbol(object))
    @test definition_body(definition) == formal_symbol(object)
    t, axiom = declare_axiom(t, "A", "Axiom A", p)
    @test consistency_status(t) === NoKnownContradiction

    map_candidate_a = map_candidate(t, "f", "Map f", set_decl, set_decl, set_decl)
    map_obligations = required_obligations(t, map_candidate_a)
    @test length(map_obligations) == 2
    @test_throws ArgumentError admit_mathematical(t, map_candidate_a, ())
    inclusion_axiom_theory, inclusion_axiom = declare_axiom(t, "inc", "Inclusion",
        map_obligations[1][2])
    map_candidate_a = map_candidate(inclusion_axiom_theory, "f", "Map f",
        set_decl, set_decl, set_decl)
    inclusion_proof = checked_proof(inclusion_axiom_theory,
        required_obligations(inclusion_axiom_theory, map_candidate_a)[1][2],
        (TopLevelAxiomPremise(declaration_ref(inclusion_axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    proven_inclusion = prove_obligation(inclusion_axiom_theory,
        map_candidate_a, "map.domain_inclusion", inclusion_proof)
    assumed_respectfulness = assume_obligation(inclusion_axiom_theory,
        map_candidate_a, "map.respectfulness")
    t, map_decl = admit_mathematical(inclusion_axiom_theory, map_candidate_a,
        (proven_inclusion, assumed_respectfulness))
    @test formal_symbol(map_decl) isa FormalMapSymbol
    @test declaration_ref(inclusion_axiom) in axiom_dependencies(t, map_decl)
    @test length(admission_assumption_dependencies(t, map_decl)) == 4
    @test proof_artifact_digest(inclusion_proof) in
        explain(t, map_decl).proven_obligation_proofs

    relation_candidate_a = relation_candidate(t, "R", "Relation R",
        set_decl, set_decl)
    @test length(required_obligations(t, relation_candidate_a)) == 1
    t, relation_decl = admit_mathematical(t, relation_candidate_a,
        _assume_all(t, relation_candidate_a))
    @test formal_symbol(relation_decl) isa FormalRelationSymbol
    map_value = apply_term(formal_symbol(map_decl), formal_symbol(object);
        context=FormationContext(p))
    t, map_definition = define_object(t, "map_value", "Map value", map_value)
    @test definition_body(map_definition) isa MapApplicationTerm
    mixed_atom = and_formula(and_formula(
        map_respectfulness_formula(formal_symbol(map_decl)),
        relation_respectfulness_formula(formal_symbol(relation_decl))),
        membership_formula(formal_symbol(map_definition), formal_symbol(set_decl)))
    t, mixed_axiom = declare_axiom(t, "mixed_axiom", "Mixed axiom", mixed_atom)
    mixed_proof = checked_proof(t, mixed_atom,
        (TopLevelAxiomPremise(declaration_ref(mixed_axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    t, mixed_theorem = declare_theorem(t, "mixed_theorem", "Mixed theorem",
        mixed_atom, mixed_proof)
    mixed_report = explain(t, mixed_theorem)
    @test declaration_ref(map_definition) in mixed_report.definitions
    @test declaration_ref(mixed_axiom) in mixed_report.axioms
    @test declaration_ref(inclusion_axiom) in mixed_report.axioms
    @test any(ref -> ref.label == "map.respectfulness",
        mixed_report.admission_assumptions)
    @test proof_artifact_digest(inclusion_proof) in
        mixed_report.proven_obligation_proofs

    theorem_proof = checked_proof(t, p,
        (TopLevelAxiomPremise(declaration_ref(axiom)),),
        ProofCertificate((HypothesisNode(1),), 1))
    theorem_branch, theorem = declare_theorem(t, "T", "Theorem T", p,
        theorem_proof)
    alternative_proof = checked_proof(t, p,
        (TopLevelAxiomPremise(declaration_ref(axiom)),),
        ProofCertificate((HypothesisNode(1), AndIntroNode(1, 1),
            AndElimLeftNode(2)), 3))
    alternate_branch, alternate_theorem = declare_theorem(t, "T",
        "Renamed theorem T", p, alternative_proof)
    @test declaration_ref(theorem) == declaration_ref(alternate_theorem)
    @test proof_artifact_digest(theorem_proof) != proof_artifact_digest(alternative_proof)
    @test theory_digest(theorem_branch) != theory_digest(alternate_branch)
    @test declaration_ref(axiom) in axiom_dependencies(theorem_branch, theorem)
    @test length(admission_assumption_dependencies(theorem_branch, theorem)) >= 3

    next_proof = checked_proof(theorem_branch, p,
        (TheoremPremise(declaration_ref(theorem)),),
        ProofCertificate((HypothesisNode(1),), 1))
    t2, theorem2 = declare_theorem(theorem_branch, "T2", "Theorem T2",
        p, next_proof)
    @test declaration_ref(axiom) in axiom_dependencies(t2, theorem2)
    @test declaration_ref(theorem) in theorem_dependencies(t2, theorem2)
    @test_throws ArgumentError checked_proof(t2, p,
        (TopLevelAxiomPremise(declaration_ref(theorem)),),
        ProofCertificate((HypothesisNode(1),), 1))
    conjecture_theory, conjecture = declare_conjecture(t2, "C", "Conjecture", p)
    @test_throws ArgumentError checked_proof(conjecture_theory, p,
        (TopLevelAxiomPremise(declaration_ref(conjecture)),),
        ProofCertificate((HypothesisNode(1),), 1))

    assumption_ref = only(filter(ref -> ref.label == "map.respectfulness",
        admission_assumption_refs(t2, map_decl)))
    respect_formula = required_obligations(t2, map_decl)[2][2]
    assumption_proof = checked_proof(t2, respect_formula,
        (AdmissionAssumptionPremise(assumption_ref),),
        ProofCertificate((HypothesisNode(1),), 1))
    t3, assumption_theorem = declare_theorem(t2, "RSP", "Respectfulness",
        respect_formula, assumption_proof)
    @test assumption_ref in admission_assumption_dependencies(t3,
        assumption_theorem)

    parameter = SchemaParameter("x", ObjectKind)
    atom = membership_formula(formal_symbol(parameter), formal_symbol(set_decl))
    schema_statement = implies_formula(atom, atom)
    schema_certificate = ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(atom, 1)), 2)
    t4, schema = declare_theorem_schema(t3, "identity_schema", "Identity schema",
        (parameter,), schema_statement, (), schema_certificate)
    t5, instance = instantiate_schema(t4, schema,
        ("x" => formal_symbol(object),), "identity_instance", "Identity instance")
    @test verification_class(instance) === KernelChecked
    @test_throws ArgumentError instantiate_schema(t4, schema,
        ("wrong" => formal_symbol(object),), "bad", "Bad")

    bundle_bytes = encode_bundle(TheoryBundle(t5))
    replayed = replay_bundle(bundle_bytes)
    @test theory_digest(replayed.theory) == theory_digest(t5)
    @test encode_bundle(replayed) == bundle_bytes
    @test_throws PortableArtifactParseError replay_bundle(UInt8[])
    @test_throws PortableArtifactVersionError replay_bundle(vcat(
        bundle_bytes[1:length(SetSemantics._PORTABLE_MAGIC)], UInt8[2],
        bundle_bytes[length(SetSemantics._PORTABLE_MAGIC)+2:end]))
    @test_throws PortableArtifactParseError replay_bundle(bundle_bytes[1:end-1])
    @test_throws PortableArtifactParseError replay_bundle(vcat(bundle_bytes, UInt8[0]))
    @test_throws PortableArtifactLimitError replay_bundle(bundle_bytes;
        limits=ReplayLimits(max_bytes=length(bundle_bytes)-1))
    @test_throws PortableArtifactLimitError replay_bundle(bundle_bytes;
        limits=ReplayLimits(max_string_bytes=1))
    @test_throws PortableArtifactLimitError replay_bundle(bundle_bytes;
        limits=ReplayLimits(max_nodes=1))
    @test_throws PortableArtifactLimitError replay_bundle(bundle_bytes;
        limits=ReplayLimits(max_declarations=1))
    bad_tag = copy(bundle_bytes)
    reader = SetSemantics._reader(bad_tag, ReplayLimits())
    reader.position += length(SetSemantics._PORTABLE_MAGIC) + 1
    SetSemantics._rstr(reader)
    SetSemantics._rdigest(reader)
    SetSemantics._rdigest(reader)
    SetSemantics._ru32(reader)
    bad_tag[reader.position] = 0xff
    @test_throws PortableArtifactParseError replay_bundle(bad_tag)
    bad_utf8 = copy(bundle_bytes)
    first_foundation_byte = length(SetSemantics._PORTABLE_MAGIC) + 1 + 4 + 1
    bad_utf8[first_foundation_byte] = 0xff
    @test_throws PortableArtifactParseError replay_bundle(bad_utf8)
    bad_digest = copy(bundle_bytes)
    digest_index = _find_bytes(bad_digest,
        collect(codeunits(string(semantic_digest(theorem)))))
    @test digest_index !== nothing
    bad_digest[digest_index] = bad_digest[digest_index] == UInt8('a') ?
        UInt8('b') : UInt8('a')
    @test_throws DigestMismatchError replay_bundle(bad_digest)
    @test_throws ArgumentError SetSemantics._wformal(IOBuffer(),
        RuntimeConstantTerm(1))
    @test_throws ArgumentError SetSemantics.AdmissionArtifact(
        declaration_ref(theorem), theory_digest(t), KernelChecked,
        semantic_digest(theorem), semantic_digest(theorem),
        SetSemantics._ADMISSION_ARTIFACT_SEAL)
    mutated = copy(bundle_bytes)
    index = _find_bytes(mutated, collect(codeunits(semantic_id(theorem))))
    @test index !== nothing
    mutated[index] = mutated[index] == UInt8('a') ? UInt8('b') : UInt8('a')
    @test_throws Exception replay_bundle(mutated)

    mktempdir() do directory
        artifact_path = joinpath(directory, "theory.bundle")
        write(artifact_path, bundle_bytes)
        depot = joinpath(directory, "depot")
        expected = string(theory_digest(t5))
        script = "using SetSemantics; result = replay_bundle(read(ARGS[1])); " *
            "string(theory_digest(result.theory)) == ARGS[2] || error(\"replay mismatch\")"
        command = `$(Base.julia_cmd()) --project=$(dirname(@__DIR__)) --startup-file=no -e $script $artifact_path $expected`
        isolated = addenv(command, "JULIA_DEPOT_PATH" => depot,
            "JULIA_PKG_PRECOMPILE_AUTO" => "0")
        @test success(isolated)
    end
end
