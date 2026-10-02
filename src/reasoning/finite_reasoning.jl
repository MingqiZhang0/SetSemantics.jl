"""A checked mathematical proposition together with its exact formal evidence."""
const _FiniteProofSource = Union{Axiom,Theorem,CheckedProofArtifact}

_finite_evidence_formula(evidence::Union{Axiom,Theorem}) = statement(evidence)
_finite_evidence_formula(evidence::CheckedProofArtifact) = evidence.target
_finite_evidence_theory(evidence::CheckedProofArtifact) =
    evidence.checking_theory_digest

function _finite_source_parent_proof(theory::TheorySnapshot, theorem::Theorem)
    resolved = lookup(theory, declaration_ref(theorem))
    resolved isa Theorem || throw(ArgumentError("finite evidence is not an admitted theorem"))
    _ir_equal(statement(resolved), statement(theorem)) || throw(ArgumentError(
        "theorem evidence has a different exact statement"))
    for entry in theory_entries(theory)
        if entry.declaration isa Theorem &&
                declaration_ref(entry.declaration) == declaration_ref(theorem)
            proof = entry.admission.evidence
            proof isa CheckedProofArtifact || throw(ArgumentError(
                "admitted theorem has no checked proof artifact"))
            proof.checking_theory_digest == entry.admission.parent_theory_digest ||
                throw(ArgumentError("theorem proof is bound to a different parent theory"))
            _ir_equal(proof.target, statement(theorem)) || throw(ArgumentError(
                "theorem proof has a different exact statement"))
            return proof
        end
    end
    throw(ArgumentError("theorem is absent from the exact theory snapshot"))
end

function _validate_finite_proof_source(theory::TheorySnapshot,
        evidence::_FiniteProofSource; require_closed::Bool=true)
    formula = _finite_evidence_formula(evidence)
    formula isa FormalFormula || throw(ArgumentError("finite evidence has no proposition"))
    is_portable(formula) || throw(ArgumentError("finite evidence is session-local"))
    require_closed && !is_closed(formula) && throw(ArgumentError(
        "finite evidence must prove a closed proposition"))
    if evidence isa Axiom || evidence isa Theorem
        resolved = lookup(theory, declaration_ref(evidence))
        typeof(resolved) === typeof(evidence) || throw(ArgumentError(
            "finite evidence declaration has the wrong exact type"))
        _ir_equal(_finite_evidence_formula(resolved), formula) || throw(ArgumentError(
            "finite evidence declaration has a different exact proposition"))
        if evidence isa Theorem
            _finite_source_parent_proof(theory, evidence)
        end
    else
        evidence.provisional_candidate === nothing || throw(ArgumentError(
            "provisional admission proofs are not finite reasoning evidence"))
        evidence.checking_theory_digest == theory_digest(theory) ||
            throw(ArgumentError("checked evidence belongs to a different exact theory"))
        evidence.foundation_digest == foundation(theory).digest ||
            throw(ArgumentError("checked evidence belongs to a different foundation"))
    end
    return formula
end

struct _FinitePresentationSeal end
const _FINITE_PRESENTATION_SEAL = _FinitePresentationSeal()

"""Proof-bearing description of an existing core domain or Phase-F subset."""
struct CertifiedFinitePresentation
    target_set::FormalTerm
    formation_ambient::FormalTerm
    element_kind::FormalKind
    enumerator::FormalTerm
    representatives::Tuple
    qualification_evidence::Tuple
    evidence::_FiniteProofSource
    theory::TheorySnapshot

    function CertifiedFinitePresentation(target_set::FormalTerm,
            formation_ambient::FormalTerm, element_kind::FormalKind,
            enumerator::FormalTerm, representatives::Tuple,
            qualification_evidence::Tuple, evidence::_FiniteProofSource,
            theory::TheorySnapshot, ::_FinitePresentationSeal)
        return new(target_set, formation_ambient, element_kind, enumerator,
            representatives, qualification_evidence, evidence, theory)
    end
end

function _finite_enumerator_data(enumerator::FormalTerm)
    if enumerator isa EmptySetTerm
        return enumerator.ambient, enumerator.element_kind, (), ()
    elseif enumerator isa SingletonSetTerm
        _check_scoped_term(enumerator.element, (enumerator.qualification,))
        return enumerator.ambient, enumerator.element_kind,
            (enumerator.element,), (enumerator.qualification,)
    elseif enumerator isa FiniteSetTerm
        # Enumerator hypotheses can qualify atomic representatives, but an
        # outer representative fact never substitutes for a strict leaf premise.
        for representative in enumerator.elements
            _check_scoped_term(representative, enumerator.qualifications)
        end
        return enumerator.ambient, enumerator.element_kind,
            enumerator.elements, enumerator.qualifications
    end
    throw(ArgumentError(
        "a finite enumerator must be EmptySetTerm, SingletonSetTerm, or FiniteSetTerm"))
end

function _finite_target_spec(target_set::FormalTerm; ambient=nothing,
        element_kind=nothing)
    _require_kind(target_set, SetKind, "finite presentation target")
    target_set isa PowerSetTerm && throw(ArgumentError(
        "PowerSet finite presentations are unsupported"))
    if target_set isa _BoundedSetTerm
        target_ambient = _require_formation_domain(_phase_f_ambient(target_set))
        target_kind = _phase_f_element_kind(target_set)
        ambient === nothing || _ir_equal(ambient, target_ambient) ||
            throw(ArgumentError("finite target has a different core formation ambient"))
        element_kind === nothing || element_kind === target_kind ||
            throw(ArgumentError("finite target has a different element kind"))
        return target_ambient, target_kind
    end
    _is_core_formation_domain(target_set) || throw(ArgumentError(
        "finite target must be a core formation domain or a Phase-F bounded subset"))
    ambient === nothing || _ir_equal(ambient, target_set) || throw(ArgumentError(
        "a core-domain presentation must use the target as its formation ambient"))
    element_kind === nothing || _require_term_kind(element_kind)
    return target_set, element_kind === nothing ? ObjectKind : element_kind
end

function _finite_truth_formula()
    bottom = BottomFormula()
    return ImpliesFormula(bottom, bottom)
end

function _finite_conjunction(formulas::Tuple)
    isempty(formulas) && return _finite_truth_formula()
    return foldl(AndFormula, formulas)
end

function _finite_disjunction(formulas::Tuple)
    isempty(formulas) && return BottomFormula()
    return foldl(OrFormula, formulas)
end

function _finite_member_formula(target::FormalTerm, ambient::FormalTerm,
        representative::FormalTerm, qualification::MembershipFormula;
        facts=(qualification,))
    return set_membership_formula(representative, target;
        context=FormationContext(facts))
end

"""Build the ordinary Formula IR proposition that the enumerator presents `target_set`."""
function finite_presentation_formula(target_set::FormalTerm,
        enumerator::FormalTerm; ambient=nothing, element_kind=nothing)
    target_ambient, target_kind = _finite_target_spec(target_set;
        ambient, element_kind)
    enum_ambient, enum_kind, representatives, qualifications =
        _finite_enumerator_data(enumerator)
    _ir_equal(enum_ambient, target_ambient) || throw(ArgumentError(
        "finite enumerator and target do not share the exact formation ambient"))
    enum_kind === target_kind || throw(ArgumentError(
        "finite enumerator and target have different element kinds"))

    soundness = Tuple(_finite_member_formula(target_set, target_ambient,
        representative, qualification; facts=qualifications) for (representative, qualification) in
        zip(representatives, qualifications))
    enumerator_context = FormationContext(qualifications)
    coverage = forall_in_set(target_set, target_ambient;
            element_kind=target_kind, context=enumerator_context) do element, context
        equalities = Tuple(element_equality_formula(target_ambient, element,
            representative; formation_context=FormationContext((context.facts...,
                qualification))) for (representative, qualification) in
            zip(representatives, qualifications))
        _finite_disjunction(equalities)
    end
    return AndFormula(_finite_conjunction(soundness), coverage)
end

struct _FiniteEvidenceSourceSeal end
const _FINITE_EVIDENCE_SOURCE_SEAL = _FiniteEvidenceSourceSeal()

"""A single exact proposition/evidence pair for finite reasoning lookups."""
struct FiniteAtomicEvidence
    proposition::FormalFormula
    evidence::_FiniteProofSource
    formation_evidence::Tuple

    function FiniteAtomicEvidence(proposition::FormalFormula,
            evidence::_FiniteProofSource, formation_evidence::Tuple,
            ::_FiniteEvidenceSourceSeal)
        _ir_equal(proposition, _finite_evidence_formula(evidence)) ||
            throw(ArgumentError("finite evidence proposition does not match its proof"))
        all(item -> item isa _FiniteProofSource, formation_evidence) ||
            throw(ArgumentError("atomic formation evidence must be checked formal evidence"))
        return new(proposition, evidence, formation_evidence)
    end
end

FiniteAtomicEvidence(evidence::_FiniteProofSource; formation_evidence::Tuple=()) =
    FiniteAtomicEvidence(_finite_evidence_formula(evidence), evidence,
        formation_evidence, _FINITE_EVIDENCE_SOURCE_SEAL)
FiniteAtomicEvidence(proposition::FormalFormula, evidence::_FiniteProofSource;
        formation_evidence::Tuple=()) = FiniteAtomicEvidence(proposition, evidence,
        formation_evidence, _FINITE_EVIDENCE_SOURCE_SEAL)

function _validate_finite_atomic_entry(theory::TheorySnapshot,
        entry::FiniteAtomicEvidence)
    _validate_finite_proof_source(theory, entry.evidence)
    for evidence in entry.formation_evidence
        evidence isa Union{Axiom,Theorem} || throw(ArgumentError(
            "atomic formation facts must be admitted axioms or theorems"))
        formula = _validate_finite_proof_source(theory, evidence)
        formula isa MembershipFormula || throw(ArgumentError(
            "atomic formation evidence must prove membership propositions"))
    end
    return nothing
end

function _qualification_evidence_formula(target_set, ambient, representative)
    return MembershipFormula(representative, ambient)
end

"""Validate and retain exact finite presentation evidence without changing Formal IR."""
function certify_finite_presentation(theory::TheorySnapshot,
        target_set::FormalTerm, enumerator::FormalTerm,
        evidence::_FiniteProofSource; ambient=nothing, element_kind=nothing,
        qualification_evidence::Tuple=())
    target_ambient, target_kind = _finite_target_spec(target_set;
        ambient, element_kind)
    enum_ambient, enum_kind, representatives, qualifications =
        _finite_enumerator_data(enumerator)
    _ir_equal(enum_ambient, target_ambient) || throw(ArgumentError(
        "finite enumerator and target do not share the exact formation ambient"))
    enum_kind === target_kind || throw(ArgumentError(
        "finite enumerator and target have different element kinds"))
    expected = finite_presentation_formula(target_set, enumerator;
        ambient=target_ambient, element_kind=target_kind)
    actual = _validate_finite_proof_source(theory, evidence)
    _ir_equal(actual, expected) || throw(ArgumentError(
        "presentation evidence proves a different exact finite-presentation proposition"))
    all(item -> item isa _FiniteProofSource, qualification_evidence) ||
        throw(ArgumentError("qualification evidence must be checked formal evidence"))
    qualifications_expected = Tuple(_qualification_evidence_formula(target_set,
        target_ambient, representative) for representative in representatives)
    for item in qualification_evidence
        formula = _validate_finite_proof_source(theory, item)
        any(expected_formula -> _ir_equal(formula, expected_formula),
            qualifications_expected) || throw(ArgumentError(
                "qualification evidence proves membership of no listed representative"))
    end
    structurally_qualified = all(pair ->
        SetSemantics._has_formation_fact(_derive_structural_formation(first(pair), qualifications),
            last(pair)), zip(representatives, qualifications))
    if !structurally_qualified
        for (representative, qualification) in zip(representatives, qualifications)
            SetSemantics._has_formation_fact(_derive_structural_formation(representative, qualifications),
                qualification) && continue
            expected_membership = _qualification_evidence_formula(target_set,
                target_ambient, representative)
            evidence_formula = _finite_evidence_formula(evidence)
            artifact_carries_membership = _ir_equal(evidence_formula,
                expected_membership) || _finite_contains_conjunct(
                evidence_formula, expected_membership)
            has_supplied_membership = any(item -> _ir_equal(
                _finite_evidence_formula(item), expected_membership),
                qualification_evidence)
            (artifact_carries_membership || has_supplied_membership) ||
                throw(ArgumentError("listed representative lacks exact ambient membership evidence"))
        end
    end
    return CertifiedFinitePresentation(target_set, target_ambient, target_kind,
        enumerator, representatives, qualification_evidence, evidence, theory,
        _FINITE_PRESENTATION_SEAL)
end

struct _FinitePredicateSchemaSeal end
const _FINITE_PREDICATE_SCHEMA_SEAL = _FinitePredicateSchemaSeal()

"""A canonical open predicate body; the original Julia builder is not retained."""
struct FinitePredicateSchema
    formation_ambient::FormalTerm
    element_kind::FormalKind
    body::FormalFormula

    function FinitePredicateSchema(formation_ambient::FormalTerm,
            element_kind::FormalKind, body::FormalFormula,
            ::_FinitePredicateSchemaSeal)
        _require_formation_domain(formation_ambient)
        _require_term_kind(element_kind)
        _check_bound_kinds(body, (element_kind,))
        return new(formation_ambient, element_kind, body)
    end
end

function finite_predicate_schema(body_builder::Function,
        formation_ambient::FormalTerm; element_kind::FormalKind=ObjectKind,
        name::Symbol=:x, context::FormationContext=FormationContext())
    quantified = forall_in(body_builder, formation_ambient;
        kind=element_kind, name, context)
    quantified isa ForAllInFormula || throw(ArgumentError(
        "predicate builder did not produce a canonical bounded body"))
    return FinitePredicateSchema(formation_ambient, element_kind,
        quantified.body, _FINITE_PREDICATE_SCHEMA_SEAL)
end

function _finite_schema_from_body(ambient::FormalTerm, kind::FormalKind,
        body::FormalFormula)
    return FinitePredicateSchema(ambient, kind, body,
        _FINITE_PREDICATE_SCHEMA_SEAL)
end

function _finite_validate_schema(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema)
    _ir_equal(presentation.formation_ambient, schema.formation_ambient) ||
        throw(ArgumentError("predicate schema uses a different formation ambient"))
    presentation.element_kind === schema.element_kind || throw(ArgumentError(
        "predicate schema has a different element kind"))
    return nothing
end

function finite_predicate_case_formula(schema::FinitePredicateSchema,
        representative::FormalTerm)
    formal_kind(representative) === schema.element_kind || throw(ArgumentError(
        "predicate representative has the wrong formal kind"))
    return substitute_bound(schema.body, representative)
end

finite_predicate_case_obligations(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema) = begin
    _finite_validate_schema(presentation, schema)
    Tuple(finite_predicate_case_formula(schema, representative)
        for representative in presentation.representatives)
end

function finite_predicate_respectfulness_formula(
        presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema)
    _finite_validate_schema(presentation, schema)
    ambient = presentation.formation_ambient
    target = presentation.target_set
    kind = presentation.element_kind
    enumerator_qualifications = _finite_enumerator_data(
        presentation.enumerator)[4]
    enumerator_context = FormationContext(enumerator_qualifications)
    return forall_in_set(target, ambient; element_kind=kind,
            context=enumerator_context) do left, left_context
        forall_in_set(target, ambient; element_kind=kind,
                context=left_context) do right, right_context
            equality = element_equality_formula(ambient, left, right;
                formation_context=right_context)
            # `schema.body` is already canonical with its element at index 0.
            # The callbacks here are surface variables, which cannot be inserted
            # into canonical Formula IR.  Under the two binders, the left and
            # right variables are indices 1 and 0 respectively.
            left_predicate = substitute_bound(schema.body,
                BoundVariableTerm(1, kind))
            right_predicate = substitute_bound(schema.body,
                BoundVariableTerm(0, kind))
            implies_formula(equality, iff_formula(left_predicate, right_predicate))
        end
    end
end

function _finite_quantified_formula(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema, universal::Bool)
    _finite_validate_schema(presentation, schema)
    # The body already has the binder represented by BoundVariableTerm(0).
    # Reuse it under the new binder instead of substituting a surface variable
    # into canonical IR.
    builder = (_, _) -> schema.body
    enumerator_context = FormationContext(
        _finite_enumerator_data(presentation.enumerator)[4])
    return universal ? forall_in_set(builder, presentation.target_set,
        presentation.formation_ambient; element_kind=presentation.element_kind,
        context=enumerator_context) :
        exists_in_set(builder, presentation.target_set,
            presentation.formation_ambient; element_kind=presentation.element_kind,
            context=enumerator_context)
end

struct _ProofBuilder
    premises::Vector{AbstractProofPremise}
    premise_formulas::Vector{FormalFormula}
    nodes::Vector{_KernelProofNode}
end
_ProofBuilder() = _ProofBuilder(AbstractProofPremise[], FormalFormula[],
    _KernelProofNode[])

function _clone_finite_proof_node(node::_KernelProofNode, offset::Int,
        premise_map::Vector{Int}, premise_base::Int,
        source_premise_count::Int, local_context_offset::Int,
        local_context_premise_base::Int)
    r(i) = offset + i
    if node isa HypothesisNode
        old = node.index
        if 1 <= old <= source_premise_count
            return HypothesisNode(premise_map[old])
        elseif old > source_premise_count
            return HypothesisNode(local_context_premise_base +
                local_context_offset + old - source_premise_count)
        end
        throw(ArgumentError("evidence certificate has an invalid hypothesis index"))
    elseif node isa AndIntroNode
        return AndIntroNode(r(node.left), r(node.right))
    elseif node isa AndElimLeftNode
        return AndElimLeftNode(r(node.child))
    elseif node isa AndElimRightNode
        return AndElimRightNode(r(node.child))
    elseif node isa OrIntroLeftNode
        return OrIntroLeftNode(r(node.child), node.right)
    elseif node isa OrIntroRightNode
        return OrIntroRightNode(node.left, r(node.child))
    elseif node isa OrElimNode
        return OrElimNode(r(node.disjunction), r(node.left_case), r(node.right_case))
    elseif node isa ImplicationIntroNode
        return ImplicationIntroNode(node.antecedent, r(node.child))
    elseif node isa ImplicationElimNode
        return ImplicationElimNode(r(node.implication), r(node.argument))
    elseif node isa FalseElimNode
        return FalseElimNode(r(node.child), node.target)
    elseif node isa ForAllIntroNode
        return ForAllIntroNode(node.target, node.eigenvariable, r(node.child))
    elseif node isa ForAllElimNode
        return ForAllElimNode(r(node.child), node.argument)
    elseif node isa ExistsIntroNode
        return ExistsIntroNode(node.target, node.witness, r(node.child))
    elseif node isa ExistsElimNode
        return ExistsElimNode(r(node.existential), node.eigenvariable, r(node.branch))
    end
    throw(ArgumentError("unknown checked proof node in finite evidence"))
end

function _import_finite_artifact!(builder::_ProofBuilder,
        theory::TheorySnapshot, artifact::CheckedProofArtifact;
        exact_context::Bool=true, local_context_offset::Int=0,
        context_premise_count::Union{Nothing,Int}=nothing)
    artifact.provisional_candidate === nothing || throw(ArgumentError(
        "provisional proof artifacts cannot be used as finite evidence"))
    if exact_context
        artifact.checking_theory_digest == theory_digest(theory) ||
            throw(ArgumentError("checked artifact belongs to a different exact theory"))
    else
        artifact.checking_theory_digest == artifact.checking_theory.digest ||
            throw(ArgumentError("theorem proof artifact has an invalid checking theory"))
    end
    artifact.foundation_digest == foundation(theory).digest || throw(ArgumentError(
        "checked artifact has a different foundation"))
    for premise in artifact.premises
        formula = _resolve_proof_premise(theory, premise)
        push!(builder.premises, premise)
        push!(builder.premise_formulas, formula)
    end
    premise_map = collect(length(builder.premises) - length(artifact.premises) + 1:
        length(builder.premises))
    isempty(artifact.premises) && empty!(premise_map)
    offset = length(builder.nodes)
    for node in artifact.certificate.nodes
        push!(builder.nodes, _clone_finite_proof_node(node, offset, premise_map,
            length(builder.premises) - length(artifact.premises),
            length(artifact.premises), local_context_offset,
            something(context_premise_count, length(builder.premises))))
    end
    return offset + artifact.certificate.root
end

function _import_finite_source!(builder::_ProofBuilder,
        theory::TheorySnapshot, evidence::_FiniteProofSource;
        local_context_offset::Int=0,
        context_premise_count::Union{Nothing,Int}=nothing)
    formula = _validate_finite_proof_source(theory, evidence)
    if evidence isa CheckedProofArtifact
        return _import_finite_artifact!(builder, theory, evidence;
            local_context_offset, context_premise_count)
    elseif evidence isa Theorem
        premise = TheoremPremise(declaration_ref(evidence))
        push!(builder.premises, premise)
        push!(builder.premise_formulas, formula)
        push!(builder.nodes, HypothesisNode(length(builder.premises)))
        return length(builder.nodes)
    end
    premise = TopLevelAxiomPremise(declaration_ref(evidence))
    push!(builder.premises, premise)
    push!(builder.premise_formulas, formula)
    push!(builder.nodes, HypothesisNode(length(builder.premises)))
    return length(builder.nodes)
end

_finite_source_premise_count(source::CheckedProofArtifact) =
    length(source.premises)
_finite_source_premise_count(::_FiniteProofSource) = 1

function _finite_add_context_source!(builder::_ProofBuilder,
        theory::TheorySnapshot, evidence::_FiniteProofSource)
    _validate_finite_proof_source(theory, evidence)
    if evidence isa CheckedProofArtifact
        for premise in evidence.premises
            push!(builder.premises, premise)
            push!(builder.premise_formulas,
                _resolve_proof_premise(theory, premise))
        end
    elseif evidence isa Theorem
        push!(builder.premises, TheoremPremise(declaration_ref(evidence)))
        push!(builder.premise_formulas, _finite_evidence_formula(evidence))
    else
        push!(builder.premises, TopLevelAxiomPremise(declaration_ref(evidence)))
        push!(builder.premise_formulas, _finite_evidence_formula(evidence))
    end
    return nothing
end

_finite_emit!(builder::_ProofBuilder, node::_KernelProofNode) =
    (push!(builder.nodes, node); length(builder.nodes))

function _finite_finish(builder::_ProofBuilder, theory::TheorySnapshot,
        target::FormalFormula, root::Int)
    certificate = ProofCertificate(Tuple(builder.nodes), root)
    return checked_proof(theory, target, Tuple(builder.premises), certificate)
end

function _finite_presentation_sources!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation)
    qualification_roots = Int[]
    for evidence in presentation.qualification_evidence
        _finite_add_context_source!(builder, presentation.theory, evidence)
    end
    presentation_root = _import_finite_source!(builder,
        presentation.theory, presentation.evidence)
    return qualification_roots, presentation_root
end

function _finite_ambient_membership_root!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, qualification_roots::Vector{Int},
        presentation_root::Int, index::Int, target_membership_root::Int)
    representative = presentation.representatives[index]
    required = MembershipFormula(representative, presentation.formation_ambient)
    if _ir_equal(presentation.target_set, presentation.formation_ambient)
        return target_membership_root
    end
    for evidence in presentation.qualification_evidence
        _ir_equal(_finite_evidence_formula(evidence), required) &&
            return _import_finite_source!(builder, presentation.theory, evidence)
    end
    throw(ArgumentError("finite reasoning needs checked ambient membership evidence for each representative"))
end

function _finite_forall_elim_with_membership!(builder::_ProofBuilder,
        quantifier_root::Int, domain::FormalTerm, argument::FormalTerm,
        membership_root::Int; existing_context_count::Int=0)
    membership = MembershipFormula(argument, domain)
    elimination = _finite_emit!(builder, ForAllElimNode(quantifier_root,
        argument))
    implication = _finite_emit!(builder, ImplicationIntroNode(membership,
        elimination))
    return _finite_emit!(builder, ImplicationElimNode(implication,
        membership_root))
end

function _finite_exists_intro_with_membership!(builder::_ProofBuilder,
        target::ExistsInFormula, witness::FormalTerm, body_root::Int,
        domain::FormalTerm, membership_root::Int)
    membership = MembershipFormula(witness, domain)
    introduction = _finite_emit!(builder, ExistsIntroNode(target, witness,
        body_root))
    implication = _finite_emit!(builder, ImplicationIntroNode(membership,
        introduction))
    return _finite_emit!(builder, ImplicationElimNode(implication,
        membership_root))
end

function _finite_extract_conjunct!(builder::_ProofBuilder, root::Int,
        formula::FormalFormula, target::FormalFormula)
    _ir_equal(formula, target) && return root
    formula isa AndFormula || throw(ArgumentError(
        "requested proposition is not a conjunct of the finite evidence"))
    if _finite_contains_conjunct(formula.left, target)
        next = _finite_emit!(builder, AndElimLeftNode(root))
        return _finite_extract_conjunct!(builder, next, formula.left, target)
    elseif _finite_contains_conjunct(formula.right, target)
        next = _finite_emit!(builder, AndElimRightNode(root))
        return _finite_extract_conjunct!(builder, next, formula.right, target)
    end
    throw(ArgumentError("requested proposition is not a conjunct of the finite evidence"))
end

function _finite_contains_conjunct(formula::FormalFormula, target::FormalFormula)
    _ir_equal(formula, target) && return true
    return formula isa AndFormula &&
        (_finite_contains_conjunct(formula.left, target) ||
            _finite_contains_conjunct(formula.right, target))
end

function _finite_member_from_presentation!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, presentation_root::Int,
        index::Int)
    1 <= index <= length(presentation.representatives) || throw(BoundsError(
        presentation.representatives, index))
    proposition = finite_presentation_formula(presentation.target_set,
        presentation.enumerator; ambient=presentation.formation_ambient,
        element_kind=presentation.element_kind)
    proposition isa AndFormula || throw(ArgumentError(
        "finite presentation formula has no soundness conjunct"))
    (enum_ambient, _, _, qualifications) =
        _finite_enumerator_data(presentation.enumerator)
    member = _finite_member_formula(presentation.target_set, enum_ambient,
        presentation.representatives[index], qualifications[index]; facts=qualifications)
    soundness_root = _finite_emit!(builder, AndElimLeftNode(presentation_root))
    return _finite_extract_conjunct!(builder, soundness_root,
        proposition.left, member)
end

function _finite_coverage_from_presentation!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, presentation_root::Int)
    proposition = finite_presentation_formula(presentation.target_set,
        presentation.enumerator; ambient=presentation.formation_ambient,
        element_kind=presentation.element_kind)
    proposition isa AndFormula || throw(ArgumentError(
        "finite presentation formula has no coverage conjunct"))
    return _finite_emit!(builder, AndElimRightNode(presentation_root))
end

function _finite_find_representative(presentation::CertifiedFinitePresentation,
        representative::FormalTerm)
    formal_kind(representative) === presentation.element_kind ||
        throw(ArgumentError("finite witness has the wrong formal kind"))
    for (index, candidate) in enumerate(presentation.representatives)
        _ir_equal(candidate, representative) && return index
    end
    throw(ArgumentError("finite witness is not a listed representative"))
end

"""Compile one proved finite case into an ordinary bounded existential proof."""
function finite_compile_exists(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema, representative::FormalTerm,
        case_evidence::_FiniteProofSource)
    _finite_validate_schema(presentation, schema)
    index = _finite_find_representative(presentation, representative)
    expected_case = finite_predicate_case_formula(schema, representative)
    _ir_equal(_validate_finite_proof_source(presentation.theory, case_evidence),
        expected_case) || throw(ArgumentError("existential case evidence has a different exact target"))
    target = _finite_quantified_formula(presentation, schema, false)
    builder = _ProofBuilder()
    qualification_roots, presentation_root = _finite_presentation_sources!(builder,
        presentation)
    member_root = _finite_member_from_presentation!(builder, presentation,
        presentation_root, index)
    ambient_membership_root = _finite_ambient_membership_root!(builder,
        presentation, qualification_roots, presentation_root, index, member_root)
    case_root = _import_finite_source!(builder, presentation.theory, case_evidence)
    instance = instantiate_bound(target, representative)
    if presentation.target_set isa _BoundedSetTerm
        _ir_equal(instance, AndFormula(_finite_member_formula(
            presentation.target_set, presentation.formation_ambient,
            representative, _finite_enumerator_data(presentation.enumerator)[4][index];
            facts=_finite_enumerator_data(presentation.enumerator)[4]),
            expected_case)) || throw(ArgumentError(
                "existential body does not match the certified finite case"))
        body_root = _finite_emit!(builder, AndIntroNode(member_root, case_root))
    else
        _ir_equal(instance, expected_case) || throw(ArgumentError(
            "existential body does not match the certified finite case"))
        body_root = case_root
    end
    target isa ExistsInFormula || throw(ArgumentError(
        "finite existential compiler built a non-existential target"))
    root = _finite_exists_intro_with_membership!(builder, target, representative,
        body_root, presentation.formation_ambient, ambient_membership_root)
    return _finite_finish(builder, presentation.theory, target, root)
end

"""Compile one checked negative case into a proof refuting a bounded universal."""
function finite_compile_forall_refutation(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema, representative::FormalTerm,
        negative_case_evidence::_FiniteProofSource)
    _finite_validate_schema(presentation, schema)
    index = _finite_find_representative(presentation, representative)
    expected_case = not_formula(finite_predicate_case_formula(schema, representative))
    _ir_equal(_validate_finite_proof_source(presentation.theory,
        negative_case_evidence), expected_case) || throw(ArgumentError(
            "universal counterexample evidence has a different exact target"))
    target = _finite_quantified_formula(presentation, schema, true)
    refutation = not_formula(target)
    builder = _ProofBuilder()
    qualification_roots, presentation_root = _finite_presentation_sources!(builder,
        presentation)
    member_root = _finite_member_from_presentation!(builder, presentation,
        presentation_root, index)
    ambient_membership_root = _finite_ambient_membership_root!(builder,
        presentation, qualification_roots, presentation_root, index, member_root)
    context_premise_count = length(builder.premises) +
        _finite_source_premise_count(negative_case_evidence)
    case_root = _import_finite_source!(builder, presentation.theory,
        negative_case_evidence; local_context_offset=1, context_premise_count)
    base_count = length(builder.premises)
    universal_hypothesis = _finite_emit!(builder, HypothesisNode(base_count + 1))
    instance = _finite_forall_elim_with_membership!(builder,
        universal_hypothesis, presentation.formation_ambient, representative,
        ambient_membership_root)
    if presentation.target_set isa _BoundedSetTerm
        member_application = _finite_emit!(builder, ImplicationElimNode(
            instance, member_root))
        bottom = _finite_emit!(builder, ImplicationElimNode(case_root,
            member_application))
    else
        bottom = _finite_emit!(builder, ImplicationElimNode(case_root, instance))
    end
    root = _finite_emit!(builder, ImplicationIntroNode(target, bottom))
    return _finite_finish(builder, presentation.theory, refutation, root)
end

function _finite_eigenvariable(builder::_ProofBuilder, target::FormalFormula,
        role::Symbol)
    used = Set{String}()
    for formula in builder.premise_formulas
        for variable in free_variables(formula)
            variable isa ParameterTerm && push!(used, variable.semantic_id)
        end
    end
    for node in builder.nodes
        for field_index in 1:fieldcount(typeof(node))
            value = getfield(node, field_index)
            if value isa ParameterTerm
                push!(used, value.semantic_id)
            elseif value isa Union{FormalTerm,FormalFormula}
                for variable in free_variables(value)
                    variable isa ParameterTerm &&
                        push!(used, variable.semantic_id)
                end
            end
        end
    end
    for serial in 1:100_000
        id = "SetSemantics/finite/H/$(role)/$(serial)"
        id in used || return ParameterTerm(id, target.binder_kind)
    end
    throw(ArgumentError("could not allocate a fresh finite-reasoning eigenparameter"))
end

function _finite_validate_case_sources(theory::TheorySnapshot,
        schema::FinitePredicateSchema, presentation::CertifiedFinitePresentation,
        case_evidence::Tuple, negative::Bool)
    length(case_evidence) == length(presentation.representatives) ||
        throw(ArgumentError("one exact case proof is required for each listed representative"))
    formulas = FormalFormula[]
    for (source, representative) in zip(case_evidence,
            presentation.representatives)
        source isa _FiniteProofSource || throw(ArgumentError(
            "case evidence must be checked formal evidence"))
        case_formula = finite_predicate_case_formula(schema, representative)
        expected = negative ? not_formula(case_formula) : case_formula
        actual = _validate_finite_proof_source(theory, source)
        _ir_equal(actual, expected) || throw(ArgumentError(
            "finite case evidence does not prove the exact requested case"))
        push!(formulas, expected)
    end
    return Tuple(formulas)
end

function _finite_case_soundness_roots!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, presentation_root::Int)
    return Tuple(_finite_member_from_presentation!(builder, presentation,
        presentation_root, i) for i in eachindex(presentation.representatives))
end

function _finite_disjunction_branch_depth(case_count::Int, index::Int)
    case_count > 0 && 1 <= index <= case_count || throw(BoundsError())
    case_count == 1 && return 0
    index == case_count && return 1
    return 1 + _finite_disjunction_branch_depth(case_count - 1, index)
end

function _finite_coverage_equalities(presentation::CertifiedFinitePresentation,
        eigen::FormalTerm)
    qualifications = _finite_enumerator_data(presentation.enumerator)[4]
    left_qualification = MembershipFormula(eigen,
        presentation.formation_ambient)
    return Tuple(element_equality_formula(presentation.formation_ambient,
        eigen, representative; formation_context=FormationContext((
            left_qualification, qualifications...))) for
        (representative, qualification) in zip(presentation.representatives,
            qualifications))
end

function _finite_respectfulness_root!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, schema::FinitePredicateSchema,
        evidence::_FiniteProofSource)
    expected = finite_predicate_respectfulness_formula(presentation, schema)
    actual = _validate_finite_proof_source(presentation.theory, evidence)
    _ir_equal(actual, expected) || throw(ArgumentError(
        "respectfulness evidence proves a different exact predicate obligation"))
    return _import_finite_source!(builder, presentation.theory, evidence)
end

function _finite_apply_respectfulness!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, schema::FinitePredicateSchema,
        respectfulness_root::Int, eigen::ParameterTerm, representative::FormalTerm,
        representative_membership_root::Int, equality_root::Int;
        eigen_membership_formula::Union{Nothing,FormalFormula}=nothing,
        eigen_membership_index::Int=0, eigen_guard_root::Union{Nothing,Int}=nothing,
        eigen_guard_formula::Union{Nothing,FormalFormula}=nothing,
        representative_ambient_root::Union{Nothing,Int}=nothing,
        existing_context_count::Int=0,
        direction::Symbol=:right_to_left)
    result = _finite_emit!(builder, ForAllElimNode(respectfulness_root, eigen))
    if presentation.target_set isa _BoundedSetTerm
        eigen_guard_root === nothing && throw(ArgumentError(
            "bounded-set respectfulness needs the bound element's membership proof"))
        result = _finite_emit!(builder, ImplicationElimNode(result,
            eigen_guard_root))
    end
    representative_ambient_root === nothing && throw(ArgumentError(
        "predicate respectfulness needs checked ambient membership for the listed representative"))
    result = _finite_forall_elim_with_membership!(builder, result,
        presentation.formation_ambient, representative,
        representative_ambient_root; existing_context_count)
    if presentation.target_set isa _BoundedSetTerm
        result = _finite_emit!(builder, ImplicationElimNode(result,
            representative_membership_root))
    end
    result = _finite_emit!(builder, ImplicationElimNode(result, equality_root))
    iff_root = result
    return direction === :right_to_left ?
        _finite_emit!(builder, AndElimRightNode(iff_root)) :
        _finite_emit!(builder, AndElimLeftNode(iff_root))
end

function _finite_case_branch_forall!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, schema::FinitePredicateSchema,
        disjunction::FormalFormula, representative_formulas::Tuple,
        representative_case_roots::Tuple, coverage_equalities::Tuple,
        representative_member_roots::Tuple,
        representative_ambient_roots::Tuple, respectfulness_root::Int,
        eigen::ParameterTerm, case_depth::Int, ambient_context_size::Int,
        disjunction_root::Int)
    if disjunction isa OrFormula
        left_assumption = _finite_emit!(builder, HypothesisNode(
            ambient_context_size + 1))
        left = _finite_case_branch_forall!(builder, presentation, schema,
            disjunction.left, representative_formulas, representative_case_roots,
            coverage_equalities, representative_member_roots,
            representative_ambient_roots,
            respectfulness_root, eigen, case_depth + 1,
            ambient_context_size + 1, left_assumption)
        right_assumption = _finite_emit!(builder, HypothesisNode(
            ambient_context_size + 1))
        right = _finite_case_branch_forall!(builder, presentation, schema,
            disjunction.right, representative_formulas, representative_case_roots,
            coverage_equalities, representative_member_roots,
            representative_ambient_roots,
            respectfulness_root, eigen, case_depth + 1,
            ambient_context_size + 1, right_assumption)
        return _finite_emit!(builder, OrElimNode(disjunction_root, left, right))
    end
    index = findfirst(formula -> _ir_equal(formula, disjunction),
        coverage_equalities)
    index === nothing && throw(ArgumentError(
        "coverage contains an equality case not present in the finite presentation"))
    equality_root = disjunction_root
    iff_direction = _finite_apply_respectfulness!(builder, presentation, schema,
        respectfulness_root, eigen, presentation.representatives[index],
        representative_member_roots[index], equality_root;
        eigen_guard_root=(presentation.target_set isa _BoundedSetTerm ?
            _finite_emit!(builder, HypothesisNode(length(builder.premises) + 2)) : nothing),
        representative_ambient_root=representative_ambient_roots[index],
        existing_context_count=ambient_context_size - length(builder.premises),
        direction=:right_to_left)
    return _finite_emit!(builder, ImplicationElimNode(iff_direction,
        representative_case_roots[index]))
end

"""Compile complete, respectful finite cases into a checked bounded universal proof."""
function finite_compile_forall_exhaustive(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema, case_evidence::Tuple,
        respectfulness_evidence::Union{Nothing,_FiniteProofSource}=nothing)
    _finite_validate_schema(presentation, schema)
    case_formulas = _finite_validate_case_sources(presentation.theory, schema,
        presentation, case_evidence, false)
    target = _finite_quantified_formula(presentation, schema, true)
    if presentation.target_set isa EmptySetTerm &&
            isempty(presentation.representatives)
        eigen = _finite_eigenvariable(_ProofBuilder(), target, :empty_forall)
        body = substitute_bound(target.body, eigen)
        body isa ImpliesFormula && body.antecedent isa BottomFormula ||
            throw(ArgumentError("empty-set universal target did not elaborate to a false guard"))
        builder = _ProofBuilder()
        false_hypothesis = _finite_emit!(builder, HypothesisNode(2))
        predicate_proof = _finite_emit!(builder, FalseElimNode(
            false_hypothesis, body.consequent))
        guarded = _finite_emit!(builder, ImplicationIntroNode(
            body.antecedent, predicate_proof))
        root = _finite_emit!(builder, ForAllIntroNode(target, eigen, guarded))
        return _finite_finish(builder, presentation.theory, target, root)
    end
    coverage_formula = finite_presentation_formula(presentation.target_set,
        presentation.enumerator; ambient=presentation.formation_ambient,
        element_kind=presentation.element_kind).right
    builder = _ProofBuilder()
    qualification_roots, presentation_root = _finite_presentation_sources!(builder,
        presentation)
    coverage_root = _finite_coverage_from_presentation!(builder, presentation,
        presentation_root)
    representative_member_roots = _finite_case_soundness_roots!(builder,
        presentation, presentation_root)
    representative_ambient_roots = Tuple(_finite_ambient_membership_root!(builder,
        presentation, qualification_roots, presentation_root, i,
        representative_member_roots[i]) for i in eachindex(presentation.representatives))
    respectfulness_root = if isempty(presentation.representatives)
        nothing
    elseif respectfulness_evidence === nothing
        throw(ArgumentError("exhaustive universal reasoning requires predicate respectfulness evidence"))
    else
        _finite_respectfulness_root!(builder, presentation, schema,
            respectfulness_evidence)
    end
    bounded = presentation.target_set isa _BoundedSetTerm
    context_premise_count = length(builder.premises) + sum(
        _finite_source_premise_count(source) for source in case_evidence;
        init=0)
    case_roots = Tuple(_import_finite_source!(builder, presentation.theory,
        source; local_context_offset=(bounded ? 2 : 1) +
            _finite_disjunction_branch_depth(length(case_evidence), index),
        context_premise_count) for (index, source) in enumerate(case_evidence))
    eigen = _finite_eigenvariable(builder, target, :forall)
    coverage_equalities = _finite_coverage_equalities(presentation, eigen)
    coverage_at_eigen = _finite_emit!(builder, ForAllElimNode(coverage_root,
        eigen))
    coverage_disjunction = bounded ?
        _finite_emit!(builder, ImplicationElimNode(coverage_at_eigen,
            _finite_emit!(builder, HypothesisNode(length(builder.premises) + 2)))) :
        coverage_at_eigen
    disjunction_formula = coverage_formula isa ForAllInFormula ?
        (bounded ? coverage_formula.body.consequent : coverage_formula.body) :
        throw(ArgumentError("finite coverage must be universally quantified"))
    disjunction_formula = substitute_bound(disjunction_formula, eigen)
    predicate_at_eigen = substitute_bound(schema.body, eigen)
    case_body_root = if isempty(presentation.representatives)
        _finite_emit!(builder, FalseElimNode(coverage_disjunction,
            predicate_at_eigen))
    else
        _finite_case_branch_forall!(builder, presentation, schema,
            disjunction_formula, case_formulas, case_roots,
            coverage_equalities, representative_member_roots,
            representative_ambient_roots,
            respectfulness_root, eigen, bounded ? 2 : 1,
            length(builder.premises) + (bounded ? 2 : 1),
            coverage_disjunction)
    end
    target_body_at_eigen = substitute_bound(target.body, eigen)
    quantified_body_root = bounded ? _finite_emit!(builder,
        ImplicationIntroNode(target_body_at_eigen.antecedent,
            case_body_root)) : case_body_root
    root = _finite_emit!(builder, ForAllIntroNode(target, eigen,
        quantified_body_root))
    return _finite_finish(builder, presentation.theory, target, root)
end

"""Compile exhaustive negative cases into a checked existential refutation."""
function finite_compile_exists_refutation(presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema, negative_case_evidence::Tuple,
        respectfulness_evidence::Union{Nothing,_FiniteProofSource}=nothing)
    _finite_validate_schema(presentation, schema)
    negative_formulas = _finite_validate_case_sources(presentation.theory, schema,
        presentation, negative_case_evidence, true)
    target = _finite_quantified_formula(presentation, schema, false)
    refutation = not_formula(target)
    if presentation.target_set isa EmptySetTerm &&
            isempty(presentation.representatives)
        target isa ExistsInFormula || throw(ArgumentError(
            "empty-set existential target did not elaborate to an existential"))
        body = substitute_bound(target.body, ParameterTerm(
            "SetSemantics/finite/H/empty_exists_check/1", target.binder_kind))
        body isa AndFormula && body.left isa BottomFormula ||
            throw(ArgumentError("empty-set existential target did not elaborate to a false guard"))
        builder = _ProofBuilder()
        eigen = _finite_eigenvariable(builder, target, :empty_exists_refutation)
        exists_hypothesis = _finite_emit!(builder, HypothesisNode(1))
        existential_body = _finite_emit!(builder, HypothesisNode(3))
        false_proof = _finite_emit!(builder, AndElimLeftNode(existential_body))
        branch = _finite_emit!(builder, ExistsElimNode(exists_hypothesis,
            eigen, false_proof))
        root = _finite_emit!(builder, ImplicationIntroNode(target, branch))
        return _finite_finish(builder, presentation.theory, refutation, root)
    end
    coverage_formula = finite_presentation_formula(presentation.target_set,
        presentation.enumerator; ambient=presentation.formation_ambient,
        element_kind=presentation.element_kind).right
    builder = _ProofBuilder()
    qualification_roots, presentation_root = _finite_presentation_sources!(builder,
        presentation)
    coverage_root = _finite_coverage_from_presentation!(builder, presentation,
        presentation_root)
    representative_member_roots = _finite_case_soundness_roots!(builder,
        presentation, presentation_root)
    representative_ambient_roots = Tuple(_finite_ambient_membership_root!(builder,
        presentation, qualification_roots, presentation_root, i,
        representative_member_roots[i]) for i in eachindex(presentation.representatives))
    negative_roots = Tuple(_import_finite_source!(builder, presentation.theory,
        source) for source in negative_case_evidence)
    respectfulness_root = if isempty(presentation.representatives)
        nothing
    elseif respectfulness_evidence === nothing
        throw(ArgumentError("exhaustive existential refutation requires predicate respectfulness evidence"))
    else
        _finite_respectfulness_root!(builder, presentation, schema,
            respectfulness_evidence)
    end
    eigen = _finite_eigenvariable(builder, target, :exists_refutation)
    coverage_at_eigen = _finite_emit!(builder, ForAllElimNode(coverage_root,
        eigen))
    bounded = presentation.target_set isa _BoundedSetTerm
    if isempty(presentation.representatives)
        if bounded
            existential_body = _finite_emit!(builder, HypothesisNode(
                length(builder.premises) + 3))
            member_guard_root = _finite_emit!(builder,
                AndElimLeftNode(existential_body))
            bottom = _finite_emit!(builder, ImplicationElimNode(
                coverage_at_eigen, member_guard_root))
        else
            bottom = coverage_at_eigen
        end
    else
        disjunction_formula = bounded ? coverage_formula.body.consequent :
            coverage_formula.body
        disjunction_formula = substitute_bound(disjunction_formula, eigen)
        existential_body = bounded ? _finite_emit!(builder, HypothesisNode(
            length(builder.premises) + 3)) : nothing
        member_guard_root = bounded ? _finite_emit!(builder,
            AndElimLeftNode(existential_body)) : nothing
        coverage_disjunction = bounded ? _finite_emit!(builder,
            ImplicationElimNode(coverage_at_eigen, member_guard_root)) : coverage_at_eigen
        bottom = _finite_case_branch_exists_refutation!(builder, presentation,
            schema, disjunction_formula, negative_formulas, negative_roots,
            _finite_coverage_equalities(presentation, eigen),
            representative_member_roots, respectfulness_root, eigen,
            representative_ambient_roots, 2,
            length(builder.premises) + 3,
            coverage_disjunction)
    end
    exists_hypothesis = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 1))
    branch = _finite_emit!(builder, ExistsElimNode(exists_hypothesis, eigen,
        bottom))
    root = _finite_emit!(builder, ImplicationIntroNode(target, branch))
    return _finite_finish(builder, presentation.theory, refutation, root)
end

function _finite_case_branch_exists_refutation!(builder::_ProofBuilder,
        presentation::CertifiedFinitePresentation, schema::FinitePredicateSchema,
        disjunction::FormalFormula, representative_formulas::Tuple,
        negative_roots::Tuple, coverage_equalities::Tuple,
        representative_member_roots::Tuple,
        respectfulness_root::Int, eigen::ParameterTerm,
        representative_ambient_roots::Tuple, case_depth::Int,
        ambient_context_size::Int, disjunction_root::Int)
    if disjunction isa OrFormula
        left_assumption = _finite_emit!(builder, HypothesisNode(
            ambient_context_size + 1))
        left = _finite_case_branch_exists_refutation!(builder, presentation, schema,
            disjunction.left, representative_formulas, negative_roots,
            coverage_equalities, representative_member_roots,
            respectfulness_root, eigen,
            representative_ambient_roots, case_depth + 1,
            ambient_context_size + 1, left_assumption)
        right_assumption = _finite_emit!(builder, HypothesisNode(
            ambient_context_size + 1))
        right = _finite_case_branch_exists_refutation!(builder, presentation, schema,
            disjunction.right, representative_formulas, negative_roots,
            coverage_equalities, representative_member_roots,
            respectfulness_root, eigen,
            representative_ambient_roots, case_depth + 1,
            ambient_context_size + 1, right_assumption)
        return _finite_emit!(builder, OrElimNode(disjunction_root, left, right))
    end
    index = findfirst(formula -> _ir_equal(formula, disjunction),
        coverage_equalities)
    index === nothing && throw(ArgumentError(
        "coverage contains an equality case not present in the finite presentation"))
    equality_root = disjunction_root
    body_index = length(builder.premises) + 3
    body_hypothesis = _finite_emit!(builder, HypothesisNode(body_index))
    positive_body = presentation.target_set isa _BoundedSetTerm ?
        _finite_emit!(builder, AndElimRightNode(body_hypothesis)) : body_hypothesis
    member_guard = presentation.target_set isa _BoundedSetTerm ?
        _finite_emit!(builder, AndElimLeftNode(body_hypothesis)) : nothing
    iff_left = _finite_apply_respectfulness!(builder, presentation, schema,
        respectfulness_root, eigen, presentation.representatives[index],
        representative_member_roots[index], equality_root;
        eigen_guard_root=member_guard,
        representative_ambient_root=representative_ambient_roots[index],
        existing_context_count=ambient_context_size - length(builder.premises),
        direction=:left_to_right)
    positive_case = _finite_emit!(builder, ImplicationElimNode(iff_left,
        positive_body))
    return _finite_emit!(builder, ImplicationElimNode(negative_roots[index],
        positive_case))
end

function _finite_structural_empty_evidence(theory::TheorySnapshot,
        set::EmptySetTerm)
    expected = finite_presentation_formula(set, set)
    expected isa AndFormula || error("structural empty presentation has an invalid shape")
    coverage = expected.right
    eigen = ParameterTerm("SetSemantics/finite/H/empty/1", set.element_kind)
    certificate = ProofCertificate((
        HypothesisNode(1),
        ImplicationIntroNode(BottomFormula(), 1),
        HypothesisNode(2),
        ImplicationIntroNode(BottomFormula(), 3),
        ForAllIntroNode(coverage, eigen, 4),
        AndIntroNode(2, 5)), 6)
    return checked_proof(theory, expected, (), certificate)
end

"""Certify a direct structural finite set; empty sets can be proved without assumptions."""
function certify_structural_finite_set(theory::TheorySnapshot,
        enumerator::FormalTerm; target_set::FormalTerm=enumerator,
        evidence::Union{Nothing,_FiniteProofSource}=nothing,
        qualification_evidence::Tuple=(), ambient=nothing, element_kind=nothing)
    _, _, _, _ = _finite_enumerator_data(enumerator)
    source = evidence
    if source === nothing
        if enumerator isa EmptySetTerm && _ir_equal(target_set, enumerator)
            source = _finite_structural_empty_evidence(theory, enumerator)
        else
            throw(ArgumentError("structural nonempty presentations require explicit checked evidence; the kernel has no equality-reflexivity shortcut"))
        end
    end
    return certify_finite_presentation(theory, target_set, enumerator, source;
        qualification_evidence, ambient, element_kind)
end

function _finite_compile_exists_direct(theory::TheorySnapshot,
        target::ExistsInFormula, representative::FormalTerm,
        membership_evidence::_FiniteProofSource,
        case_evidence::_FiniteProofSource)
    actual_member = _validate_finite_proof_source(theory, membership_evidence)
    expected_member = MembershipFormula(representative, target.domain)
    _ir_equal(actual_member, expected_member) || throw(ArgumentError(
        "existential witness membership evidence has a different exact target"))
    expected_case = substitute_bound(target.body, representative)
    _ir_equal(_validate_finite_proof_source(theory, case_evidence),
        expected_case) || throw(ArgumentError(
        "existential witness case evidence has a different exact target"))
    builder = _ProofBuilder()
    member_root = _import_finite_source!(builder, theory, membership_evidence)
    case_root = _import_finite_source!(builder, theory, case_evidence)
    root = _finite_exists_intro_with_membership!(builder, target,
        representative, case_root, target.domain, member_root)
    return _finite_finish(builder, theory, target, root)
end

function _finite_compile_forall_refutation_direct(theory::TheorySnapshot,
        target::ForAllInFormula, representative::FormalTerm,
        membership_evidence::_FiniteProofSource,
        negative_case_evidence::_FiniteProofSource)
    actual_member = _validate_finite_proof_source(theory, membership_evidence)
    expected_member = MembershipFormula(representative, target.domain)
    _ir_equal(actual_member, expected_member) || throw(ArgumentError(
        "counterexample membership evidence has a different exact target"))
    case_formula = substitute_bound(target.body, representative)
    _ir_equal(_validate_finite_proof_source(theory, negative_case_evidence),
        not_formula(case_formula)) || throw(ArgumentError(
        "counterexample case evidence has a different exact target"))
    refutation = not_formula(target)
    builder = _ProofBuilder()
    member_root = _import_finite_source!(builder, theory, membership_evidence)
    negative_root = _import_finite_source!(builder, theory,
        negative_case_evidence)
    universal_hypothesis = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 1))
    instance = _finite_forall_elim_with_membership!(builder,
        universal_hypothesis, target.domain, representative, member_root;
        existing_context_count=1)
    bottom = _finite_emit!(builder, ImplicationElimNode(negative_root,
        instance))
    root = _finite_emit!(builder, ImplicationIntroNode(target, bottom))
    return _finite_finish(builder, theory, refutation, root)
end

"""One exact finite reasoning budget. Every field is a nonnegative limit."""
struct FiniteReasoningBudget
    max_formula_nodes::Int
    max_quantifier_expansions::Int
    max_cases::Int
    max_depth::Int
    max_proof_nodes::Int
    max_presentation_size::Int

    function FiniteReasoningBudget(; max_formula_nodes::Integer=20_000,
            max_quantifier_expansions::Integer=4_096,
            max_cases::Integer=4_096, max_depth::Integer=128,
            max_proof_nodes::Integer=100_000,
            max_presentation_size::Integer=4_096)
        values = (max_formula_nodes, max_quantifier_expansions, max_cases,
            max_depth, max_proof_nodes, max_presentation_size)
        all(value -> value >= 0, values) || throw(ArgumentError(
            "finite reasoning budgets must be nonnegative"))
        all(value -> value <= typemax(Int), values) || throw(ArgumentError(
            "finite reasoning budget exceeds the supported integer range"))
        return new(map(Int, values)...)
    end
end

struct FiniteDecisionEnvironment
    theory::TheorySnapshot
    presentations::Tuple
    atomic_evidence::Tuple
    respectfulness_evidence::Tuple

    function FiniteDecisionEnvironment(theory::TheorySnapshot;
            presentations::Tuple=(), atomic_evidence::Tuple=(),
            respectfulness_evidence::Tuple=())
        all(item -> item isa CertifiedFinitePresentation, presentations) ||
            throw(ArgumentError("decision presentations must be certified finite presentations"))
        all(item -> item isa FiniteAtomicEvidence, atomic_evidence) ||
            throw(ArgumentError("atomic evidence must use FiniteAtomicEvidence entries"))
        all(item -> _finite_is_atomic_evidence_target(item.proposition),
            atomic_evidence) || throw(ArgumentError(
            "the finite atomic table accepts only exact atomic propositions or their negations"))
        all(item -> item isa _FiniteProofSource, respectfulness_evidence) ||
            throw(ArgumentError("respectfulness evidence must be checked formal evidence"))
        for presentation in presentations
            theory_digest(presentation.theory) == theory_digest(theory) ||
                throw(ArgumentError("finite decision environment mixes theory snapshots"))
        end
        for entry in atomic_evidence
            _validate_finite_atomic_entry(theory, entry)
        end
        for evidence in respectfulness_evidence
            _validate_finite_proof_source(theory, evidence)
        end
        return new(theory, presentations, atomic_evidence,
            respectfulness_evidence)
    end
end

struct FiniteTraceEvent
    kind::Symbol
    formula::FormalFormula
    representative::Union{Nothing,FormalTerm}
    path::Tuple
end

struct FiniteDecisionTrace
    events::Tuple
end

"""Checked positive and negative evidence, which can coexist in inconsistent theories."""
struct FiniteDecisionResult
    target::FormalFormula
    proof::Union{Nothing,CheckedProofArtifact}
    refutation::Union{Nothing,CheckedProofArtifact}
    search_complete::Bool
    trace::FiniteDecisionTrace
end

_finite_status(result::FiniteDecisionResult) =
    result.proof !== nothing && result.refutation !== nothing ? :both :
    result.proof !== nothing ? :proved :
    result.refutation !== nothing ? :refuted : :unknown

function finite_witness(result::FiniteDecisionResult)
    event = findfirst(result.trace.events) do event
        event.kind === :witness && _ir_equal(event.formula, result.target)
    end
    return event === nothing ? nothing : result.trace.events[event].path
end

function finite_counterexample(result::FiniteDecisionResult)
    event = findfirst(result.trace.events) do event
        event.kind === :counterexample && _ir_equal(event.formula, result.target)
    end
    return event === nothing ? nothing : result.trace.events[event].path
end

mutable struct _FiniteSearchState
    budget::FiniteReasoningBudget
    formula_nodes_left::Int
    quantifier_expansions_left::Int
    cases_left::Int
    events::Vector{FiniteTraceEvent}
    search_complete::Bool
end

_FiniteSearchState(budget::FiniteReasoningBudget) = _FiniteSearchState(budget,
    budget.max_formula_nodes, budget.max_quantifier_expansions,
    budget.max_cases, FiniteTraceEvent[], true)

function _finite_trace!(state::_FiniteSearchState, kind::Symbol,
        formula::FormalFormula; representative=nothing, path::Tuple=())
    push!(state.events, FiniteTraceEvent(kind, formula, representative, path))
    return nothing
end

function _finite_incomplete!(state::_FiniteSearchState, formula::FormalFormula,
        reason::Symbol; path::Tuple=())
    state.search_complete = false
    _finite_trace!(state, reason, formula; path)
    return nothing
end

function _finite_accept_proof(state::_FiniteSearchState, proof, formula)
    proof === nothing && return nothing
    if length(proof.certificate.nodes) > state.budget.max_proof_nodes
        _finite_incomplete!(state, formula, :proof_budget_exhausted)
        return nothing
    end
    return proof
end

function _finite_result(state::_FiniteSearchState, formula::FormalFormula,
        proof, refutation)
    return FiniteDecisionResult(formula, proof, refutation,
        state.search_complete, FiniteDecisionTrace(Tuple(state.events)))
end

function _finite_direct_evidence(environment::FiniteDecisionEnvironment,
        formula::FormalFormula)
    result = FiniteAtomicEvidence[]
    for entry in environment.atomic_evidence
        _ir_equal(entry.proposition, formula) || continue
        push!(result, entry)
    end
    return result
end

function _finite_matching_presentation(environment::FiniteDecisionEnvironment,
        set::FormalTerm)
    for presentation in environment.presentations
        _ir_equal(presentation.target_set, set) && return presentation
    end
    return nothing
end

function _finite_matching_respectfulness(environment::FiniteDecisionEnvironment,
        presentation::CertifiedFinitePresentation,
        schema::FinitePredicateSchema)
    expected = finite_predicate_respectfulness_formula(presentation, schema)
    for evidence in environment.respectfulness_evidence
        _ir_equal(_finite_evidence_formula(evidence), expected) && return evidence
    end
    return nothing
end

function _finite_presentation_member_source(presentation::CertifiedFinitePresentation,
        representative::FormalTerm, target::FormalTerm)
    index = _finite_find_representative(presentation, representative)
    _ir_equal(target, presentation.formation_ambient) || return nothing
    if !_ir_equal(presentation.target_set, presentation.formation_ambient)
        required = MembershipFormula(representative, target)
        for evidence in presentation.qualification_evidence
            _ir_equal(_finite_evidence_formula(evidence), required) &&
                return evidence
        end
        return nothing
    end
    proposition = MembershipFormula(representative, target)
    formula = _finite_evidence_formula(presentation.evidence)
    formula isa AndFormula || return nothing
    finite_membership = _finite_member_formula(presentation.target_set,
        presentation.formation_ambient, representative,
        _finite_enumerator_data(presentation.enumerator)[4][index];
        facts=_finite_enumerator_data(presentation.enumerator)[4])
    _finite_contains_conjunct(formula.left, finite_membership) || return nothing
    builder = _ProofBuilder()
    _, root = _finite_presentation_sources!(builder, presentation)
    membership_root = _finite_member_from_presentation!(builder, presentation,
        root, index)
    _ir_equal(finite_membership, proposition) || return nothing
    return _finite_finish(builder, presentation.theory, proposition,
        membership_root)
end

function _finite_candidate_members(environment::FiniteDecisionEnvironment,
        domain::FormalTerm, presentation::Union{Nothing,CertifiedFinitePresentation}=nothing)
    candidates = Tuple{FormalTerm,_FiniteProofSource}[]
    if presentation === nothing
        for entry in environment.atomic_evidence
            proposition = entry.proposition
            proposition isa MembershipFormula || continue
            _ir_equal(proposition.set, domain) || continue
            push!(candidates, (proposition.element, entry.evidence))
        end
    end
    candidate_presentations = presentation === nothing ? environment.presentations :
        (presentation,)
    for candidate_presentation in candidate_presentations
        _ir_equal(candidate_presentation.formation_ambient, domain) || continue
        for representative in candidate_presentation.representatives
            source = _finite_presentation_member_source(candidate_presentation,
                representative, domain)
            source === nothing || push!(candidates, (representative, source))
        end
    end
    # Keep the enumerator's order and duplicates.  A repeated representative
    # is an operationally repeated case, not a claim that two terms are
    # mathematically equal.
    return Tuple(candidates)
end

function _finite_is_atomic(formula::FormalFormula)
    return formula isa BottomFormula || formula isa MembershipFormula ||
        formula isa SubsetFormula || formula isa ElementEqualityFormula ||
        formula isa RelationFormula
end

function _finite_is_atomic_evidence_target(formula::FormalFormula)
    _finite_is_atomic(formula) && return true
    return formula isa ImpliesFormula && formula.consequent isa BottomFormula &&
        _finite_is_atomic(formula.antecedent)
end

function _finite_artifact_from_source(theory::TheorySnapshot,
        target::FormalFormula, source::_FiniteProofSource)
    _ir_equal(_validate_finite_proof_source(theory, source), target) ||
        throw(ArgumentError("evidence source proves a different exact target"))
    builder = _ProofBuilder()
    root = _import_finite_source!(builder, theory, source)
    return _finite_finish(builder, theory, target, root)
end

function _finite_artifact_from_atomic_entry(theory::TheorySnapshot,
        entry::FiniteAtomicEvidence)
    target = entry.proposition
    _validate_finite_atomic_entry(theory, entry)
    builder = _ProofBuilder()
    for evidence in entry.formation_evidence
        _finite_add_context_source!(builder, theory, evidence)
    end
    root = _import_finite_source!(builder, theory, entry.evidence)
    return _finite_finish(builder, theory, target, root)
end

function _finite_identity_refutation(theory::TheorySnapshot,
        formula::FormalFormula)
    target = not_formula(formula)
    builder = _ProofBuilder()
    hypothesis = _finite_emit!(builder, HypothesisNode(1))
    root = _finite_emit!(builder, ImplicationIntroNode(formula, hypothesis))
    return _finite_finish(builder, theory, target, root)
end

function _finite_compose_and_refutation(environment::FiniteDecisionEnvironment,
        target::AndFormula, child::FiniteDecisionResult, left::Bool)
    source = left ? child.refutation : child.refutation
    source === nothing && return nothing
    builder = _ProofBuilder()
    child_root = _import_finite_source!(builder, environment.theory, source;
        local_context_offset=1)
    conjunction = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 1))
    component = _finite_emit!(builder, left ? AndElimLeftNode(conjunction) :
        AndElimRightNode(conjunction))
    bottom = _finite_emit!(builder, ImplicationElimNode(child_root, component))
    root = _finite_emit!(builder, ImplicationIntroNode(target, bottom))
    return _finite_finish(builder, environment.theory, not_formula(target), root)
end

function _finite_compose_or_refutation(environment::FiniteDecisionEnvironment,
        target::OrFormula, left_result::FiniteDecisionResult,
        right_result::FiniteDecisionResult)
    (left_result.refutation === nothing || right_result.refutation === nothing) &&
        return nothing
    builder = _ProofBuilder()
    context_premise_count = length(builder.premises) +
        _finite_source_premise_count(left_result.refutation) +
        _finite_source_premise_count(right_result.refutation)
    left_root = _import_finite_source!(builder, environment.theory,
        left_result.refutation; local_context_offset=2, context_premise_count)
    right_root = _import_finite_source!(builder, environment.theory,
        right_result.refutation; local_context_offset=2, context_premise_count)
    disjunction = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 1))
    left_hypothesis = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 2))
    left_bottom = _finite_emit!(builder, ImplicationElimNode(left_root,
        left_hypothesis))
    right_hypothesis = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 2))
    right_bottom = _finite_emit!(builder, ImplicationElimNode(right_root,
        right_hypothesis))
    bottom = _finite_emit!(builder, OrElimNode(disjunction, left_bottom,
        right_bottom))
    root = _finite_emit!(builder, ImplicationIntroNode(target, bottom))
    return _finite_finish(builder, environment.theory, not_formula(target), root)
end

function _finite_compose_implication_proof(
        environment::FiniteDecisionEnvironment, target::ImpliesFormula,
        antecedent::FiniteDecisionResult, consequent::FiniteDecisionResult)
    consequent.proof !== nothing && begin
        builder = _ProofBuilder()
        q = _import_finite_source!(builder, environment.theory,
            consequent.proof; local_context_offset=1)
        root = _finite_emit!(builder, ImplicationIntroNode(target.antecedent, q))
        return _finite_finish(builder, environment.theory, target, root)
    end
    antecedent.refutation === nothing && return nothing
    builder = _ProofBuilder()
    not_p = _import_finite_source!(builder, environment.theory,
        antecedent.refutation; local_context_offset=1)
    p = _finite_emit!(builder, HypothesisNode(length(builder.premises) + 1))
    bottom = _finite_emit!(builder, ImplicationElimNode(not_p, p))
    q = _finite_emit!(builder, FalseElimNode(bottom, target.consequent))
    root = _finite_emit!(builder, ImplicationIntroNode(target.antecedent, q))
    return _finite_finish(builder, environment.theory, target, root)
end

function _finite_compose_implication_refutation(
        environment::FiniteDecisionEnvironment, target::ImpliesFormula,
        antecedent::FiniteDecisionResult, consequent::FiniteDecisionResult)
    (antecedent.proof === nothing || consequent.refutation === nothing) &&
        return nothing
    builder = _ProofBuilder()
    context_premise_count = length(builder.premises) +
        _finite_source_premise_count(antecedent.proof) +
        _finite_source_premise_count(consequent.refutation)
    p = _import_finite_source!(builder, environment.theory, antecedent.proof;
        local_context_offset=1, context_premise_count)
    not_q = _import_finite_source!(builder, environment.theory,
        consequent.refutation; local_context_offset=1, context_premise_count)
    implication = _finite_emit!(builder, HypothesisNode(
        length(builder.premises) + 1))
    q = _finite_emit!(builder, ImplicationElimNode(implication, p))
    bottom = _finite_emit!(builder, ImplicationElimNode(not_q, q))
    root = _finite_emit!(builder, ImplicationIntroNode(target, bottom))
    return _finite_finish(builder, environment.theory, not_formula(target), root)
end

function _finite_quantifier_presentation(environment::FiniteDecisionEnvironment,
        formula::Union{ForAllInFormula,ExistsInFormula})
    universal = formula isa ForAllInFormula
    ordered = Tuple(presentation for bounded in (true, false) for
        presentation in environment.presentations if
        (presentation.target_set isa _BoundedSetTerm) == bounded)
    for presentation in ordered
        _ir_equal(presentation.formation_ambient, formula.domain) || continue
        candidate_body = if presentation.target_set isa _BoundedSetTerm
            universal && formula.body isa ImpliesFormula ||
                !universal && formula.body isa AndFormula || continue
            universal ? formula.body.consequent : formula.body.right
        else
            formula.body
        end
        schema = _finite_schema_from_body(formula.domain,
            formula.binder_kind, candidate_body)
        _ir_equal(_finite_quantified_formula(presentation, schema, universal),
            formula) && return presentation, schema
    end
    return nothing, _finite_schema_from_body(formula.domain,
        formula.binder_kind, formula.body)
end

function _finite_decide_quantifier!(formula::Union{ForAllInFormula,ExistsInFormula},
        environment::FiniteDecisionEnvironment, state::_FiniteSearchState,
        depth::Int, path::Tuple; presentation=nothing, schema=nothing)
    universal = formula isa ForAllInFormula
    if presentation === nothing
        presentation, schema = _finite_quantifier_presentation(environment,
            formula)
    end
    target = formula
    matching_presentation = presentation
    candidates = if matching_presentation === nothing
        state.search_complete = false
        _finite_candidate_members(environment, formula.domain)
    else
        _finite_candidate_members(environment, formula.domain,
            matching_presentation)
    end
    complete_presentation = matching_presentation !== nothing
    if length(candidates) > state.budget.max_presentation_size
        candidates = candidates[1:state.budget.max_presentation_size]
        _finite_incomplete!(state, formula, :presentation_size_budget_exhausted;
            path)
    end
    proofs = Union{Nothing,CheckedProofArtifact}[]
    refutations = Union{Nothing,CheckedProofArtifact}[]
    representatives = FormalTerm[]
    positive = nothing
    negative = nothing
    all_cases_visited = true
    for (representative, membership_source) in candidates
        if state.quantifier_expansions_left <= 0 || state.cases_left <= 0
            _finite_incomplete!(state, formula, :case_budget_exhausted; path)
            all_cases_visited = false
            break
        end
        state.quantifier_expansions_left -= 1
        state.cases_left -= 1
        case_formula = matching_presentation === nothing ?
            substitute_bound(formula.body, representative) :
            finite_predicate_case_formula(schema, representative)
        case_path = (path..., representative)
        _finite_trace!(state, :case, case_formula; representative, path=case_path)
        child = _finite_decide!(case_formula, environment, state, depth + 1,
            case_path)
        push!(representatives, representative)
        push!(proofs, child.proof)
        push!(refutations, child.refutation)
        if universal && child.refutation !== nothing
            compiled = if matching_presentation === nothing
                _finite_compile_forall_refutation_direct(environment.theory,
                    formula, representative, membership_source,
                    child.refutation)
            else
                finite_compile_forall_refutation(matching_presentation, schema,
                    representative, child.refutation)
            end
            compiled = _finite_accept_proof(state, compiled, target)
            if compiled !== nothing
                negative === nothing && (negative = compiled)
                _finite_trace!(state, :counterexample, target;
                    representative, path=case_path)
            end
        elseif !universal && child.proof !== nothing
            compiled = if matching_presentation === nothing
                _finite_compile_exists_direct(environment.theory, formula,
                    representative, membership_source, child.proof)
            else
                finite_compile_exists(matching_presentation, schema,
                    representative, child.proof)
            end
            compiled = _finite_accept_proof(state, compiled, target)
            if compiled !== nothing
                positive === nothing && (positive = compiled)
                _finite_trace!(state, :witness, target; representative,
                    path=case_path)
            end
        end
    end
    if !complete_presentation || !all_cases_visited ||
            length(representatives) != length(matching_presentation.representatives)
        state.search_complete = false
    end
    if matching_presentation !== nothing && all_cases_visited &&
            isempty(matching_presentation.representatives)
        if universal
            positive = finite_compile_forall_exhaustive(
                matching_presentation, schema, ())
            positive = _finite_accept_proof(state, positive, target)
        else
            negative = finite_compile_exists_refutation(
                matching_presentation, schema, ())
            negative = _finite_accept_proof(state, negative, target)
        end
    elseif matching_presentation !== nothing && all_cases_visited &&
            length(proofs) == length(matching_presentation.representatives)
        if universal && all(proof -> proof !== nothing, proofs)
            respect = _finite_matching_respectfulness(environment,
                matching_presentation, schema)
            if respect !== nothing
                positive = finite_compile_forall_exhaustive(
                    matching_presentation, schema,
                    Tuple(proof for proof in proofs), respect)
                positive = _finite_accept_proof(state, positive, target)
            else
                _finite_trace!(state, :missing_respectfulness, target; path)
            end
        elseif !universal && all(refutation -> refutation !== nothing,
                refutations)
            respect = _finite_matching_respectfulness(environment,
                matching_presentation, schema)
            if respect !== nothing
                negative = finite_compile_exists_refutation(
                    matching_presentation, schema,
                    Tuple(refutation for refutation in refutations), respect)
                negative = _finite_accept_proof(state, negative, target)
            else
                _finite_trace!(state, :missing_respectfulness, target; path)
            end
        end
    end
    if !universal
        # The existential proof found above is independent of whether later cases
        # are unknown; retain the first checked witness result.
        for (representative, membership_source, case_proof) in zip(
                representatives, (candidate[2] for candidate in candidates), proofs)
            case_proof === nothing && continue
            positive !== nothing && break
            compiled = matching_presentation === nothing ?
                _finite_compile_exists_direct(environment.theory, formula,
                    representative, membership_source, case_proof) :
                finite_compile_exists(matching_presentation, schema,
                    representative, case_proof)
            positive = _finite_accept_proof(state, compiled, target)
            positive === nothing || _finite_trace!(state, :witness, target;
                representative, path=(path..., representative))
        end
    end
    if universal
        for (representative, membership_source, case_refutation) in zip(
                representatives, (candidate[2] for candidate in candidates),
                refutations)
            case_refutation === nothing && continue
            negative !== nothing && break
            compiled = matching_presentation === nothing ?
                _finite_compile_forall_refutation_direct(environment.theory,
                    formula, representative, membership_source, case_refutation) :
                finite_compile_forall_refutation(matching_presentation, schema,
                    representative, case_refutation)
            negative = _finite_accept_proof(state, compiled, target)
            negative === nothing || _finite_trace!(state, :counterexample,
                target; representative, path=(path..., representative))
        end
    end
    return _finite_result(state, target, positive, negative)
end

function _finite_decide!(formula::FormalFormula,
        environment::FiniteDecisionEnvironment, state::_FiniteSearchState,
        depth::Int, path::Tuple=())
    if depth > state.budget.max_depth || state.formula_nodes_left <= 0
        _finite_incomplete!(state, formula, :formula_budget_exhausted; path)
        return _finite_result(state, formula, nothing, nothing)
    end
    state.formula_nodes_left -= 1
    _finite_trace!(state, :visit, formula; path)

    if _finite_is_atomic(formula)
        positive_sources = _finite_direct_evidence(environment, formula)
        negative_target = not_formula(formula)
        negative_sources = _finite_direct_evidence(environment, negative_target)
        proof = isempty(positive_sources) ? nothing :
            _finite_artifact_from_atomic_entry(environment.theory,
                first(positive_sources))
        refutation = isempty(negative_sources) ? nothing :
            _finite_artifact_from_atomic_entry(environment.theory,
                first(negative_sources))
        if formula isa BottomFormula && refutation === nothing
            refutation = _finite_identity_refutation(environment.theory, formula)
        end
        proof = _finite_accept_proof(state, proof, formula)
        refutation = _finite_accept_proof(state, refutation, negative_target)
        proof === nothing && refutation === nothing &&
            _finite_trace!(state, :unknown_atomic, formula; path)
        return _finite_result(state, formula, proof, refutation)
    elseif formula isa AndFormula
        left = _finite_decide!(formula.left, environment, state, depth + 1,
            path)
        right = _finite_decide!(formula.right, environment, state, depth + 1,
            path)
        proof = if left.proof !== nothing && right.proof !== nothing
            builder = _ProofBuilder()
            context_premise_count =
                _finite_source_premise_count(left.proof) +
                _finite_source_premise_count(right.proof)
            l = _import_finite_source!(builder, environment.theory, left.proof;
                context_premise_count)
            r = _import_finite_source!(builder, environment.theory, right.proof;
                context_premise_count)
            root = _finite_emit!(builder, AndIntroNode(l, r))
            _finite_finish(builder, environment.theory, formula, root)
        else
            nothing
        end
        refutation = left.refutation === nothing ?
            _finite_compose_and_refutation(environment, formula, right, false) :
            _finite_compose_and_refutation(environment, formula, left, true)
        return _finite_result(state, formula,
            _finite_accept_proof(state, proof, formula),
            _finite_accept_proof(state, refutation, not_formula(formula)))
    elseif formula isa OrFormula
        left = _finite_decide!(formula.left, environment, state, depth + 1,
            path)
        right = _finite_decide!(formula.right, environment, state, depth + 1,
            path)
        proof = nothing
        if left.proof !== nothing
            builder = _ProofBuilder()
            l = _import_finite_source!(builder, environment.theory, left.proof)
            root = _finite_emit!(builder, OrIntroLeftNode(l, formula.right))
            proof = _finite_finish(builder, environment.theory, formula, root)
        elseif right.proof !== nothing
            builder = _ProofBuilder()
            r = _import_finite_source!(builder, environment.theory, right.proof)
            root = _finite_emit!(builder, OrIntroRightNode(formula.left, r))
            proof = _finite_finish(builder, environment.theory, formula, root)
        end
        refutation = _finite_compose_or_refutation(environment, formula, left,
            right)
        return _finite_result(state, formula,
            _finite_accept_proof(state, proof, formula),
            _finite_accept_proof(state, refutation, not_formula(formula)))
    elseif formula isa ImpliesFormula
        antecedent = _finite_decide!(formula.antecedent, environment, state,
            depth + 1, path)
        consequent = _finite_decide!(formula.consequent, environment, state,
            depth + 1, path)
        proof = _finite_compose_implication_proof(environment, formula,
            antecedent, consequent)
        refutation = _finite_compose_implication_refutation(environment, formula,
            antecedent, consequent)
        return _finite_result(state, formula,
            _finite_accept_proof(state, proof, formula),
            _finite_accept_proof(state, refutation, not_formula(formula)))
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        return _finite_decide_quantifier!(formula, environment, state, depth,
            path)
    end
    _finite_trace!(state, :unknown_formula, formula; path)
    return _finite_result(state, formula, nothing, nothing)
end

"""Constructively search for checked proof and refutation certificates of a closed formula."""
function finite_decide_formula(formula::FormalFormula,
        environment::FiniteDecisionEnvironment;
        budget::FiniteReasoningBudget=FiniteReasoningBudget())
    formula isa FormalFormula || throw(ArgumentError(
        "finite decision requires an ordinary formal proposition"))
    is_closed(formula) || throw(ArgumentError(
        "finite decision only accepts closed top-level formulas"))
    semantic_digest(formula)
    state = _FiniteSearchState(budget)
    return _finite_decide!(formula, environment, state, 0, ())
end

function _finite_schema_argument(presentation::CertifiedFinitePresentation,
        predicate)
    predicate isa FinitePredicateSchema && begin
        _finite_validate_schema(presentation, predicate)
        return predicate
    end
    predicate isa Function || throw(ArgumentError(
        "finite predicate must be a FinitePredicateSchema or builder function"))
    qualifications = _finite_enumerator_data(presentation.enumerator)[4]
    return finite_predicate_schema(predicate, presentation.formation_ambient;
        element_kind=presentation.element_kind,
        context=FormationContext(qualifications))
end

function finite_decide_forall(presentation::CertifiedFinitePresentation,
        predicate, environment::FiniteDecisionEnvironment;
        budget::FiniteReasoningBudget=FiniteReasoningBudget())
    theory_digest(presentation.theory) == theory_digest(environment.theory) ||
        throw(ArgumentError("finite universal request mixes theory snapshots"))
    schema = _finite_schema_argument(presentation, predicate)
    formula = _finite_quantified_formula(presentation, schema, true)
    is_closed(formula) || throw(ArgumentError(
        "finite universal target must be closed"))
    state = _FiniteSearchState(budget)
    return _finite_decide_quantifier!(formula, environment, state, 0, ();
        presentation, schema)
end

function finite_decide_exists(presentation::CertifiedFinitePresentation,
        predicate, environment::FiniteDecisionEnvironment;
        budget::FiniteReasoningBudget=FiniteReasoningBudget())
    theory_digest(presentation.theory) == theory_digest(environment.theory) ||
        throw(ArgumentError("finite existential request mixes theory snapshots"))
    schema = _finite_schema_argument(presentation, predicate)
    formula = _finite_quantified_formula(presentation, schema, false)
    is_closed(formula) || throw(ArgumentError(
        "finite existential target must be closed"))
    state = _FiniteSearchState(budget)
    return _finite_decide_quantifier!(formula, environment, state, 0, ();
        presentation, schema)
end

finite_decide_map_injective(map::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(map_injective_formula(map), environment; kwargs...)
finite_decide_map_surjective(map::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(map_surjective_formula(map), environment; kwargs...)
finite_decide_map_bijective(map::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(map_bijective_formula(map), environment; kwargs...)
finite_decide_relation_reflexive(relation::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(relation_reflexive_formula(relation), environment; kwargs...)
finite_decide_relation_symmetric(relation::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(relation_symmetric_formula(relation), environment; kwargs...)
finite_decide_relation_transitive(relation::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(relation_transitive_formula(relation), environment; kwargs...)
finite_decide_equivalence_relation(relation::FormalTerm,
        environment::FiniteDecisionEnvironment; kwargs...) =
    finite_decide_formula(equivalence_relation_formula(relation), environment; kwargs...)
finite_decide_quotient_descent(map::FormalTerm, source_relation::FormalTerm,
        target_relation::FormalTerm, environment::FiniteDecisionEnvironment;
        kwargs...) = finite_decide_formula(quotient_descent_requirements_formula(
            map, source_relation, target_relation), environment; kwargs...)

"""Store one checked direction from a finite result as an ordinary theorem."""
function finite_declare_theorem(theory::TheorySnapshot,
        result::FiniteDecisionResult, key::AbstractString, name::AbstractString;
        direction::Symbol=:proof)
    proof, proposition = if direction === :proof
        result.proof, result.target
    elseif direction === :refutation
        result.refutation, not_formula(result.target)
    else
        throw(ArgumentError("direction must be :proof or :refutation"))
    end
    proof === nothing && throw(ArgumentError(
        "finite decision result has no checked artifact for the requested direction"))
    proof.checking_theory_digest == theory_digest(theory) ||
        throw(ArgumentError("finite result belongs to a different exact theory snapshot"))
    _ir_equal(proof.target, proposition) || throw(ArgumentError(
        "finite result artifact proves a different exact proposition"))
    return declare_theorem(theory, key, name, proposition, proof)
end
