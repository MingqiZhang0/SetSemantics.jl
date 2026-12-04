struct _ResearchDeclarationSeal end
const _RESEARCH_DECLARATION_SEAL = _ResearchDeclarationSeal()

"""A conservative transparent definition of an ordinary ObjectKind symbol."""
struct Definition <: AbstractDeclaration
    semantic_key::String
    display_name::String
    body::FormalTerm
    refs::Tuple
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function Definition(key::String, name::String, body::FormalTerm, refs::Tuple,
            id::String, foundation::SemanticDigest,
            digest::SemanticDigest, seal::_ResearchDeclarationSeal)
        seal === _RESEARCH_DECLARATION_SEAL || throw(ArgumentError("invalid definition seal"))
        _research_text(key, name)
        formal_kind(body) === ObjectKind || throw(ArgumentError(
            "generic definitions only admit ObjectKind"))
        _research_closed(body)
        _research_refs_match(body, refs)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _research_identity("Definition/v1", key, body, refs)
        id == expected[1] && digest == expected[2] ||
            throw(ArgumentError("invalid definition identity"))
        return new(key, name, body, refs, id, foundation, digest)
    end
end

"""An explicit, closed proposition used as an assumption."""
struct Axiom <: AbstractDeclaration
    semantic_key::String
    display_name::String
    statement::FormalFormula
    refs::Tuple
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function Axiom(key::String, name::String, statement::FormalFormula, refs::Tuple,
            id::String, foundation::SemanticDigest,
            digest::SemanticDigest, seal::_ResearchDeclarationSeal)
        seal === _RESEARCH_DECLARATION_SEAL || throw(ArgumentError("invalid axiom seal"))
        _research_text(key, name)
        _research_closed(statement)
        _research_refs_match(statement, refs)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _research_identity("Axiom/v1", key, statement, refs)
        id == expected[1] && digest == expected[2] ||
            throw(ArgumentError("invalid axiom identity"))
        return new(key, name, statement, refs, id, foundation, digest)
    end
end

"""A closed research proposition which supplies no proof evidence."""
struct Conjecture <: AbstractDeclaration
    semantic_key::String
    display_name::String
    statement::FormalFormula
    refs::Tuple
    semantic_id::String
    foundation_digest::SemanticDigest
    digest::SemanticDigest

    function Conjecture(key::String, name::String, statement::FormalFormula, refs::Tuple,
            id::String, foundation::SemanticDigest,
            digest::SemanticDigest, seal::_ResearchDeclarationSeal)
        seal === _RESEARCH_DECLARATION_SEAL || throw(ArgumentError("invalid conjecture seal"))
        _research_text(key, name)
        _research_closed(statement)
        _research_refs_match(statement, refs)
        foundation == _SEMANTIC_SET_CORE_DIGEST || throw(ArgumentError("unknown foundation"))
        expected = _research_identity("Conjecture/v1", key, statement, refs)
        id == expected[1] && digest == expected[2] ||
            throw(ArgumentError("invalid conjecture identity"))
        return new(key, name, statement, refs, id, foundation, digest)
    end
end

function _research_text(key::String, name::String)
    !isempty(key) && !isempty(name) && isvalid(key) && isvalid(name) ||
        throw(ArgumentError("invalid declaration text"))
    return nothing
end

function _research_closed(node::Union{FormalTerm,FormalFormula})
    is_portable(node) || throw(ArgumentError("declaration content must be portable"))
    isempty(free_variables(node)) || throw(ArgumentError(
        "declaration content must have no free variables or parameters"))
    semantic_digest(node) # Reject foreign nodes even if a protocol has been extended.
    return nothing
end

function _research_refs_match(node::Union{FormalTerm,FormalFormula}, refs::Tuple)
    all(ref -> ref isa DeclarationRef, refs) || throw(ArgumentError("invalid references"))
    ids = declaration_ids(node)
    ids == Tuple(ref.semantic_id for ref in refs) || throw(ArgumentError(
        "dependency references do not match the formal content"))
    length(unique(refs)) == length(refs) || throw(ArgumentError("duplicate references"))
    return nothing
end

function _research_identity(category::String, key::String,
        node::Union{FormalTerm,FormalFormula}, refs::Tuple)
    content = semantic_digest(node).hex
    values = DeclarationRef[ref for ref in refs]
    return (_declaration_identity(_SEMANTIC_SET_CORE, category, key, content, values),
        _declaration_semantic_digest(_SEMANTIC_SET_CORE, category, key, content, values))
end

_is_set_declaration(::Any) = false

function _check_signature_symbols!(theory::TheorySnapshot, node::_FormalIRNode,
        parameters::Tuple=(), provisional=nothing,
        cache::Dict{String,Any}=Dict{String,Any}())
    if node isa DeclaredConstantTerm
        found = get!(cache, node.semantic_id) do
            lookup(theory, node.semantic_id)
        end
        if found === nothing && provisional !== nothing &&
                _is_set_declaration(provisional) && node.semantic_id == semantic_id(provisional)
            semantic_digest(node) == semantic_digest(formal_symbol(provisional)) ||
                throw(ArgumentError("provisional set symbol mismatch"))
        else
            (found isa Union{ObjectDeclaration,Definition} || _is_set_declaration(found)) ||
                throw(ArgumentError("unknown or non-term declaration reference"))
            expected_kind = _is_set_declaration(found) ? SetKind : ObjectKind
            formal_kind(node) === expected_kind || throw(ArgumentError(
                "declared constant kind does not match admitted declaration"))
        end
    elseif node isa FormalMapSymbol
        _formal_map_signature(node)
        found = get!(cache, node.semantic_id) do
            lookup(theory, node.semantic_id)
        end
        if found === nothing && provisional !== nothing &&
                provisional isa MapDeclaration && node.semantic_id == semantic_id(provisional)
            semantic_digest(node) == semantic_digest(formal_symbol(theory, provisional)) ||
                throw(ArgumentError("provisional map symbol mismatch"))
        else
            found isa MapDeclaration || throw(ArgumentError("unadmitted map symbol"))
            semantic_digest(node) == semantic_digest(formal_symbol(theory, found)) ||
                throw(ArgumentError("map symbol does not match its admission"))
        end
    elseif node isa FormalRelationSymbol
        _formal_relation_signature(node)
        found = get!(cache, node.semantic_id) do
            lookup(theory, node.semantic_id)
        end
        if found === nothing && provisional !== nothing &&
                provisional isa RelationDeclaration && node.semantic_id == semantic_id(provisional)
            semantic_digest(node) == semantic_digest(formal_symbol(theory, provisional)) ||
                throw(ArgumentError("provisional relation symbol mismatch"))
        else
            found isa RelationDeclaration || throw(ArgumentError("unadmitted relation symbol"))
            semantic_digest(node) == semantic_digest(formal_symbol(theory, found)) ||
                throw(ArgumentError("relation symbol does not match its admission"))
        end
    elseif node isa ParameterTerm
        any(parameter -> parameter.semantic_id == node.semantic_id &&
            parameter.kind === node.kind, parameters) ||
            throw(ArgumentError("undeclared formal parameter"))
    end
    if node isa _PhaseFSetTerm
        for child in _phase_f_children(node)
            _check_signature_symbols!(theory, child, parameters, provisional, cache)
        end
        return nothing
    end
    for i in 1:fieldcount(typeof(node))
        value = getfield(node, i)
        value isa _FormalIRNode &&
            _check_signature_symbols!(theory, value, parameters, provisional, cache)
    end
    return nothing
end

_check_research_symbols!(theory::TheorySnapshot, node::_FormalIRNode) =
    _check_signature_symbols!(theory, node)

function _research_refs(theory::TheorySnapshot, node::Union{FormalTerm,FormalFormula})
    _research_closed(node)
    _check_research_symbols!(theory, node)
    refs = DeclarationRef[]
    for id in declaration_ids(node)
        declaration = lookup(theory, id)
        declaration === nothing && throw(ArgumentError("unknown declaration reference: $id"))
        push!(refs, declaration_ref(declaration))
    end
    return Tuple(refs)
end

function _research_declaration(theory::TheorySnapshot, ::Type{T}, category::String,
        key::AbstractString, name::AbstractString,
        node::Union{FormalTerm,FormalFormula}) where {T<:Union{Definition,Axiom,Conjecture}}
    k, n = String(key), String(name)
    _research_text(k, n)
    _contains_semantic_key(theory, k) && throw(DuplicateSemanticKeyError(k))
    refs = _research_refs(theory, node)
    id, digest = _research_identity(category, k, node, refs)
    return T(k, n, node, refs, id, theory.profile.digest,
        digest, _RESEARCH_DECLARATION_SEAL)
end

_research_class(::Definition) = DefinitionChecked
_research_class(::Axiom) = Assumed
_research_class(::Conjecture) = Unverified

_research_category(::Definition) = "Definition/v1"
_research_category(::Axiom) = "Axiom/v1"
_research_category(::Conjecture) = "Conjecture/v1"

_research_node(declaration::Definition) = declaration.body
_research_node(declaration::Union{Axiom,Conjecture}) = declaration.statement

function _research_admission(declaration::Union{Definition,Axiom,Conjecture},
        parent::SemanticDigest)
    reference = declaration_ref(declaration)
    class = _research_class(declaration)
    evidence = _hash_fields("SetSemantics/ResearchAdmission/v1",
        _research_category(declaration), semantic_digest(_research_node(declaration)).hex)
    return AdmissionArtifact(reference, parent, class, evidence,
        _admission_digest(reference, parent, class, evidence),
        _ADMISSION_ARTIFACT_SEAL)
end

_admission_matches(declaration::Union{Definition,Axiom,Conjecture},
    admission::AdmissionArtifact) =
    semantic_digest(admission) == semantic_digest(_research_admission(declaration,
        admission.parent_theory_digest))

function _declaration_digest(declaration::Union{Definition,Axiom,Conjecture})
    node = _research_node(declaration)
    _research_closed(node)
    _research_refs_match(node, declaration.refs)
    id, digest = _research_identity(_research_category(declaration),
        declaration.semantic_key, node, declaration.refs)
    id == declaration.semantic_id || throw(ArgumentError("invalid declaration id"))
    return digest
end

semantic_digest(declaration::Union{Definition,Axiom,Conjecture}) =
    _declaration_digest(declaration)
semantic_key(declaration::Union{Definition,Axiom,Conjecture}) = declaration.semantic_key
display_name(declaration::Union{Definition,Axiom,Conjecture}) = declaration.display_name
semantic_id(declaration::Union{Definition,Axiom,Conjecture}) = declaration.semantic_id
_declaration_foundation(declaration::Union{Definition,Axiom,Conjecture}) =
    declaration.foundation_digest
dependencies(declaration::Union{Definition,Axiom,Conjecture}) = declaration.refs
declaration_ref(declaration::Union{Definition,Axiom,Conjecture}) =
    DeclarationRef(declaration.semantic_id, semantic_digest(declaration))
verification_class(declaration::Union{Definition,Axiom,Conjecture}) =
    _research_class(declaration)
portability(::Union{Definition,Axiom,Conjecture}) = Portable
is_portable(::Union{Definition,Axiom,Conjecture}) = true
formal_symbol(declaration::Definition) = DeclaredConstantTerm(declaration.semantic_id,
    ObjectKind)
definition_body(declaration::Definition) = declaration.body
statement(declaration::Union{Axiom,Conjecture}) = declaration.statement

function _validate_research_parent(theory::TheorySnapshot,
        declaration::Union{Definition,Axiom,Conjecture})
    for ref in declaration.refs
        lookup(theory, ref)
    end
    _check_research_symbols!(theory, _research_node(declaration))
    return nothing
end

_validate_declaration_parent(theory::TheorySnapshot,
    declaration::Union{Definition,Axiom,Conjecture}) =
    _validate_research_parent(theory, declaration)

function extend(theory::TheorySnapshot, declaration::Union{Definition,Axiom,Conjecture})
    _validate_research_parent(theory, declaration)
    return _extend_checked_entry(theory, declaration,
        _research_admission(declaration, theory.digest))
end

function define_object(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, body::FormalTerm)
    formal_kind(body) === ObjectKind || throw(ArgumentError(
        "generic definitions only admit ObjectKind"))
    declaration = _research_declaration(theory, Definition, "Definition/v1",
        key, name, body)
    return extend(theory, declaration), declaration
end

function declare_axiom(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, formula::FormalFormula)
    declaration = _research_declaration(theory, Axiom, "Axiom/v1",
        key, name, formula)
    return extend(theory, declaration), declaration
end

function declare_conjecture(theory::TheorySnapshot, key::AbstractString,
        name::AbstractString, formula::FormalFormula)
    declaration = _research_declaration(theory, Conjecture, "Conjecture/v1",
        key, name, formula)
    return extend(theory, declaration), declaration
end
