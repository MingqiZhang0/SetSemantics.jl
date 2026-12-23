# Phase E bridge substrate: session-local runtime interpretations of an exact
# formal TheorySnapshot. Bridge state is evidence plumbing, never proof.

"""Raised when no runtime binding exists for a formal denotation."""
struct MissingRuntimeBindingError <: Exception
    semantic_id::String
end

"""Raised when a binding category does not match the resolved declaration."""
struct RuntimeBindingKindError <: Exception
    category
    semantic_id::String
    declaration::AbstractDeclaration
end

"""Raised when a formal reference does not resolve in the interpretation's exact theory ancestry."""
struct RuntimeBindingTheoryError <: Exception
    semantic_id::String
    theory::SemanticDigest
end

"""Raised when a binding duplicates an existing one or a structural check refutes it."""
struct RuntimeBindingConflictError <: Exception
    semantic_id::String
    detail::String
end

"""Raised when runtime realization or evaluation cannot proceed as configured."""
struct RuntimeEvaluationError <: Exception
    detail::String
end

Base.showerror(io::IO, error::MissingRuntimeBindingError) = print(io,
    "no runtime binding is configured for formal denotation ", error.semantic_id)
Base.showerror(io::IO, error::RuntimeBindingKindError) = print(io,
    "runtime binding category ", error.category,
    " does not match declaration ", error.semantic_id,
    " of type ", typeof(error.declaration))
Base.showerror(io::IO, error::RuntimeBindingTheoryError) = print(io,
    "formal denotation ", error.semantic_id,
    " does not resolve in the interpretation's exact theory ancestry ",
    error.theory)
Base.showerror(io::IO, error::RuntimeBindingConflictError) = print(io,
    "runtime binding conflict for ", error.semantic_id, ": ", error.detail)
Base.showerror(io::IO, error::RuntimeEvaluationError) = print(io,
    "runtime bridge evaluation error: ", error.detail)

"""The denotational role a runtime binding claims for a formal declaration."""
@enum RuntimeBindingCategory::UInt8 begin
    ObjectBinding
    SetBinding
    MapBinding
    RelationBinding
end

mutable struct _RuntimeHandleIdentity end

# A package-owned capability for constructing validated bridge artifacts.
mutable struct _BridgeArtifactSeal end
const _BRIDGE_ARTIFACT_SEAL = _BridgeArtifactSeal()
_require_bridge_seal(seal::_BridgeArtifactSeal) =
    seal === _BRIDGE_ARTIFACT_SEAL || throw(ArgumentError("invalid bridge artifact seal"))

"""
    RuntimeHandle(value)

A session-local nominal handle around a Julia runtime object. Its identity is
local software identity only; it is not mathematical semantic identity and is
never derived from `objectid`, `repr`, `hash`, or Julia `==` of the wrapped
value. The same raw runtime object may be wrapped by separate handles and may
appear in separate interpretations without implying any mathematical
identification.
"""
struct RuntimeHandle{V}
    value::V
    identity::_RuntimeHandleIdentity
end

RuntimeHandle(value) = RuntimeHandle(value, _RuntimeHandleIdentity())

"""Return the raw Julia object carried by a runtime handle."""
runtime_value(handle::RuntimeHandle) = handle.value

portability(::RuntimeHandle) = SessionLocal
is_portable(::RuntimeHandle) = false

"""
    RuntimeBinding

An explicit, session-local interpretation assumption binding one formal
`DeclarationRef` to one `RuntimeHandle` under a declared
`RuntimeBindingCategory`. A binding is not a theorem, an axiom, or any other
formal proof artifact, even when structural checks affirm endpoint metadata.
"""
struct RuntimeBinding
    reference::DeclarationRef
    category::RuntimeBindingCategory
    handle::RuntimeHandle

    function RuntimeBinding(reference::DeclarationRef,
            category::RuntimeBindingCategory, handle::RuntimeHandle,
            seal::_BridgeArtifactSeal)
        _require_bridge_seal(seal)
        return new(reference, category, handle)
    end
end

"""Return the formal declaration reference a binding interprets."""
formal_ref(binding::RuntimeBinding) = binding.reference

"""Return the runtime handle a binding assigns to its formal denotation."""
runtime_handle(binding::RuntimeBinding) = binding.handle

"""Return the denotational category claimed by a binding."""
binding_category(binding::RuntimeBinding) = binding.category

portability(::RuntimeBinding) = SessionLocal
is_portable(::RuntimeBinding) = false

mutable struct _RuntimeInterpretationIdentity end

"""
    RuntimeInterpretation(theory::TheorySnapshot)

An explicit, immutable, session-local interpretation of admitted formal
mathematical symbols by runtime Julia objects within one exact
`TheorySnapshot`. Interpretations are persistent: `assume_*_binding` returns a
new interpretation rather than mutating an existing one, and there is no
package-global or task-local current interpretation. An interpretation is
evidence plumbing; it does not alter the theory's semantic identity and it is
not portable.
"""
struct RuntimeInterpretation
    theory::TheorySnapshot
    bindings::Tuple{Vararg{RuntimeBinding}}
    identity::_RuntimeInterpretationIdentity

    function RuntimeInterpretation(theory::TheorySnapshot,
            bindings::Tuple{Vararg{RuntimeBinding}},
            identity::_RuntimeInterpretationIdentity, seal::_BridgeArtifactSeal)
        _require_bridge_seal(seal)
        return new(theory, bindings, identity)
    end
end

function RuntimeInterpretation(theory::TheorySnapshot)
    return RuntimeInterpretation(theory, (), _RuntimeInterpretationIdentity(),
        _BRIDGE_ARTIFACT_SEAL)
end

"""Return the exact theory snapshot an interpretation is bound to."""
interpretation_theory(interpretation::RuntimeInterpretation) = interpretation.theory

"""Return the explicit runtime bindings recorded in an interpretation."""
bindings(interpretation::RuntimeInterpretation) = interpretation.bindings

theory_digest(interpretation::RuntimeInterpretation) =
    theory_digest(interpretation.theory)

portability(::RuntimeInterpretation) = SessionLocal
is_portable(::RuntimeInterpretation) = false

function _find_binding(interpretation::RuntimeInterpretation, reference::DeclarationRef)
    for binding in interpretation.bindings
        binding.reference == reference && return binding
    end
    return nothing
end

function _resolve_denotation(interpretation::RuntimeInterpretation, semantic_id::String)
    declaration = lookup(interpretation.theory, semantic_id)
    declaration === nothing && throw(RuntimeBindingTheoryError(
        semantic_id, theory_digest(interpretation.theory)))
    return declaration
end

"""
    runtime_binding(interpretation, reference)

Return the explicit binding recorded for a formal declaration reference, or
throw `MissingRuntimeBindingError`. A missing binding is a configuration
problem, never a mathematical `Denied` or `NotApplicable` result.
"""
function runtime_binding(interpretation::RuntimeInterpretation, reference::DeclarationRef)
    binding = _find_binding(interpretation, reference)
    binding === nothing && throw(MissingRuntimeBindingError(reference.semantic_id))
    return binding
end

runtime_binding(interpretation::RuntimeInterpretation, declaration::AbstractDeclaration) =
    runtime_binding(interpretation, declaration_ref(declaration))

"""Return the raw runtime value bound to a formal declaration."""
runtime_value(interpretation::RuntimeInterpretation, reference) =
    runtime_value(runtime_handle(runtime_binding(interpretation, reference)))

function _expected_binding_declaration(category::RuntimeBindingCategory, declaration)
    if category === ObjectBinding
        return declaration isa Union{ObjectDeclaration,Definition}
    elseif category === SetBinding
        return declaration isa SetDeclaration
    elseif category === MapBinding
        return declaration isa MapDeclaration
    elseif category === RelationBinding
        return declaration isa RelationDeclaration
    end
    return false
end

"""
    assume_binding(interpretation, category, reference, value)

Record an explicit interpretation assumption that the formal denotation
`reference` is realized by the runtime object `value`, returning the extended
interpretation and the new binding. The reference must resolve in the
interpretation's exact theory ancestry and its declaration category must match;
binding the same reference twice is rejected. A binding created this way is an
assumption of the session-local interpretation only; it is not a formal axiom
and it never proves that the runtime object mathematically realizes the formal
symbol.
"""
function assume_binding(interpretation::RuntimeInterpretation,
        category::RuntimeBindingCategory, reference::DeclarationRef, value)
    declaration = try
        lookup(interpretation.theory, reference)
    catch error
        error isa UnknownDeclarationReferenceError ||
            rethrow()
        throw(RuntimeBindingTheoryError(reference.semantic_id,
            theory_digest(interpretation.theory)))
    end
    _expected_binding_declaration(category, declaration) ||
        throw(RuntimeBindingKindError(category, reference.semantic_id, declaration))
    _find_binding(interpretation, reference) === nothing ||
        throw(RuntimeBindingConflictError(reference.semantic_id,
            "the formal denotation is already bound in this interpretation"))
    handle = value isa RuntimeHandle ? value : RuntimeHandle(value)
    binding = RuntimeBinding(reference, category, handle, _BRIDGE_ARTIFACT_SEAL)
    extended = RuntimeInterpretation(interpretation.theory,
        (interpretation.bindings..., binding), _RuntimeInterpretationIdentity(),
        _BRIDGE_ARTIFACT_SEAL)
    return extended, binding
end

assume_binding(interpretation::RuntimeInterpretation,
        category::RuntimeBindingCategory, declaration::AbstractDeclaration, value) =
    assume_binding(interpretation, category, declaration_ref(declaration), value)

"""Assume that a formal object symbol is realized by a runtime value."""
assume_object_binding(interpretation::RuntimeInterpretation, declaration_or_ref, value) =
    assume_binding(interpretation, ObjectBinding, declaration_or_ref, value)

"""Assume that a formal set symbol is realized by a runtime set provider."""
assume_set_binding(interpretation::RuntimeInterpretation, declaration_or_ref, value) =
    assume_binding(interpretation, SetBinding, declaration_or_ref, value)

"""Assume that a formal map symbol is realized by a runtime map provider."""
assume_map_binding(interpretation::RuntimeInterpretation, declaration_or_ref, value) =
    assume_binding(interpretation, MapBinding, declaration_or_ref, value)

"""Assume that a formal relation symbol is realized by a runtime relation provider."""
assume_relation_binding(interpretation::RuntimeInterpretation, declaration_or_ref, value) =
    assume_binding(interpretation, RelationBinding, declaration_or_ref, value)

function _binding_for(interpretation::RuntimeInterpretation, semantic_id::String, used)
    declaration = _resolve_denotation(interpretation, semantic_id)
    binding = _find_binding(interpretation, declaration_ref(declaration))
    binding === nothing && throw(MissingRuntimeBindingError(semantic_id))
    used !== nothing && push!(used, binding)
    return binding
end

function _endpoint_binding_value(interpretation::RuntimeInterpretation,
        reference::DeclarationRef)
    binding = _find_binding(interpretation, reference)
    binding === nothing && throw(MissingRuntimeBindingError(reference.semantic_id))
    binding.category === SetBinding || throw(RuntimeBindingKindError(
        SetBinding, reference.semantic_id,
        _resolve_denotation(interpretation, reference.semantic_id)))
    return runtime_value(runtime_handle(binding))
end

"""
    check_binding(interpretation, binding)::Judgment

Check local structural consistency between a bound runtime object and the
formal signature it is assumed to interpret. For map and relation bindings the
runtime endpoint metadata (`source`/`domain`/`target` or
`left_endpoint`/`right_endpoint`) is compared with the runtime sets bound to
the formal endpoints using `same_context`. An `Affirmed` result validates only
local structural consistency; it does not prove that the runtime object
mathematically realizes the formal declaration. Object and set bindings have no
structural check and yield `NotApplicable`.
"""
function check_binding(interpretation::RuntimeInterpretation, binding::RuntimeBinding)
    stored = _find_binding(interpretation, binding.reference)
    (stored === binding || (stored !== nothing &&
        stored.category === binding.category &&
        stored.handle.identity === binding.handle.identity)) ||
        throw(RuntimeBindingConflictError(binding.reference.semantic_id,
            "binding does not belong to this interpretation"))
    if binding.category === ObjectBinding || binding.category === SetBinding
        return Judgment(NotApplicable; provenance=
            "no structural binding check exists for this binding category")
    end
    declaration = lookup(interpretation.theory, binding.reference)
    value = runtime_value(runtime_handle(binding))
    if binding.category === MapBinding
        declaration isa MapDeclaration || throw(RuntimeBindingKindError(
            MapBinding, binding.reference.semantic_id, declaration))
        source_identity = same_context(source(value),
            _endpoint_binding_value(interpretation, declaration.source_ref))
        domain_identity = same_context(domain(value),
            _endpoint_binding_value(interpretation, declaration.domain_ref))
        target_identity = same_context(target(value),
            _endpoint_binding_value(interpretation, declaration.target_ref))
        return _conjoin_requirements(source_identity,
            _conjoin_requirements(domain_identity, target_identity))
    elseif binding.category === RelationBinding
        declaration isa RelationDeclaration || throw(RuntimeBindingKindError(
            RelationBinding, binding.reference.semantic_id, declaration))
        left_identity = same_context(left_endpoint(value),
            _endpoint_binding_value(interpretation, declaration.left_ref))
        right_identity = same_context(right_endpoint(value),
            _endpoint_binding_value(interpretation, declaration.right_ref))
        return _conjoin_requirements(left_identity, right_identity)
    end
    return Judgment(NotApplicable; provenance="unknown binding category")
end

function _assume_checked_binding(interpretation::RuntimeInterpretation,
        category::RuntimeBindingCategory, declaration_or_ref, value)
    extended, binding = assume_binding(interpretation, category,
        declaration_or_ref, value)
    structural = check_binding(extended, binding)
    is_affirmed(structural) || throw(RuntimeBindingConflictError(
        binding.reference.semantic_id,
        "structural binding check is not affirmed: $structural"))
    return extended, binding
end

"""
    checked_map_binding(interpretation, declaration_or_ref, value)

Like `assume_map_binding`, but require the structural endpoint check to be
`Affirmed`. A `Denied` or `Unknown` structural check rejects the binding; an
explicit `assume_map_binding` remains available when the user accepts the
interpretation assumption without affirmed endpoint metadata.
"""
checked_map_binding(interpretation::RuntimeInterpretation, declaration_or_ref, value) =
    _assume_checked_binding(interpretation, MapBinding, declaration_or_ref, value)

"""
    checked_relation_binding(interpretation, declaration_or_ref, value)

Like `assume_relation_binding`, but require the structural endpoint check to be
`Affirmed`. A `Denied` or `Unknown` structural check rejects the binding.
"""
checked_relation_binding(interpretation::RuntimeInterpretation, declaration_or_ref, value) =
    _assume_checked_binding(interpretation, RelationBinding, declaration_or_ref, value)
