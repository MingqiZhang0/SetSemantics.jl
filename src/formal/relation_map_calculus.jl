"""First-class formal map and relation expressions with conservative signatures.

Applications and relation laws elaborate into the existing Phase A–F IR.  The
expression nodes below carry syntax and signatures only; they do not introduce
proof-kernel rules or infer mathematical properties.
"""

struct _MapRelationExpressionSeal end
const _MAP_RELATION_EXPRESSION_SEAL = _MapRelationExpressionSeal()

struct _FormalMapSignature
    source::FormalTerm
    domain::FormalTerm
    target::FormalTerm
    argument_kind::FormalKind
    result_kind::FormalKind
end

struct _FormalRelationSignature
    left::FormalTerm
    right::FormalTerm
    left_kind::FormalKind
    right_kind::FormalKind
end

struct IdentityMapTerm <: FormalTerm
    carrier::FormalTerm
    element_kind::FormalKind
    function IdentityMapTerm(carrier::FormalTerm, element_kind::FormalKind,
            ::_MapRelationExpressionSeal)
        _require_formation_domain(carrier)
        _require_term_kind(element_kind)
        new(carrier, element_kind)
    end
end

struct CompositeMapTerm <: FormalTerm
    after::FormalTerm
    before::FormalTerm
    function CompositeMapTerm(after::FormalTerm, before::FormalTerm,
            ::_MapRelationExpressionSeal)
        _check_map_composition(after, before)
        new(after, before)
    end
end

struct IdentityRelationTerm <: FormalTerm
    carrier::FormalTerm
    element_kind::FormalKind
    function IdentityRelationTerm(carrier::FormalTerm, element_kind::FormalKind,
            ::_MapRelationExpressionSeal)
        _require_formation_domain(carrier)
        _require_term_kind(element_kind)
        new(carrier, element_kind)
    end
end

struct ConverseRelationTerm <: FormalTerm
    relation::FormalTerm
    function ConverseRelationTerm(relation::FormalTerm,
            ::_MapRelationExpressionSeal)
        _formal_relation_signature(relation)
        new(relation)
    end
end

struct CompositeRelationTerm <: FormalTerm
    after::FormalTerm
    before::FormalTerm
    function CompositeRelationTerm(after::FormalTerm, before::FormalTerm,
            ::_MapRelationExpressionSeal)
        _check_relation_composition(after, before)
        new(after, before)
    end
end

struct RestrictedRelationTerm <: FormalTerm
    relation::FormalTerm
    left_subset::FormalTerm
    right_subset::FormalTerm
    function RestrictedRelationTerm(relation::FormalTerm, left_subset::FormalTerm,
            right_subset::FormalTerm, ::_MapRelationExpressionSeal)
        sig = _formal_relation_signature(relation)
        _require_semantic_subset_of(left_subset, sig.left, sig.left_kind)
        _require_semantic_subset_of(right_subset, sig.right, sig.right_kind)
        new(relation, left_subset, right_subset)
    end
end

struct MapGraphRelationTerm <: FormalTerm
    map::FormalTerm
    function MapGraphRelationTerm(map::FormalTerm, ::_MapRelationExpressionSeal)
        _formal_map_signature(map)
        new(map)
    end
end

formal_kind(::IdentityMapTerm) = MapKind
formal_kind(::CompositeMapTerm) = MapKind
formal_kind(::IdentityRelationTerm) = RelationKind
formal_kind(::ConverseRelationTerm) = RelationKind
formal_kind(::CompositeRelationTerm) = RelationKind
formal_kind(::RestrictedRelationTerm) = RelationKind
formal_kind(::MapGraphRelationTerm) = RelationKind

_phase_f_ambient(recipe::_ScopedFullTargetPreimage) =
    _formal_map_signature(recipe.producer).domain
_phase_f_element_kind(recipe::_ScopedFullTargetPreimage) =
    _formal_map_signature(recipe.producer).argument_kind

const _FormalMapExpression = Union{FormalMapSymbol,IdentityMapTerm,CompositeMapTerm}
const _FormalRelationExpression = Union{FormalRelationSymbol,IdentityRelationTerm,
    ConverseRelationTerm,CompositeRelationTerm,RestrictedRelationTerm,
    MapGraphRelationTerm}

_is_phase_g_expression(term::FormalTerm) = term isa Union{IdentityMapTerm,
    CompositeMapTerm,IdentityRelationTerm,ConverseRelationTerm,
    CompositeRelationTerm,RestrictedRelationTerm,MapGraphRelationTerm}
_is_phase_g_expression(::FormalFormula) = false

function _phase_g_children(term::FormalTerm)
    term isa IdentityMapTerm && return (term.carrier,)
    term isa CompositeMapTerm && return (term.after, term.before)
    term isa IdentityRelationTerm && return (term.carrier,)
    term isa ConverseRelationTerm && return (term.relation,)
    term isa CompositeRelationTerm && return (term.after, term.before)
    term isa RestrictedRelationTerm &&
        return (term.relation, term.left_subset, term.right_subset)
    term isa MapGraphRelationTerm && return (term.map,)
    throw(ArgumentError("not a Phase G map/relation expression"))
end

function _phase_g_rebuild(term::FormalTerm, mt)
    term isa IdentityMapTerm && return identity_map(mt(term.carrier);
        element_kind=term.element_kind)
    term isa CompositeMapTerm && return compose_maps(mt(term.after), mt(term.before))
    term isa IdentityRelationTerm && return identity_relation(mt(term.carrier);
        element_kind=term.element_kind)
    term isa ConverseRelationTerm && return converse_relation(mt(term.relation))
    term isa CompositeRelationTerm &&
        return compose_relations(mt(term.after), mt(term.before))
    term isa RestrictedRelationTerm && return restrict_relation(
        mt(term.relation), mt(term.left_subset), mt(term.right_subset))
    term isa MapGraphRelationTerm && return map_graph_relation(mt(term.map))
    throw(ArgumentError("not a Phase G map/relation expression"))
end

function _phase_g_write_digest!(io::IO, term::FormalTerm, depth::Int,
        count::Base.RefValue{Int})
    tag = term isa IdentityMapTerm ? "IdentityMapTerm/v1" :
        term isa CompositeMapTerm ? "CompositeMapTerm/v1" :
        term isa IdentityRelationTerm ? "IdentityRelationTerm/v1" :
        term isa ConverseRelationTerm ? "ConverseRelationTerm/v1" :
        term isa CompositeRelationTerm ? "CompositeRelationTerm/v1" :
        term isa RestrictedRelationTerm ? "RestrictedRelationTerm/v1" :
        term isa MapGraphRelationTerm ? "MapGraphRelationTerm/v1" :
        throw(ArgumentError("not a Phase G map/relation expression"))
    _write_tag!(io, tag)
    if term isa IdentityMapTerm || term isa IdentityRelationTerm
        _write_kind!(io, term.element_kind)
    end
    for child in _phase_g_children(term)
        _write_formal_node!(io, child, depth + 1, count)
    end
    return nothing
end

function _formal_map_signature(map::FormalMapSymbol)
    source = _require_formation_domain(map.source_set)
    domain = _require_formation_domain(map.actual_domain)
    target = _require_formation_domain(map.target_set)
    return _FormalMapSignature(source, domain, target,
        _require_term_kind(map.argument_kind), _require_term_kind(map.result_kind))
end
_formal_map_signature(map::IdentityMapTerm) =
    _FormalMapSignature(map.carrier, map.carrier, map.carrier,
        map.element_kind, map.element_kind)
function _formal_map_signature(map::CompositeMapTerm)
    after = _formal_map_signature(map.after)
    before = _formal_map_signature(map.before)
    _check_map_middle(after, before)
    return _FormalMapSignature(before.source, before.domain, after.target,
        before.argument_kind, after.result_kind)
end
_formal_map_signature(::FormalTerm) = throw(ArgumentError(
    "map operation requires a package-owned formal map expression"))

function _formal_relation_signature(relation::FormalRelationSymbol)
    left = _require_formation_domain(relation.left_set)
    right = _require_formation_domain(relation.right_set)
    return _FormalRelationSignature(left, right,
        _require_term_kind(relation.left_kind), _require_term_kind(relation.right_kind))
end
_formal_relation_signature(relation::IdentityRelationTerm) =
    _FormalRelationSignature(relation.carrier, relation.carrier,
        relation.element_kind, relation.element_kind)
function _formal_relation_signature(relation::ConverseRelationTerm)
    child = _formal_relation_signature(relation.relation)
    return _FormalRelationSignature(child.right, child.left,
        child.right_kind, child.left_kind)
end
function _formal_relation_signature(relation::CompositeRelationTerm)
    after = _formal_relation_signature(relation.after)
    before = _formal_relation_signature(relation.before)
    _check_relation_middle(after, before)
    return _FormalRelationSignature(before.left, after.right,
        before.left_kind, after.right_kind)
end
function _formal_relation_signature(relation::RestrictedRelationTerm)
    sig = _formal_relation_signature(relation.relation)
    _require_semantic_subset_of(relation.left_subset, sig.left, sig.left_kind)
    _require_semantic_subset_of(relation.right_subset, sig.right, sig.right_kind)
    return sig
end
function _formal_relation_signature(relation::MapGraphRelationTerm)
    map = _formal_map_signature(relation.map)
    return _FormalRelationSignature(map.domain, map.target,
        map.argument_kind, map.result_kind)
end
_formal_relation_signature(::FormalTerm) = throw(ArgumentError(
    "relation operation requires a package-owned formal relation expression"))

map_source(map::FormalTerm) = _formal_map_signature(map).source
map_domain(map::FormalTerm) = _formal_map_signature(map).domain
map_target(map::FormalTerm) = _formal_map_signature(map).target
map_argument_kind(map::FormalTerm) = _formal_map_signature(map).argument_kind
map_result_kind(map::FormalTerm) = _formal_map_signature(map).result_kind
relation_left_domain(relation::FormalTerm) = _formal_relation_signature(relation).left
relation_right_domain(relation::FormalTerm) = _formal_relation_signature(relation).right
relation_left_kind(relation::FormalTerm) = _formal_relation_signature(relation).left_kind
relation_right_kind(relation::FormalTerm) = _formal_relation_signature(relation).right_kind

function _check_map_middle(after::_FormalMapSignature, before::_FormalMapSignature)
    _ir_equal(before.target, after.domain) || throw(ArgumentError(
        "map composition requires the inner target to be the exact outer application domain"))
    before.result_kind === after.argument_kind || throw(ArgumentError(
        "map composition has incompatible intermediate element kinds"))
    return nothing
end
function _check_map_composition(after::FormalTerm, before::FormalTerm)
    _check_map_middle(_formal_map_signature(after), _formal_map_signature(before))
end

function _check_relation_middle(after::_FormalRelationSignature,
        before::_FormalRelationSignature)
    _ir_equal(before.right, after.left) || throw(ArgumentError(
        "relation composition requires the exact same middle formation domain"))
    before.right_kind === after.left_kind || throw(ArgumentError(
        "relation composition has incompatible middle element kinds"))
    return nothing
end
function _check_relation_composition(after::FormalTerm, before::FormalTerm)
    _check_relation_middle(_formal_relation_signature(after),
        _formal_relation_signature(before))
end

function _same_map_signature(left::FormalTerm, right::FormalTerm)
    a = _formal_map_signature(left)
    b = _formal_map_signature(right)
    return _ir_equal(a.source, b.source) && _ir_equal(a.domain, b.domain) &&
        _ir_equal(a.target, b.target) && a.argument_kind === b.argument_kind &&
        a.result_kind === b.result_kind
end
function _same_map_action_signature(left::FormalTerm, right::FormalTerm)
    a = _formal_map_signature(left)
    b = _formal_map_signature(right)
    return _ir_equal(a.domain, b.domain) && _ir_equal(a.target, b.target) &&
        a.argument_kind === b.argument_kind && a.result_kind === b.result_kind
end
function _same_relation_signature(left::FormalTerm, right::FormalTerm)
    a = _formal_relation_signature(left)
    b = _formal_relation_signature(right)
    return _ir_equal(a.left, b.left) && _ir_equal(a.right, b.right) &&
        a.left_kind === b.left_kind && a.right_kind === b.right_kind
end

"""The identity map on a core formation domain."""
identity_map(carrier::FormalTerm; element_kind::FormalKind=ObjectKind) =
    IdentityMapTerm(carrier, element_kind, _MAP_RELATION_EXPRESSION_SEAL)

"""Form `after ∘ before`; the intermediate contexts must match exactly."""
compose_maps(after::FormalTerm, before::FormalTerm) =
    CompositeMapTerm(after, before, _MAP_RELATION_EXPRESSION_SEAL)

"""Elaborate a formal map application into the existing atomic map IR."""
function map_apply_term(map::FormalTerm, argument::FormalTerm;
        context::FormationContext=FormationContext())
    _check_scoped_term(map, context.facts)
    sig = _formal_map_signature(map)
    _require_object_term(argument, "map argument")
    formal_kind(argument) === sig.argument_kind || throw(ArgumentError(
        "map argument has the wrong formal kind"))
    requirement = membership_formula(argument, sig.domain)
    retained = _ScopedMapApplication(map, argument, requirement, sig.result_kind)
    if _has_contextual_source_dependencies(retained)
        return retained
    end
    return _lower_scoped_map_application(retained, (), context,
        _ReductionEnvironment((), context))
end

function _apply_map_after_source_validation(map::FormalTerm,
        argument::FormalTerm, context::FormationContext)
    sig = _formal_map_signature(map)
    if map isa IdentityMapTerm
        _check_qualification(_available_formation_facts(context, argument),
            membership_formula(argument, sig.domain), "identity map application")
        return argument
    elseif map isa CompositeMapTerm
        inner = _apply_map_after_source_validation(map.before, argument, context)
        after_signature = _formal_map_signature(map.after)
        required = membership_formula(inner, after_signature.domain)
        facts = _available_formation_facts(context, inner)
        _check_qualification(facts, required, "composite map intermediate")
        next_context = FormationContext((context.facts..., required))
        return _apply_map_after_source_validation(map.after, inner, next_context)
    elseif map isa FormalMapSymbol
        return apply_term(map, argument; context)
    end
    throw(ArgumentError("unsupported formal map expression"))
end

function _lower_scoped_map_application(recipe::_ScopedMapApplication, binders,
        context, environment::_ReductionEnvironment)
    _validate_reduction_source_lexically(recipe, environment)
    actual_binders = _reduction_binder_identities(environment)
    producer = _canonicalize_term(recipe.producer, actual_binders, context, environment)
    argument = _canonicalize_term(recipe.argument, actual_binders, context, environment)
    stored = _canonicalize_formula(recipe.requirement, actual_binders, context,
        environment)
    signature = _formal_map_signature(producer)
    signature.result_kind === recipe.result_kind || throw(ArgumentError(
        "scoped map application result kind no longer matches its producer"))
    expected = membership_formula(argument, signature.domain)
    _ir_equal(stored, expected) || throw(ArgumentError(
        "scoped map application requirement no longer matches its producer and argument"))

    current = _reduction_formation_context(context, binders, environment)
    _validate_canonical_formations(producer, current)
    _validate_canonical_formations(argument, current)
    _validate_canonical_formations(stored, current)
    _check_qualification(_formation_facts(current), expected,
        "map application", structural_terms=(argument,))
    result = _apply_map_after_source_validation(producer, argument, current)
    _validate_canonical_formations(result, current)
    return result
end

"""Formula stating that two exactly signature-compatible maps agree on D."""
function map_extensional_equivalence_formula(left::FormalTerm, right::FormalTerm;
        context::FormationContext=FormationContext())
    _same_map_signature(left, right) || throw(ArgumentError(
        "map extensional equivalence requires exact signature compatibility"))
    sig = _formal_map_signature(left)
    return forall_in(sig.domain; kind=sig.argument_kind, context) do x, xctx
        lx = map_apply_term(left, x; context=xctx)
        rx = map_apply_term(right, x; context=xctx)
        element_equality_formula(sig.target, lx, rx; formation_context=xctx)
    end
end

"""State pointwise agreement for maps with the same domain, target, and kinds.

Unlike full map extensional equivalence, this proposition permits different
ambient source signatures. The map terms themselves retain their complete
structural identities.
"""
function map_action_equivalence_formula(left::FormalTerm, right::FormalTerm;
        context::FormationContext=FormationContext())
    _same_map_action_signature(left, right) || throw(ArgumentError(
        "map action equivalence requires matching application domains, targets, and kinds"))
    sig = _formal_map_signature(left)
    return forall_in(sig.domain; kind=sig.argument_kind, context) do x, xctx
        lx = map_apply_term(left, x; context=xctx)
        rx = map_apply_term(right, x; context=xctx)
        element_equality_formula(sig.target, lx, rx; formation_context=xctx)
    end
end

function _map_respectfulness_formula(map::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    return forall_in(sig.domain; kind=sig.argument_kind, context) do x, xctx
        forall_in(sig.domain; kind=sig.argument_kind, context=xctx) do y, yctx
            fx = map_apply_term(map, x; context=yctx)
            fy = map_apply_term(map, y; context=yctx)
            implies_formula(element_equality_formula(sig.domain, x, y;
                    formation_context=yctx),
                element_equality_formula(sig.target, fx, fy; formation_context=yctx))
        end
    end
end
map_respectfulness_formula(map::Union{IdentityMapTerm,CompositeMapTerm}) =
    _map_respectfulness_formula(map)

function map_injective_formula(map::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    return forall_in(sig.domain; kind=sig.argument_kind, context) do x, xctx
        forall_in(sig.domain; kind=sig.argument_kind, context=xctx) do y, yctx
            fx = map_apply_term(map, x; context=yctx)
            fy = map_apply_term(map, y; context=yctx)
            implies_formula(element_equality_formula(sig.target, fx, fy;
                    formation_context=yctx),
                element_equality_formula(sig.domain, x, y; formation_context=yctx))
        end
    end
end

function map_surjective_formula(map::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    return forall_in(sig.target; kind=sig.result_kind, context) do y, yctx
        exists_in(sig.domain; kind=sig.argument_kind, context=yctx) do x, xctx
            fx = map_apply_term(map, x; context=xctx)
            element_equality_formula(sig.target, fx, y; formation_context=xctx)
        end
    end
end

map_bijective_formula(map::FormalTerm; context::FormationContext=FormationContext()) =
    AndFormula(map_injective_formula(map; context),
        map_surjective_formula(map; context))

map_domain_inclusion_formula(map::FormalTerm) =
    subset_formula(map_domain(map), map_source(map))

_phase_g_top_formula() = ImpliesFormula(BottomFormula(), BottomFormula())

"""Check that a set is the whole core domain or a Phase-F subset over it."""
function _require_semantic_subset_of(set::FormalTerm, ambient::FormalTerm,
        element_kind::FormalKind)
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    if _ir_equal(set, ambient)
        return _semantic_domain(set, element_kind; formation_domain=ambient)
    elseif set isa _BoundedSetTerm
        return _semantic_domain(set, element_kind; formation_domain=ambient)
    elseif set isa PowerSetTerm
        throw(ArgumentError("PowerSet is not a semantic subset of an element domain"))
    end
    throw(ArgumentError("semantic subset must be the core domain or a Phase-F set over it"))
end

"""Return `{x ∈ D | f(x) ∈ subset}` using the Phase-F comprehension calculus."""
function map_preimage_set(map::FormalTerm, subset::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    _require_semantic_subset_of(subset, sig.target, sig.result_kind)
    if _ir_equal(subset, sig.target)
        _check_scoped_term(map, context.facts)
        retained = _ScopedFullTargetPreimage(map, subset)
        if _has_contextual_source_dependencies(retained)
            return retained
        end
        return _lower_scoped_full_target_preimage(retained, (), context,
            _ReductionEnvironment((), context))
    end
    return comprehension_set(sig.domain; element_kind=sig.argument_kind, context) do x, xctx
        value = map_apply_term(map, x; context=xctx)
        set_membership_formula(value, subset; context=xctx)
    end
end

function _source_retaining_preimage(map::FormalTerm, subset::FormalTerm,
        signature::_FormalMapSignature, binders, context,
        environment::_ReductionEnvironment)
    current = _reduction_formation_context(context, binders, environment)
    actual_binders = _reduction_binder_identities(environment)
    variable = _SurfaceVariableTerm(:preimage, signature.argument_kind,
        signature.domain)
    local_fact = membership_formula(variable, signature.domain)
    local_context = _canonicalization_context_under_binder(current, local_fact)
    application = _apply_map_after_source_validation(map, variable, local_context)
    body = set_membership_formula(application, subset; context=local_context)
    local_environment = _reduction_environment_under(
        _reduction_environment_context(environment, local_context),
        variable.identity, variable.kind, local_context)
    canonical_body = _canonicalize_formula(body,
        (variable.identity, actual_binders...), local_context, local_environment)
    result = ComprehensionSetTerm(signature.domain, signature.argument_kind,
        canonical_body, _SET_CALCULUS_SEAL)
    _validate_canonical_formations(result, current)
    return result
end

function _lower_scoped_full_target_preimage(recipe::_ScopedFullTargetPreimage,
        binders, context, environment::_ReductionEnvironment)
    _validate_reduction_source_lexically(recipe, environment)
    actual_binders = _reduction_binder_identities(environment)
    producer = _canonicalize_term(recipe.producer, actual_binders, context,
        environment)
    subset = _canonicalize_term(recipe.subset, actual_binders, context,
        environment)
    signature = _formal_map_signature(producer)
    current = _reduction_formation_context(context, binders, environment)
    _validate_canonical_formations(producer, current)
    _validate_canonical_formations(subset, current)
    _require_semantic_subset_of(subset, signature.target, signature.result_kind)
    if _ir_equal(subset, signature.target)
        result = ComprehensionSetTerm(signature.domain,
            signature.argument_kind, _phase_g_top_formula(), _SET_CALCULUS_SEAL)
        _validate_canonical_formations(result, current)
        return result
    end
    # A transformation may turn a formerly full-target preimage into an
    # ordinary one. Use its complete, currently validated source semantics.
    return _source_retaining_preimage(producer, subset, signature, binders,
        current, environment)
end

"""Return `{y ∈ Y | ∃x ∈ subset, y = f(x)}` over the target formation domain."""
function map_image_set(map::FormalTerm, subset::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    _require_semantic_subset_of(subset, sig.domain, sig.argument_kind)
    return comprehension_set(sig.target; element_kind=sig.result_kind, context) do y, yctx
        exists_in_set(subset, sig.domain; element_kind=sig.argument_kind,
                context=yctx) do x, xctx
            value = map_apply_term(map, x; context=xctx)
            element_equality_formula(sig.target, y, value; formation_context=xctx)
        end
    end
end

map_range_set(map::FormalTerm; context::FormationContext=FormationContext()) =
    map_image_set(map, map_domain(map); context)

"""The fiber over a target-qualified value, built as a preimage of a singleton."""
function map_fiber_set(map::FormalTerm, value::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    formal_kind(value) === sig.result_kind || throw(ArgumentError(
        "fiber value has the wrong formal kind"))
    _check_qualification(_available_formation_facts(context, value),
        membership_formula(value, sig.target), "map fiber value")
    singleton = singleton_set(sig.target, value; context,
        element_kind=sig.result_kind)
    return map_preimage_set(map, singleton; context)
end

"""The formal graph relation on the actual application domain and target."""
map_graph_relation(map::FormalTerm) =
    MapGraphRelationTerm(map, _MAP_RELATION_EXPRESSION_SEAL)

"""The equality relation on a core formation domain."""
identity_relation(carrier::FormalTerm; element_kind::FormalKind=ObjectKind) =
    IdentityRelationTerm(carrier, element_kind, _MAP_RELATION_EXPRESSION_SEAL)

converse_relation(relation::FormalTerm) =
    ConverseRelationTerm(relation, _MAP_RELATION_EXPRESSION_SEAL)

"""Form `after ∘ before`; relation middle endpoints must match exactly."""
compose_relations(after::FormalTerm, before::FormalTerm) =
    CompositeRelationTerm(after, before, _MAP_RELATION_EXPRESSION_SEAL)

"""Restrict relation truth by semantic guards while preserving core endpoints."""
restrict_relation(relation::FormalTerm, left_subset::FormalTerm,
        right_subset::FormalTerm) = RestrictedRelationTerm(relation, left_subset,
        right_subset, _MAP_RELATION_EXPRESSION_SEAL)

function _relation_argument_context(sig::_FormalRelationSignature, left::FormalTerm,
        right::FormalTerm, context)
    _require_object_term(left, "relation left argument")
    _require_object_term(right, "relation right argument")
    formal_kind(left) === sig.left_kind || throw(ArgumentError(
        "relation left argument has the wrong formal kind"))
    formal_kind(right) === sig.right_kind || throw(ArgumentError(
        "relation right argument has the wrong formal kind"))
    if any(_contains_deferred_reduction_source, (left, right))
        # A live contextual source must survive until canonicalization, where
        # its lexical frame and formation requirements can be checked together.
        return context
    end
    facts = _available_formation_facts(context, left, right)
    _check_qualification(facts, membership_formula(left, sig.left),
        "relation left argument")
    _check_qualification(facts, membership_formula(right, sig.right),
        "relation right argument")
    return FormationContext(facts)
end

"""Elaborate a relation expression into existing Formula IR.

The older `relation_formula` remains the atomic `FormalRelationSymbol`
constructor. Composition uses an existential middle binder; converse swaps
arguments; restrictions add Phase-F membership guards.
"""
function relation_holds_formula(relation::FormalTerm, left::FormalTerm,
        right::FormalTerm; context::FormationContext=FormationContext())
    sig = _formal_relation_signature(relation)
    base_context = _relation_argument_context(sig, left, right, context)
    if relation isa FormalRelationSymbol
        return relation_formula(relation, left, right; formation_context=base_context)
    elseif relation isa IdentityRelationTerm
        return element_equality_formula(sig.left, left, right;
            formation_context=base_context)
    elseif relation isa ConverseRelationTerm
        return relation_holds_formula(relation.relation, right, left;
            context=base_context)
    elseif relation isa CompositeRelationTerm
        before_sig = _formal_relation_signature(relation.before)
        return exists_in(before_sig.right; kind=before_sig.right_kind,
                context=base_context) do middle, middle_context
            and_formula(
                relation_holds_formula(relation.before, left, middle;
                    context=middle_context),
                relation_holds_formula(relation.after, middle, right;
                    context=middle_context))
        end
    elseif relation isa RestrictedRelationTerm
        left_guard = set_membership_formula(left, relation.left_subset;
            context=base_context)
        right_guard = set_membership_formula(right, relation.right_subset;
            context=base_context)
        body = relation_holds_formula(relation.relation, left, right;
            context=base_context)
        return AndFormula(left_guard, AndFormula(right_guard, body))
    elseif relation isa MapGraphRelationTerm
        value = map_apply_term(relation.map, left; context=base_context)
        return element_equality_formula(sig.right, right, value;
            formation_context=base_context)
    end
    throw(ArgumentError("unsupported formal relation expression"))
end

function _require_endorelation(relation::FormalTerm)
    sig = _formal_relation_signature(relation)
    _ir_equal(sig.left, sig.right) || throw(ArgumentError(
        "relation property requires an endorelation on one exact formation domain"))
    sig.left_kind === sig.right_kind || throw(ArgumentError(
        "relation property requires matching endpoint element kinds"))
    return sig
end

function relation_extensional_equivalence_formula(left::FormalTerm,
        right::FormalTerm; context::FormationContext=FormationContext())
    _same_relation_signature(left, right) || throw(ArgumentError(
        "relation extensional equivalence requires exact signature compatibility"))
    sig = _formal_relation_signature(left)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        forall_in(sig.right; kind=sig.right_kind, context=xctx) do y, yctx
            iff_formula(relation_holds_formula(left, x, y; context=yctx),
                relation_holds_formula(right, x, y; context=yctx))
        end
    end
end

function relation_reflexive_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _require_endorelation(relation)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        relation_holds_formula(relation, x, x; context=xctx)
    end
end

function relation_symmetric_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _require_endorelation(relation)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        forall_in(sig.left; kind=sig.left_kind, context=xctx) do y, yctx
            implies_formula(relation_holds_formula(relation, x, y; context=yctx),
                relation_holds_formula(relation, y, x; context=yctx))
        end
    end
end

function relation_transitive_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _require_endorelation(relation)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        forall_in(sig.left; kind=sig.left_kind, context=xctx) do y, yctx
            forall_in(sig.left; kind=sig.left_kind, context=yctx) do z, zctx
                implies_formula(and_formula(
                    relation_holds_formula(relation, x, y; context=zctx),
                    relation_holds_formula(relation, y, z; context=zctx)),
                    relation_holds_formula(relation, x, z; context=zctx))
            end
        end
    end
end

function relation_antisymmetric_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _require_endorelation(relation)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        forall_in(sig.left; kind=sig.left_kind, context=xctx) do y, yctx
            implies_formula(and_formula(
                relation_holds_formula(relation, x, y; context=yctx),
                relation_holds_formula(relation, y, x; context=yctx)),
                element_equality_formula(sig.left, x, y; formation_context=yctx))
        end
    end
end

function equivalence_relation_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    return AndFormula(relation_reflexive_formula(relation; context),
        AndFormula(relation_symmetric_formula(relation; context),
            relation_transitive_formula(relation; context)))
end

function relation_right_unique_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_relation_signature(relation)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        forall_in(sig.right; kind=sig.right_kind, context=xctx) do y, yctx
            forall_in(sig.right; kind=sig.right_kind, context=yctx) do z, zctx
                implies_formula(and_formula(
                    relation_holds_formula(relation, x, y; context=zctx),
                    relation_holds_formula(relation, x, z; context=zctx)),
                    element_equality_formula(sig.right, y, z; formation_context=zctx))
            end
        end
    end
end

function relation_left_total_formula(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_relation_signature(relation)
    return forall_in(sig.left; kind=sig.left_kind, context) do x, xctx
        exists_in(sig.right; kind=sig.right_kind, context=xctx) do y, yctx
            relation_holds_formula(relation, x, y; context=yctx)
        end
    end
end

function relation_domain_set(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_relation_signature(relation)
    return comprehension_set(sig.left; element_kind=sig.left_kind, context) do x, xctx
        exists_in(sig.right; kind=sig.right_kind, context=xctx) do y, yctx
            relation_holds_formula(relation, x, y; context=yctx)
        end
    end
end

function relation_range_set(relation::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_relation_signature(relation)
    return comprehension_set(sig.right; element_kind=sig.right_kind, context) do y, yctx
        exists_in(sig.left; kind=sig.left_kind, context=yctx) do x, xctx
            relation_holds_formula(relation, x, y; context=xctx)
        end
    end
end

function map_relation_respectfulness_formula(map::FormalTerm,
        source_relation::FormalTerm, target_relation::FormalTerm;
        context::FormationContext=FormationContext())
    ms = _formal_map_signature(map)
    rs = _formal_relation_signature(source_relation)
    ts = _formal_relation_signature(target_relation)
    _ir_equal(rs.left, ms.domain) && _ir_equal(rs.right, ms.domain) &&
        rs.left_kind === ms.argument_kind && rs.right_kind === ms.argument_kind ||
        throw(ArgumentError("source relation must be an endorelation on the actual map domain"))
    _ir_equal(ts.left, ms.target) && _ir_equal(ts.right, ms.target) &&
        ts.left_kind === ms.result_kind && ts.right_kind === ms.result_kind ||
        throw(ArgumentError("target relation must be an endorelation on the map target"))
    return forall_in(ms.domain; kind=ms.argument_kind, context) do x, xctx
        forall_in(ms.domain; kind=ms.argument_kind, context=xctx) do y, yctx
            fx = map_apply_term(map, x; context=yctx)
            fy = map_apply_term(map, y; context=yctx)
            implies_formula(
                relation_holds_formula(source_relation, x, y; context=yctx),
                relation_holds_formula(target_relation, fx, fy; context=yctx))
        end
    end
end

function quotient_descent_requirements_formula(map::FormalTerm,
        source_relation::FormalTerm, target_relation::FormalTerm;
        context::FormationContext=FormationContext())
    # Validate the full signature before building any obligations.
    map_relation_respectfulness_formula(map, source_relation, target_relation;
        context)
    return AndFormula(equivalence_relation_formula(source_relation; context),
        AndFormula(equivalence_relation_formula(target_relation; context),
            map_relation_respectfulness_formula(map, source_relation,
                target_relation; context)))
end

"""A structural sufficient-condition proposition for preimage respectfulness."""
function map_preimage_respectfulness_formula(map::FormalTerm, subset::FormalTerm;
        context::FormationContext=FormationContext())
    sig = _formal_map_signature(map)
    _require_semantic_subset_of(subset, sig.target, sig.result_kind)
    return forall_in(sig.domain; kind=sig.argument_kind, context) do x, xctx
        forall_in(sig.domain; kind=sig.argument_kind, context=xctx) do y, yctx
            fx = map_apply_term(map, x; context=yctx)
            fy = map_apply_term(map, y; context=yctx)
            implies_formula(element_equality_formula(sig.domain, x, y;
                    formation_context=yctx),
                iff_formula(set_membership_formula(fx, subset; context=yctx),
                    set_membership_formula(fy, subset; context=yctx)))
        end
    end
end

portability(term::IdentityMapTerm) = _combine_portability(term.carrier)
portability(term::CompositeMapTerm) = _combine_portability(term.after, term.before)
portability(term::IdentityRelationTerm) = _combine_portability(term.carrier)
portability(term::ConverseRelationTerm) = _combine_portability(term.relation)
portability(term::CompositeRelationTerm) =
    _combine_portability(term.after, term.before)
portability(term::RestrictedRelationTerm) =
    _combine_portability(term.relation, term.left_subset, term.right_subset)
portability(term::MapGraphRelationTerm) = _combine_portability(term.map)
