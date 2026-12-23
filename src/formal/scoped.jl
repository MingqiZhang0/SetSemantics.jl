"""A local collection of membership hypotheses used only for formation."""
struct FormationContext
    facts::Tuple

    function FormationContext(facts::Tuple=())
        all(fact -> fact isa MembershipFormula, facts) || throw(ArgumentError(
            "formation contexts contain only membership formulas"))
        return new(facts)
    end
end

FormationContext(facts::FormalFormula...) = FormationContext(facts)

"Return a new formation context with one additional scoped membership fact."
function extend_formation_context(context::FormationContext, fact::FormalFormula)
    fact isa MembershipFormula || throw(ArgumentError(
        "only a membership formula can qualify a formal term"))
    return FormationContext((context.facts..., fact))
end

"""Return intrinsic formation dependencies, without conditional structural authority.

Map applications and pairs return an empty `FormationContext`: their conclusions
are derived by consumers only after validating prerequisites in the current
environment. Surface variables retain lexical dependencies requiring enclosure.
"""
formation_context(::FormalTerm) = FormationContext()
formation_context(variable::_SurfaceVariableTerm) = FormationContext(
    membership_formula(variable, variable.binder_domain))

function _available_formation_facts(context, terms::FormalTerm...)
    facts = ()
    if context !== nothing
        context isa FormationContext || throw(ArgumentError(
            "formation_context must be a FormationContext"))
        facts = (facts..., context.facts...)
    end
    for term in terms
        facts = (facts..., _derive_structural_formation(term, facts)...)
    end
    return facts
end

function _formation_facts(context)
    context === nothing && return ()
    context isa FormationContext || throw(ArgumentError(
        "context must be a FormationContext"))
    return Tuple(_canonicalize_formula(fact, ()) for fact in context.facts)
end

function _has_formation_fact(facts, expected::MembershipFormula)
    return any(fact -> _ir_equal(fact, expected), facts)
end

function _check_qualification(facts, fact::MembershipFormula, role::AbstractString;
        structural_terms=())
    derived = ()
    for term in structural_terms
        derived = (derived..., _derive_structural_formation(term, facts)...)
    end
    structurally_qualified = _has_formation_fact(derived, fact)
    (_has_formation_fact(facts, fact) || structurally_qualified) || throw(ArgumentError(
        "$role requires the scoped fact $(fact.element) ∈ $(fact.set)"))
    return nothing
end

struct _ScopedTermSeal end
const _SCOPED_TERM_SEAL = _ScopedTermSeal()

"""A formal map application carrying its required actual-domain membership fact."""
struct MapApplicationTerm <: FormalTerm
    map::FormalMapSymbol
    argument::FormalTerm
    qualification::MembershipFormula
    kind::FormalKind

    function MapApplicationTerm(map::FormalMapSymbol, argument::FormalTerm,
            qualification::MembershipFormula, ::_ScopedTermSeal)
        _require_object_term(argument, "map argument")
        formal_kind(argument) === map.argument_kind || throw(ArgumentError(
            "map argument has the wrong formal kind"))
        _ir_equal(qualification.element, argument) || throw(ArgumentError(
            "map application qualification concerns a different argument"))
        _ir_equal(qualification.set, map.actual_domain) || throw(ArgumentError(
            "map application qualification must use the actual domain"))
        return new(map, argument, qualification, map.result_kind)
    end
end

"""An ordered pair carrying both component-membership formation facts."""
struct PairTerm <: FormalTerm
    product::ProductSetTerm
    first::FormalTerm
    second::FormalTerm
    first_qualification::MembershipFormula
    second_qualification::MembershipFormula
    kind::FormalKind

    function PairTerm(product::ProductSetTerm, first::FormalTerm, second::FormalTerm,
            first_qualification::MembershipFormula,
            second_qualification::MembershipFormula, ::_ScopedTermSeal)
        _require_object_term(first, "first pair component")
        _require_object_term(second, "second pair component")
        _ir_equal(first_qualification.element, first) || throw(ArgumentError(
            "first pair qualification concerns a different element"))
        _ir_equal(second_qualification.element, second) || throw(ArgumentError(
            "second pair qualification concerns a different element"))
        _ir_equal(first_qualification.set, product.left_set) || throw(ArgumentError(
            "first pair qualification must use the left product factor"))
        _ir_equal(second_qualification.set, product.right_set) || throw(ArgumentError(
            "second pair qualification must use the right product factor"))
        return new(product, first, second, first_qualification,
            second_qualification, ObjectKind)
    end
end

_make_map_application(map, argument, qualification) =
    MapApplicationTerm(map, argument, qualification, _SCOPED_TERM_SEAL)
_make_pair(product, first, second, first_qualification, second_qualification) =
    PairTerm(product, first, second, first_qualification, second_qualification,
        _SCOPED_TERM_SEAL)

# Conditional conclusions belong to the current judgment, never syntax alone.
formation_context(::MapApplicationTerm) = FormationContext()
formation_context(::PairTerm) = FormationContext()

# Validate first, then expose this child's conclusion. Recursive qualification
# checks descend strict syntax children; an outer hypothesis cannot skip them.
function _derive_structural_formation(term::FormalTerm, facts)
    _check_scoped_term(term, facts)
    if term isa MapApplicationTerm
        return (membership_formula(term, term.map.target_set),)
    elseif term isa PairTerm
        return (membership_formula(term, term.product),)
    end
    return formation_context(term).facts
end

portability(term::MapApplicationTerm) =
    _combine_portability(term.map, term.argument, term.qualification)
portability(term::PairTerm) = _combine_portability(term.product, term.first,
    term.second, term.first_qualification, term.second_qualification)

"""Form `f(x)` after recursively validating `x` in the current environment.

Membership must use the actual domain. Successful construction stores requirement
metadata, without installing permanent authority; resupply prerequisites at use.
"""
function apply_term(map::FormalMapSymbol, argument::FormalTerm;
        context::FormationContext=FormationContext())
    signature = _formal_map_signature(map)
    _require_object_term(argument, "map argument")
    formal_kind(argument) === signature.argument_kind || throw(ArgumentError(
        "map argument has the wrong formal kind"))
    required = membership_formula(argument, signature.domain)
    facts = _available_formation_facts(context, argument)
    _has_formation_fact(facts, required) || throw(ArgumentError(
        "formal map application requires membership in the map's actual domain"))
    return _make_map_application(map, argument, required)
end

"""Form a pair after recursively validating both components in the current context.

Stored qualifications are requirements. Construction does not install permanent
product-membership authority; subsequent consumers need current prerequisites.
"""
function pair_term(product::ProductSetTerm, first::FormalTerm, second::FormalTerm;
        context::FormationContext=FormationContext())
    first_fact = membership_formula(first, product.left_set)
    second_fact = membership_formula(second, product.right_set)
    facts = _available_formation_facts(context, first, second)
    _has_formation_fact(facts, first_fact) || throw(ArgumentError(
        "pair formation requires membership in the product's left factor"))
    _has_formation_fact(facts, second_fact) || throw(ArgumentError(
        "pair formation requires membership in the product's right factor"))
    return _make_pair(product, first, second, first_fact, second_fact)
end

function _form_element_equality(context::FormalTerm, left::FormalTerm,
        right::FormalTerm, explicit_context)
    _require_kind(context, SetKind, "equality context")
    _require_object_term(left, "left equality term")
    _require_object_term(right, "right equality term")
    formal_kind(left) === formal_kind(right) || throw(ArgumentError(
        "contextual equality endpoints must have the same formal kind"))
    left_fact = membership_formula(left, context)
    right_fact = membership_formula(right, context)
    if !any(_contains_deferred_reduction_source, (left, right))
        facts = _available_formation_facts(explicit_context, left, right)
        _check_qualification(facts, left_fact, "contextual equality left endpoint")
        _check_qualification(facts, right_fact, "contextual equality right endpoint")
    end
    return _make_element_equality(context, left, right, left_fact, right_fact)
end

function _form_relation_formula(relation::FormalRelationSymbol, left::FormalTerm,
        right::FormalTerm, explicit_context)
    signature = _formal_relation_signature(relation)
    _require_object_term(left, "left relation term")
    _require_object_term(right, "right relation term")
    formal_kind(left) === signature.left_kind || throw(ArgumentError(
        "left relation term has the wrong formal kind"))
    formal_kind(right) === signature.right_kind || throw(ArgumentError(
        "right relation term has the wrong formal kind"))
    left_fact = membership_formula(left, signature.left)
    right_fact = membership_formula(right, signature.right)
    if !any(_contains_deferred_reduction_source, (left, right))
        facts = _available_formation_facts(explicit_context, left, right)
        _check_qualification(facts, left_fact, "relation left endpoint")
        _check_qualification(facts, right_fact, "relation right endpoint")
    end
    return _make_relation_formula(relation, left, right, left_fact, right_fact)
end

function _check_scoped_term(term::FormalTerm, facts)
    term isa Union{_ScopedRecipeSet,_ScopedMapApplication} && throw(ArgumentError(
        "unresolved scoped source recipe is not canonical"))
    if term isa MapApplicationTerm
        _check_scoped_term(term.map, facts)
        _check_qualification(facts, term.qualification, "map application";
            structural_terms=(term.argument,))
    elseif term isa PairTerm
        _check_scoped_term(term.product, facts)
        _check_qualification(facts, term.first_qualification, "first pair component";
            structural_terms=(term.first,))
        _check_qualification(facts, term.second_qualification, "second pair component";
            structural_terms=(term.second,))
    elseif term isa FormalMapSymbol
        _formal_map_signature(term)
        _check_scoped_term(term.source_set, facts)
        _check_scoped_term(term.actual_domain, facts)
        _check_scoped_term(term.target_set, facts)
    elseif term isa FormalRelationSymbol
        _formal_relation_signature(term)
        _check_scoped_term(term.left_set, facts)
        _check_scoped_term(term.right_set, facts)
    elseif term isa ProductSetTerm
        _check_scoped_term(term.left_set, facts)
        _check_scoped_term(term.right_set, facts)
    elseif _is_phase_g_expression(term)
        term isa Union{IdentityMapTerm,CompositeMapTerm} ?
            _formal_map_signature(term) : _formal_relation_signature(term)
        foreach(child -> _check_scoped_term(child, facts), _phase_g_children(term))
    elseif term isa _PhaseFSetTerm
        _phase_f_check_scoped!(term, facts)
    end
    return nothing
end

function _check_scoped_formula(formula::FormalFormula, facts)
    formula isa _ScopedMembershipFormula && throw(ArgumentError("unresolved scoped formula is not canonical"))
    check(term) = _check_scoped_term(term, facts)
    if formula isa MembershipFormula
        check(formula.element); check(formula.set)
    elseif formula isa SubsetFormula
        check(formula.subset); check(formula.ambient)
    elseif formula isa ElementEqualityFormula
        _check_qualification(facts, formula.left_qualification,
            "contextual equality left endpoint"; structural_terms=(formula.left,))
        _check_qualification(facts, formula.right_qualification,
            "contextual equality right endpoint"; structural_terms=(formula.right,))
        _check_scoped_formula(formula.left_qualification, facts)
        _check_scoped_formula(formula.right_qualification, facts)
        check(formula.context); check(formula.left); check(formula.right)
    elseif formula isa RelationFormula
        _check_qualification(facts, formula.left_qualification,
            "relation left endpoint"; structural_terms=(formula.left,))
        _check_qualification(facts, formula.right_qualification,
            "relation right endpoint"; structural_terms=(formula.right,))
        _check_scoped_formula(formula.left_qualification, facts)
        _check_scoped_formula(formula.right_qualification, facts)
        check(formula.relation); check(formula.left); check(formula.right)
    elseif formula isa AndFormula || formula isa OrFormula
        _check_scoped_formula(formula.left, facts)
        _check_scoped_formula(formula.right, facts)
    elseif formula isa ImpliesFormula
        _check_scoped_formula(formula.antecedent, facts)
        _check_scoped_formula(formula.consequent, facts)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        check(formula.domain)
        shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
        local_fact = membership_formula(BoundVariableTerm(0, formula.binder_kind),
            _shift_term(formula.domain, 1, 0))
        _check_scoped_formula(formula.body, (local_fact, shifted...))
    end
    return nothing
end

function _validate_canonical_formations(node::_FormalIRNode, context)
    facts = _formation_facts(context)
    if node isa FormalTerm
        _check_scoped_term(node, facts)
    else
        _check_scoped_formula(node, facts)
    end
    return node
end

"""A bundle of propositions stating that contextual equality is an equivalence."""
struct SetoidLawFormulas
    context::FormalTerm
    reflexive::FormalFormula
    symmetric::FormalFormula
    transitive::FormalFormula
end

"""Build reflexivity, symmetry, and transitivity propositions for `=_X`."""
function setoid_law_formulas(context::FormalTerm; element_kind::FormalKind=ObjectKind)
    _require_kind(context, SetKind, "setoid context")
    _require_term_kind(element_kind)
    reflexive = forall_in(context; name=:x, kind=element_kind) do x
        element_equality_formula(context, x, x)
    end
    symmetric = forall_in(context; name=:x, kind=element_kind) do x
        forall_in(context; name=:y, kind=element_kind) do y
            implies_formula(element_equality_formula(context, x, y),
                element_equality_formula(context, y, x))
        end
    end
    transitive = forall_in(context; name=:x, kind=element_kind) do x
        forall_in(context; name=:y, kind=element_kind) do y
            forall_in(context; name=:z, kind=element_kind) do z
                implies_formula(and_formula(
                    element_equality_formula(context, x, y),
                    element_equality_formula(context, y, z)),
                    element_equality_formula(context, x, z))
            end
        end
    end
    return SetoidLawFormulas(context, reflexive, symmetric, transitive)
end

"""State that a formal map respects contextual equality on its actual domain."""
function map_respectfulness_formula(map::FormalMapSymbol)
    _formal_map_signature(map)
    return forall_in(map.actual_domain; name=:x, kind=map.argument_kind) do x
        forall_in(map.actual_domain; name=:x′, kind=map.argument_kind) do x′
            implies_formula(element_equality_formula(map.actual_domain, x, x′),
                element_equality_formula(map.target_set,
                    apply_term(map, x), apply_term(map, x′)))
        end
    end
end

"""State that membership in `subset` is invariant under equality in `ambient`."""
function subset_respectfulness_formula(subset::FormalTerm, ambient::FormalTerm;
        element_kind::FormalKind=ObjectKind)
    _require_kind(subset, SetKind, "subset")
    _require_kind(ambient, SetKind, "ambient set")
    _require_term_kind(element_kind)
    return forall_in(ambient; name=:x, kind=element_kind) do x
        forall_in(ambient; name=:x′, kind=element_kind) do x′
            implies_formula(element_equality_formula(ambient, x, x′),
                iff_formula(membership_formula(x, subset),
                    membership_formula(x′, subset)))
        end
    end
end

"""State that a formal relation respects equality in both endpoint contexts."""
function relation_respectfulness_formula(relation::FormalRelationSymbol)
    _formal_relation_signature(relation)
    return forall_in(relation.left_set; name=:x, kind=relation.left_kind) do x
        forall_in(relation.left_set; name=:x′, kind=relation.left_kind) do x′
            forall_in(relation.right_set; name=:y, kind=relation.right_kind) do y
                forall_in(relation.right_set; name=:y′, kind=relation.right_kind) do y′
                    implies_formula(and_formula(
                        element_equality_formula(relation.left_set, x, x′),
                        element_equality_formula(relation.right_set, y, y′)),
                        iff_formula(relation_formula(relation, x, y),
                            relation_formula(relation, x′, y′)))
                end
            end
        end
    end
end

"""Query contextual element equivalence. The generic runtime answer is conservative."""
equal_in(a, b, context) = Judgment(Unknown; provenance=
    "no contextual element-equality provider for this context")

function equal_in(a::EquivalenceClass, b::EquivalenceClass, Q::QuotientSet)
    left_membership = membership(a, Q)
    right_membership = membership(b, Q)
    if is_denied(left_membership) || is_denied(right_membership) ||
            is_not_applicable(left_membership) || is_not_applicable(right_membership)
        return Judgment(NotApplicable; provenance=
            "quotient equality requires both classes to belong to the requested quotient")
    elseif is_unknown(left_membership) || is_unknown(right_membership)
        return Judgment(Unknown; provenance=
            "quotient class membership in the requested context is unresolved")
    end
    return _under_assumptions(same_class(a, b), left_membership, right_membership)
end
