"""Bounded, portable syntax for the formal set calculus."""
abstract type _BoundedSetTerm <: FormalTerm end

struct _SetCalculusSeal end
const _SET_CALCULUS_SEAL = _SetCalculusSeal()

function _set_ambient(ambient::FormalTerm, element_kind::FormalKind)
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    return nothing
end

struct EmptySetTerm <: _BoundedSetTerm
    ambient::FormalTerm
    element_kind::FormalKind
    kind::FormalKind
    function EmptySetTerm(ambient::FormalTerm, element_kind::FormalKind,
            ::_SetCalculusSeal)
        _set_ambient(ambient, element_kind)
        new(ambient, element_kind, SetKind)
    end
end

struct SingletonSetTerm <: _BoundedSetTerm
    ambient::FormalTerm
    element::FormalTerm
    element_kind::FormalKind
    qualification::MembershipFormula
    kind::FormalKind
    function SingletonSetTerm(ambient::FormalTerm, element::FormalTerm,
            element_kind::FormalKind, qualification::MembershipFormula,
            ::_SetCalculusSeal)
        _set_ambient(ambient, element_kind)
        formal_kind(element) === element_kind || throw(ArgumentError("singleton element kind mismatch"))
        _ir_equal(qualification, membership_formula(element, ambient)) ||
            throw(ArgumentError("singleton qualification mismatch"))
        new(ambient, element, element_kind, qualification, SetKind)
    end
end

struct FiniteSetTerm <: _BoundedSetTerm
    ambient::FormalTerm
    elements::Tuple
    element_kind::FormalKind
    qualifications::Tuple
    kind::FormalKind
    function FiniteSetTerm(ambient::FormalTerm, elements::Tuple,
            element_kind::FormalKind, qualifications::Tuple,
            ::_SetCalculusSeal)
        _set_ambient(ambient, element_kind)
        isempty(elements) && throw(ArgumentError("an empty finite set uses EmptySetTerm"))
        length(elements) == length(qualifications) || throw(ArgumentError("finite set qualification count mismatch"))
        all(x -> x isa FormalTerm && formal_kind(x) === element_kind, elements) ||
            throw(ArgumentError("finite set element kind mismatch"))
        for (element, qualification) in zip(elements, qualifications)
            qualification isa MembershipFormula &&
                _ir_equal(qualification, membership_formula(element, ambient)) ||
                throw(ArgumentError("finite set qualification mismatch"))
        end
        new(ambient, elements, element_kind, qualifications, SetKind)
    end
end

struct ComprehensionSetTerm <: _BoundedSetTerm
    ambient::FormalTerm
    element_kind::FormalKind
    body::FormalFormula
    kind::FormalKind
    function ComprehensionSetTerm(ambient::FormalTerm, element_kind::FormalKind,
            body::FormalFormula, ::_SetCalculusSeal)
        _set_ambient(ambient, element_kind)
        _check_bound_kinds(body, (element_kind,))
        new(ambient, element_kind, body, SetKind)
    end
end

struct PowerSetTerm <: FormalTerm
    base::FormalTerm
    element_kind::FormalKind
    kind::FormalKind
    function PowerSetTerm(base::FormalTerm, element_kind::FormalKind,
            ::_SetCalculusSeal)
        _set_ambient(base, element_kind)
        new(base, element_kind, SetKind)
    end
end

for name in (:UnionSetTerm, :IntersectionSetTerm, :DifferenceSetTerm,
        :SymmetricDifferenceSetTerm)
    @eval struct $name <: _BoundedSetTerm
        ambient::FormalTerm
        left::FormalTerm
        right::FormalTerm
        element_kind::FormalKind
        kind::FormalKind
        function $name(ambient::FormalTerm, left::FormalTerm, right::FormalTerm,
                element_kind::FormalKind, ::_SetCalculusSeal)
            _set_ambient(ambient, element_kind)
            _require_kind(left, SetKind, "left set operand")
            _require_kind(right, SetKind, "right set operand")
            new(ambient, left, right, element_kind, SetKind)
        end
    end
end

struct ComplementSetTerm <: _BoundedSetTerm
    ambient::FormalTerm
    operand::FormalTerm
    element_kind::FormalKind
    kind::FormalKind
    function ComplementSetTerm(ambient::FormalTerm, operand::FormalTerm,
            element_kind::FormalKind, ::_SetCalculusSeal)
        _set_ambient(ambient, element_kind)
        _require_kind(operand, SetKind, "complement operand")
        new(ambient, operand, element_kind, SetKind)
    end
end

struct FormalSetFamily
    index_set::FormalTerm
    index_kind::FormalKind
    ambient::FormalTerm
    element_kind::FormalKind
    body::FormalTerm
    function FormalSetFamily(index_set::FormalTerm, index_kind::FormalKind,
            ambient::FormalTerm, element_kind::FormalKind, body::FormalTerm,
            ::_SetCalculusSeal)
        _semantic_domain(index_set, index_kind)
        _set_ambient(ambient, element_kind)
        _require_term_kind(index_kind)
        _require_kind(body, SetKind, "family body")
        _check_bound_term_kinds(body, (index_kind,))
        new(index_set, index_kind, ambient, element_kind, body)
    end
end

function Base.:(==)(left::FormalSetFamily, right::FormalSetFamily)
    return _ir_equal(left.index_set, right.index_set) &&
        left.index_kind === right.index_kind &&
        _ir_equal(left.ambient, right.ambient) &&
        left.element_kind === right.element_kind &&
        _ir_equal(left.body, right.body)
end
Base.isequal(left::FormalSetFamily, right::FormalSetFamily) = left == right
Base.hash(family::FormalSetFamily, h::UInt) =
    hash(family.body, hash(family.element_kind,
        hash(family.ambient, hash(family.index_kind,
            hash(family.index_set, h)))))

portability(family::FormalSetFamily) = _combine_portability(
    family.index_set, family.ambient, family.body)
is_portable(family::FormalSetFamily) = portability(family) === Portable

for name in (:IndexedUnionSetTerm, :IndexedIntersectionSetTerm)
    @eval struct $name <: _BoundedSetTerm
        family::FormalSetFamily
        kind::FormalKind
        $name(family::FormalSetFamily, ::_SetCalculusSeal) = new(family, SetKind)
    end
end

empty_set(ambient::FormalTerm; element_kind::FormalKind=ObjectKind) =
    EmptySetTerm(ambient, element_kind, _SET_CALCULUS_SEAL)

function singleton_set(ambient::FormalTerm, element::FormalTerm;
        context::FormationContext=FormationContext(),
        element_kind::FormalKind=formal_kind(element))
    qualification = membership_formula(element, ambient)
    _check_qualification(_available_formation_facts(context, element), qualification,
        "singleton element")
    return SingletonSetTerm(ambient, element, element_kind, qualification,
        _SET_CALCULUS_SEAL)
end

function finite_set(ambient::FormalTerm, elements::FormalTerm...;
        context::FormationContext=FormationContext(), element_kind::FormalKind=ObjectKind)
    isempty(elements) && return empty_set(ambient; element_kind)
    qualifications = map(element -> membership_formula(element, ambient), elements)
    for (element, qualification) in zip(elements, qualifications)
        _check_qualification(_available_formation_facts(context, element),
            qualification, "finite set element")
    end
    return FiniteSetTerm(ambient, elements, element_kind, qualifications,
        _SET_CALCULUS_SEAL)
end

power_set(base::FormalTerm; element_kind::FormalKind=ObjectKind) =
    PowerSetTerm(base, element_kind, _SET_CALCULUS_SEAL)

union_set(ambient::FormalTerm, left::FormalTerm, right::FormalTerm;
    element_kind::FormalKind=ObjectKind) = UnionSetTerm(ambient, left, right,
    element_kind, _SET_CALCULUS_SEAL)
intersection_set(ambient::FormalTerm, left::FormalTerm, right::FormalTerm;
    element_kind::FormalKind=ObjectKind) = IntersectionSetTerm(ambient, left, right,
    element_kind, _SET_CALCULUS_SEAL)
difference_set(ambient::FormalTerm, left::FormalTerm, right::FormalTerm;
    element_kind::FormalKind=ObjectKind) = DifferenceSetTerm(ambient, left, right,
    element_kind, _SET_CALCULUS_SEAL)
complement_set(ambient::FormalTerm, operand::FormalTerm;
    element_kind::FormalKind=ObjectKind) = ComplementSetTerm(ambient, operand,
    element_kind, _SET_CALCULUS_SEAL)
symmetric_difference_set(ambient::FormalTerm, left::FormalTerm, right::FormalTerm;
    element_kind::FormalKind=ObjectKind) = SymmetricDifferenceSetTerm(ambient, left,
    right, element_kind, _SET_CALCULUS_SEAL)

indexed_union(family::FormalSetFamily) = IndexedUnionSetTerm(family, _SET_CALCULUS_SEAL)
indexed_intersection(family::FormalSetFamily) = IndexedIntersectionSetTerm(family, _SET_CALCULUS_SEAL)

_phase_f_ambient(term::_BoundedSetTerm) = getfield(term, :ambient)
_phase_f_ambient(term::Union{IndexedUnionSetTerm,IndexedIntersectionSetTerm}) = term.family.ambient
_phase_f_element_kind(term::_BoundedSetTerm) = getfield(term, :element_kind)
_phase_f_element_kind(term::Union{IndexedUnionSetTerm,IndexedIntersectionSetTerm}) = term.family.element_kind
const _AtomicSetDomain = Union{ParameterTerm,DeclaredConstantTerm,
    RuntimeConstantTerm,BoundVariableTerm,_SurfaceVariableTerm,ProductSetTerm}

function _check_semantic_set_domain(set::FormalTerm)
    set isa PowerSetTerm && throw(ArgumentError(
        "PowerSet is unsupported as a semantic quantifier domain"))
    set isa _BoundedSetTerm || set isa _ScopedRecipeSet || set isa _AtomicSetDomain || throw(ArgumentError(
        "unknown semantic quantifier domain; use core forall_in/exists_in explicitly"))
    return nothing
end

function _phase_f_rebuild(term::_BoundedSetTerm, mt, mf, depth)
    seal = _SET_CALCULUS_SEAL
    if term isa EmptySetTerm
        return EmptySetTerm(mt(term.ambient, depth), term.element_kind, seal)
    elseif term isa SingletonSetTerm
        return SingletonSetTerm(mt(term.ambient, depth), mt(term.element, depth),
            term.element_kind, mf(term.qualification, depth), seal)
    elseif term isa FiniteSetTerm
        return FiniteSetTerm(mt(term.ambient, depth),
            map(x -> mt(x, depth), term.elements), term.element_kind,
            map(x -> mf(x, depth), term.qualifications), seal)
    elseif term isa ComprehensionSetTerm
        return ComprehensionSetTerm(mt(term.ambient, depth), term.element_kind,
            mf(term.body, depth + 1), seal)
    elseif term isa UnionSetTerm
        return UnionSetTerm(mt(term.ambient, depth), mt(term.left, depth),
            mt(term.right, depth), term.element_kind, seal)
    elseif term isa IntersectionSetTerm
        return IntersectionSetTerm(mt(term.ambient, depth), mt(term.left, depth),
            mt(term.right, depth), term.element_kind, seal)
    elseif term isa DifferenceSetTerm
        return DifferenceSetTerm(mt(term.ambient, depth), mt(term.left, depth),
            mt(term.right, depth), term.element_kind, seal)
    elseif term isa SymmetricDifferenceSetTerm
        return SymmetricDifferenceSetTerm(mt(term.ambient, depth), mt(term.left, depth),
            mt(term.right, depth), term.element_kind, seal)
    elseif term isa ComplementSetTerm
        return ComplementSetTerm(mt(term.ambient, depth), mt(term.operand, depth),
            term.element_kind, seal)
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        family = term.family
        mapped = FormalSetFamily(mt(family.index_set, depth), family.index_kind,
            mt(family.ambient, depth), family.element_kind,
            mt(family.body, depth + 1), seal)
        return typeof(term)(mapped, seal)
    end
    throw(ArgumentError("unknown bounded set term"))
end

function _phase_f_children(term::_BoundedSetTerm)
    if term isa EmptySetTerm
        return (term.ambient,)
    elseif term isa SingletonSetTerm
        return (term.ambient, term.element, term.qualification)
    elseif term isa FiniteSetTerm
        return (term.ambient, term.elements..., term.qualifications...)
    elseif term isa ComprehensionSetTerm
        return (term.ambient, term.body)
    elseif term isa ComplementSetTerm
        return (term.ambient, term.operand)
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        return (term.family.index_set, term.family.ambient, term.family.body)
    end
    return (term.ambient, term.left, term.right)
end

_phase_f_rebuild(term::PowerSetTerm, mt, mf, depth) =
    PowerSetTerm(mt(term.base, depth), term.element_kind, _SET_CALCULUS_SEAL)
_phase_f_children(term::PowerSetTerm) = (term.base,)

const _PhaseFSetTerm = Union{_BoundedSetTerm,PowerSetTerm}
portability(term::_PhaseFSetTerm) = _combine_portability(_phase_f_children(term)...)

_is_phase_f_semantic_set(term::FormalTerm) = term isa _PhaseFSetTerm

function _is_core_formation_domain(term::FormalTerm)
    formal_kind(term) === SetKind || return false
    if term isa ProductSetTerm
        return _is_core_formation_domain(term.left_set) &&
            _is_core_formation_domain(term.right_set)
    end
    # Formation authority belongs to the core atomic domains. A product gets
    # that authority only by recursively inheriting it from both factors.
    # Semantic Phase-F sets and SetKind map results remain terms, not domains.
    return term isa Union{BoundVariableTerm,ParameterTerm,DeclaredConstantTerm,
        RuntimeConstantTerm,_SurfaceVariableTerm}
end

function _require_formation_domain(term::FormalTerm)
    _require_kind(term, SetKind, "formation domain")
    _is_phase_f_semantic_set(term) && throw(ArgumentError(
        "a Phase-F semantic set cannot be used as a formation domain; use its core ambient"))
    term isa MapApplicationTerm && throw(ArgumentError(
        "a SetKind map application is a term, not a core formation domain"))
    term isa ProductSetTerm && !_is_core_formation_domain(term) && throw(ArgumentError(
        "every product factor must recursively be a core formation domain"))
    _is_core_formation_domain(term) || throw(ArgumentError(
        "term is not a core formation domain"))
    return term
end

struct _SemanticDomain
    semantic_set::FormalTerm
    formation_domain::FormalTerm
    element_kind::FormalKind
    guard_kind::Symbol
end

function _semantic_domain(set::FormalTerm, element_kind::FormalKind;
        formation_domain::Union{Nothing,FormalTerm}=nothing)
    _check_semantic_set_domain(set)
    _require_term_kind(element_kind)
    if set isa _BoundedSetTerm || set isa _ScopedRecipeSet
        stored_domain = _require_formation_domain(_phase_f_ambient(set))
        element_kind === _phase_f_element_kind(set) || throw(ArgumentError(
            "semantic set element kind mismatch"))
        if formation_domain !== nothing
            requested_domain = _require_formation_domain(formation_domain)
            _ir_equal(stored_domain, requested_domain) || throw(ArgumentError(
                "semantic set formation domain does not match its stored ambient"))
        end
        return _SemanticDomain(set, stored_domain, element_kind, :phase_f)
    end

    if formation_domain === nothing
        core_domain = _require_formation_domain(set)
        return _SemanticDomain(set, core_domain, element_kind, :none)
    end
    core_domain = _require_formation_domain(formation_domain)
    guard_kind = _ir_equal(set, core_domain) ? :none : :atomic
    return _SemanticDomain(set, core_domain, element_kind, guard_kind)
end

function _semantic_domain_guard(domain::_SemanticDomain, element::FormalTerm,
        context::FormationContext)
    domain.guard_kind === :none && return nothing
    if domain.guard_kind === :phase_f
        return set_membership_formula(element, domain.semantic_set; context)
    elseif domain.guard_kind === :atomic
        return membership_formula(element, domain.semantic_set)
    end
    throw(ArgumentError("unknown semantic-domain guard"))
end

_shift_semantic_domain(domain::_SemanticDomain, amount::Integer) =
    _SemanticDomain(shift_bound_variables(domain.semantic_set, amount),
        shift_bound_variables(domain.formation_domain, amount), domain.element_kind,
        domain.guard_kind)

function _semantic_domain_quantifier(body_builder::Function,
        domain::_SemanticDomain, universal::Bool;
        name::Symbol=:x, context::FormationContext=FormationContext())
    binder = universal ? forall_in : exists_in
    return binder(domain.formation_domain; name, kind=domain.element_kind, context) do x, core_context
        body = applicable(body_builder, x, core_context) ?
            body_builder(x, core_context) : body_builder(x)
        body isa FormalFormula || throw(ArgumentError(
            "bounded set quantifier body must be a formula"))
        guard = _semantic_domain_guard(_shift_semantic_domain(domain, 1), x,
            core_context)
        guard === nothing && return body
        return universal ? ImpliesFormula(guard, body) : AndFormula(guard, body)
    end
end

function _phase_f_check_bound_kinds(term::_PhaseFSetTerm, kinds)
    if term isa ComprehensionSetTerm
        _check_bound_term_kinds(term.ambient, kinds)
        _check_bound_kinds(term.body, (term.element_kind, kinds...))
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        family = term.family
        _check_bound_term_kinds(family.index_set, kinds)
        _check_bound_term_kinds(family.ambient, kinds)
        _check_bound_term_kinds(family.body, (family.index_kind, kinds...))
    else
        for child in _phase_f_children(term)
            child isa FormalTerm ? _check_bound_term_kinds(child, kinds) :
                _check_bound_kinds(child, kinds)
        end
    end
    return nothing
end

function _phase_f_collect_free!(result, term::_PhaseFSetTerm, depth, binders)
    if term isa ComprehensionSetTerm
        _collect_free_term!(result, term.ambient, depth, binders)
        _collect_free_formula!(result, term.body, depth + 1, binders)
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        family = term.family
        _collect_free_term!(result, family.index_set, depth, binders)
        _collect_free_term!(result, family.ambient, depth, binders)
        _collect_free_term!(result, family.body, depth + 1, binders)
    else
        for child in _phase_f_children(term)
            child isa FormalTerm ? _collect_free_term!(result, child, depth, binders) :
                _collect_free_formula!(result, child, depth, binders)
        end
    end
    return result
end

function _phase_f_check_scoped!(term::_PhaseFSetTerm, facts)
    if term isa SingletonSetTerm
        _check_qualification(facts, term.qualification, "singleton element";
            structural_terms=(term.element,))
    elseif term isa FiniteSetTerm
        for (element, qualification) in zip(term.elements, term.qualifications)
            _check_qualification(facts, qualification, "finite set element";
                structural_terms=(element,))
        end
    elseif term isa ComprehensionSetTerm
        _check_scoped_term(term.ambient, facts)
        shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
        local_fact = membership_formula(BoundVariableTerm(0, term.element_kind),
            _shift_term(term.ambient, 1, 0))
        _check_scoped_formula(term.body, (local_fact, shifted...))
        return nothing
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        family = term.family
        _check_scoped_term(family.index_set, facts)
        _check_scoped_term(family.ambient, facts)
        shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
        index_domain = _semantic_domain(family.index_set, family.index_kind)
        local_fact = membership_formula(BoundVariableTerm(0, family.index_kind),
            _shift_term(index_domain.formation_domain, 1, 0))
        _check_scoped_term(family.body, (local_fact, shifted...))
        return nothing
    end
    for child in _phase_f_children(term)
        child isa FormalTerm ? _check_scoped_term(child, facts) :
            _check_scoped_formula(child, facts)
    end
    return nothing
end

function _phase_f_write_digest!(io::IO, term::_PhaseFSetTerm, depth::Int,
        count::Base.RefValue{Int})
    _write_tag!(io, string(nameof(typeof(term)), "/v1"))
    if term isa FiniteSetTerm
        _write_string!(io, string(length(term.elements)))
    end
    if term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        _write_kind!(io, term.family.index_kind)
        _write_kind!(io, term.family.element_kind)
    else
        _write_kind!(io, term.element_kind)
    end
    for child in _phase_f_children(term)
        _write_formal_node!(io, child, depth + 1, count)
    end
    return nothing
end

function _phase_f_wformal(io::IO, node::_PhaseFSetTerm, depth::Int)
    child(value) = _wformal(io, value, depth + 1)
    if node isa EmptySetTerm
        _wbyte(io, 19); child(node.ambient); _wkind(io, node.element_kind)
    elseif node isa SingletonSetTerm
        _wbyte(io, 20); child(node.ambient); child(node.element)
        _wkind(io, node.element_kind); child(node.qualification)
    elseif node isa FiniteSetTerm
        _wbyte(io, 21); child(node.ambient); _wkind(io, node.element_kind)
        _wu32(io, length(node.elements))
        foreach(child, node.elements)
        foreach(child, node.qualifications)
    elseif node isa ComprehensionSetTerm
        _wbyte(io, 22); child(node.ambient); _wkind(io, node.element_kind)
        child(node.body)
    elseif node isa PowerSetTerm
        _wbyte(io, 23); child(node.base); _wkind(io, node.element_kind)
    elseif node isa UnionSetTerm || node isa IntersectionSetTerm ||
            node isa DifferenceSetTerm || node isa SymmetricDifferenceSetTerm
        tag = node isa UnionSetTerm ? 24 : node isa IntersectionSetTerm ? 25 :
            node isa DifferenceSetTerm ? 26 : 28
        _wbyte(io, tag); child(node.ambient); child(node.left); child(node.right)
        _wkind(io, node.element_kind)
    elseif node isa ComplementSetTerm
        _wbyte(io, 27); child(node.ambient); child(node.operand)
        _wkind(io, node.element_kind)
    elseif node isa IndexedUnionSetTerm || node isa IndexedIntersectionSetTerm
        _wbyte(io, node isa IndexedUnionSetTerm ? 29 : 30)
        family = node.family
        child(family.index_set); _wkind(io, family.index_kind)
        child(family.ambient); _wkind(io, family.element_kind)
        child(family.body)
    else
        throw(ArgumentError("unknown Phase F set term"))
    end
    return nothing
end

function _phase_f_rformal(reader, tag::UInt8, depth::Int)
    t() = _rterm(reader, depth + 1)
    f() = _rformula(reader, depth + 1)
    seal = _SET_CALCULUS_SEAL
    tag == 19 && return EmptySetTerm(t(), _rkind(reader), seal)
    tag == 20 && return SingletonSetTerm(t(), t(), _rkind(reader), f(), seal)
    if tag == 21
        ambient = t(); kind = _rkind(reader); count = _ru32(reader)
        count <= reader.limits.max_collection || throw(PortableArtifactLimitError("finite set too large"))
        elements = ntuple(_ -> t(), count)
        qualifications = ntuple(_ -> f(), count)
        return FiniteSetTerm(ambient, elements, kind, qualifications, seal)
    end
    tag == 22 && return ComprehensionSetTerm(t(), _rkind(reader), f(), seal)
    tag == 23 && return PowerSetTerm(t(), _rkind(reader), seal)
    tag == 24 && return UnionSetTerm(t(), t(), t(), _rkind(reader), seal)
    tag == 25 && return IntersectionSetTerm(t(), t(), t(), _rkind(reader), seal)
    tag == 26 && return DifferenceSetTerm(t(), t(), t(), _rkind(reader), seal)
    tag == 27 && return ComplementSetTerm(t(), t(), _rkind(reader), seal)
    tag == 28 && return SymmetricDifferenceSetTerm(t(), t(), t(), _rkind(reader), seal)
    if tag == 29 || tag == 30
        family = FormalSetFamily(t(), _rkind(reader), t(), _rkind(reader), t(), seal)
        return tag == 29 ? IndexedUnionSetTerm(family, seal) :
            IndexedIntersectionSetTerm(family, seal)
    end
    throw(PortableArtifactParseError("unknown Phase F term tag"))
end

function _phase_f_kernel_same(left::_PhaseFSetTerm, right::_PhaseFSetTerm,
        depth::Int, budget)
    left_kind = left isa IndexedUnionSetTerm || left isa IndexedIntersectionSetTerm ?
        left.family.element_kind : left.element_kind
    right_kind = right isa IndexedUnionSetTerm || right isa IndexedIntersectionSetTerm ?
        right.family.element_kind : right.element_kind
    left_kind === right_kind || return false
    if left isa IndexedUnionSetTerm || left isa IndexedIntersectionSetTerm
        left.family.index_kind === right.family.index_kind || return false
    end
    left_children = _phase_f_children(left)
    right_children = _phase_f_children(right)
    length(left_children) == length(right_children) || return false
    for (a, b) in zip(left_children, right_children)
        equal = a isa FormalTerm && b isa FormalTerm ?
            _kernel_same_term(a, b, depth + 1, budget) :
            a isa FormalFormula && b isa FormalFormula &&
                _kernel_same_formula(a, b, depth + 1, budget)
        equal || return false
    end
    return true
end

function _phase_f_kernel_validate!(term::_PhaseFSetTerm, facts, kinds,
        depth::Int, budget)
    _kernel_kind(term) === SetKind || throw(_KernelReject())
    kind = term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm ?
        term.family.element_kind : term.element_kind
    kind !== FormulaKind || throw(_KernelReject())
    if term isa ComprehensionSetTerm
        _kernel_kind(term.ambient) === SetKind || throw(_KernelReject())
        _kernel_validate_term!(term.ambient, facts, kinds, depth + 1, budget)
        shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
        local_fact = MembershipFormula(BoundVariableTerm(0, kind),
            _shift_term(term.ambient, 1, 0))
        _kernel_validate_formula!(term.body, (shifted..., local_fact),
            (kind, kinds...), depth + 1, budget)
        return nothing
    elseif term isa IndexedUnionSetTerm || term isa IndexedIntersectionSetTerm
        family = term.family
        family.index_kind !== FormulaKind || throw(_KernelReject())
        _kernel_kind(family.index_set) === SetKind || throw(_KernelReject())
        _kernel_kind(family.ambient) === SetKind || throw(_KernelReject())
        index_domain = try
            _semantic_domain(family.index_set, family.index_kind)
        catch
            throw(_KernelReject())
        end
        _kernel_validate_term!(family.index_set, facts, kinds, depth + 1, budget)
        _kernel_validate_term!(family.ambient, facts, kinds, depth + 1, budget)
        shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
        local_fact = MembershipFormula(BoundVariableTerm(0, family.index_kind),
            _shift_term(index_domain.formation_domain, 1, 0))
        _kernel_validate_term!(family.body, (shifted..., local_fact),
            (family.index_kind, kinds...), depth + 1, budget)
        return nothing
    end
    if term isa SingletonSetTerm
        _kernel_kind(term.element) === kind || throw(_KernelReject())
        _kernel_same_formula(term.qualification,
            MembershipFormula(term.element, term.ambient), 0, budget) ||
            throw(_KernelReject())
        _kernel_has_formation_fact(facts, term.qualification, budget) ||
            throw(_KernelReject())
    elseif term isa FiniteSetTerm
        length(term.elements) == length(term.qualifications) || throw(_KernelReject())
        for (element, qualification) in zip(term.elements, term.qualifications)
            _kernel_kind(element) === kind || throw(_KernelReject())
            _kernel_same_formula(qualification,
                MembershipFormula(element, term.ambient), 0, budget) ||
                throw(_KernelReject())
            _kernel_has_formation_fact(facts, qualification, budget) ||
                throw(_KernelReject())
        end
    end
    if term isa PowerSetTerm
        _kernel_kind(term.base) === SetKind || throw(_KernelReject())
    else
        _kernel_kind(term.ambient) === SetKind || throw(_KernelReject())
        if term isa UnionSetTerm || term isa IntersectionSetTerm ||
                term isa DifferenceSetTerm || term isa SymmetricDifferenceSetTerm
            _kernel_kind(term.left) === SetKind || throw(_KernelReject())
            _kernel_kind(term.right) === SetKind || throw(_KernelReject())
        elseif term isa ComplementSetTerm
            _kernel_kind(term.operand) === SetKind || throw(_KernelReject())
        end
    end
    for child in _phase_f_children(term)
        if child isa FormalTerm
            _kernel_validate_term!(child, facts, kinds, depth + 1, budget)
        else
            _kernel_validate_formula!(child, facts, kinds, depth + 1, budget)
        end
    end
    return nothing
end

"""Construct a bounded comprehension; the builder runs once and is discarded."""
function _surface_context_binders(context::FormationContext)
    identities = Any[]
    for fact in context.facts
        element = fact.element
        if element isa _SurfaceVariableTerm &&
                !any(identity -> identity === element.identity, identities)
            push!(identities, element.identity)
        end
    end
    return Tuple(reverse(identities))
end

# Explicit frames are supplied only by actual enclosing binder traversal.
function _lower_substitution_replacement(term::FormalTerm, binders::Tuple,
        context=nothing)
    return _canonicalize_term(term, binders, context)
end

function _lower_substitution_replacement(term::FormalTerm,
        context::FormationContext)
    _has_free_surface_variables(term) || return term
    facts = _available_formation_facts(context, term)
    binders = _surface_context_binders(FormationContext(facts))
    return _lower_substitution_replacement(term, binders, context)
end

function comprehension_set(body_builder::Function, ambient::FormalTerm;
        name::Symbol=:x, element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _set_ambient(ambient, element_kind)
    variable = _SurfaceVariableTerm(name, element_kind, ambient)
    local_context = extend_formation_context(context,
        membership_formula(variable, ambient))
    body = applicable(body_builder, variable, local_context) ?
        body_builder(variable, local_context) : body_builder(variable)
    body isa FormalFormula || throw(ArgumentError("comprehension body must be a formula"))
    recipe = _ScopedComprehension(ambient, element_kind, variable, body)
    _has_contextual_source_dependencies(recipe) && return recipe
    outer = _surface_context_binders(context)
    canonical_ambient = _canonicalize_term(ambient, outer, context)
    binders = (variable.identity, outer...)
    body_environment = _reduction_environment_under(
        _ReductionEnvironment((), local_context), variable.identity,
        variable.kind, local_context)
    canonical_body = _canonicalize_formula(body, binders, local_context,
        body_environment)
    _validate_canonical_formations(canonical_body,
        FormationContext(Tuple(_canonicalize_formula(fact, binders, local_context)
            for fact in local_context.facts)))
    return ComprehensionSetTerm(canonical_ambient, element_kind, canonical_body,
        _SET_CALCULUS_SEAL)
end
comprehension_set(ambient::FormalTerm, body_builder::Function; kwargs...) =
    comprehension_set(body_builder, ambient; kwargs...)

"""Construct a formal set family without retaining its Julia builder."""
function set_family(body_builder::Function, index_set::FormalTerm,
        ambient::FormalTerm; name::Symbol=:i,
        index_kind::FormalKind=ObjectKind,
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    index_domain = _semantic_domain(index_set, index_kind)
    _set_ambient(ambient, element_kind)
    variable = _SurfaceVariableTerm(name, index_kind, index_domain.formation_domain)
    local_context = extend_formation_context(context,
        membership_formula(variable, index_domain.formation_domain))
    body = applicable(body_builder, variable, local_context) ?
        body_builder(variable, local_context) : body_builder(variable)
    body isa FormalTerm && formal_kind(body) === SetKind ||
        throw(ArgumentError("family body must be a SetKind term"))
    recipe = _ScopedSetFamily(index_set, index_kind, ambient, element_kind, variable, body)
    _has_contextual_source_dependencies(recipe) && return recipe
    outer = _surface_context_binders(context)
    canonical_index_set = _canonicalize_term(index_set, outer, context)
    canonical_ambient = _canonicalize_term(ambient, outer, context)
    binders = (variable.identity, outer...)
    body_environment = _reduction_environment_under(
        _ReductionEnvironment((), local_context), variable.identity,
        variable.kind, local_context)
    canonical_body = _canonicalize_term(body, binders, local_context,
        body_environment)
    _validate_canonical_formations(canonical_body,
        FormationContext(Tuple(_canonicalize_formula(fact, binders, local_context)
            for fact in local_context.facts)))
    return FormalSetFamily(canonical_index_set, index_kind,
        canonical_ambient, element_kind,
        canonical_body, _SET_CALCULUS_SEAL)
end
set_family(index_set::FormalTerm, ambient::FormalTerm, body_builder::Function;
    kwargs...) = set_family(body_builder, index_set, ambient; kwargs...)

"""Substitute an index qualified in the family's formation index domain.

This syntactic substitution does not establish semantic membership in the
family's index subset.
"""
# This predicate selects a source-retaining representation only. It does not
# establish that the index is valid in the family's current formation context.
_requires_family_value_retention(
        ::Union{FormalSetFamily,_ScopedSetFamily}, index::FormalTerm) =
    _contains_deferred_reduction_source(index)

function family_value(family::FormalSetFamily, index::FormalTerm;
        context::FormationContext=FormationContext())
    _check_scoped_term(indexed_union(family), context.facts)
    formal_kind(index) === family.index_kind ||
        throw(ArgumentError("family index kind mismatch"))
    _requires_family_value_retention(family, index) &&
        return _ScopedFamilyValue(family, index)
    index_domain = _semantic_domain(family.index_set, family.index_kind)
    required = membership_formula(index, index_domain.formation_domain)
    _check_qualification(_available_formation_facts(context, index), required,
        "family index")
    _has_free_surface_variables(index) && return _ScopedFamilyValue(family, index)
    replacement = _lower_substitution_replacement(index, context)
    return substitute_bound(family.body, replacement)
end

function _set_member_context(element::FormalTerm, set::_BoundedSetTerm,
        context::FormationContext)
    formal_kind(element) === _phase_f_element_kind(set) ||
        throw(ArgumentError("set element kind mismatch"))
    ambient = _phase_f_ambient(set)
    required = membership_formula(element, ambient)
    _check_qualification(_available_formation_facts(context, element), required,
        "bounded set membership")
    return FormationContext((context.facts..., required))
end

"""Elaborate set membership to the existing intuitionistic formula language."""
function set_membership_formula(element::FormalTerm, set::FormalTerm;
        context::FormationContext=FormationContext())
    _require_kind(set, SetKind, "membership set")
    if set isa _ScopedRecipeSet
        available_facts = _available_formation_facts(context, element)
        normalization_facts = Tuple(fact for fact in available_facts
            if !_has_free_surface_variables(fact))
        normalization_context = FormationContext(normalization_facts)
        normalization = _scoped_recipe_normalization(set;
            context=normalization_context)
        normalization.state in (:captured, :deferred) &&
            return _scoped_membership(element, set, context)
        return set_membership_formula(element, normalization.value; context)
    end
    if set isa _BoundedSetTerm
        required = membership_formula(element, _phase_f_ambient(set))
        retained = _ScopedMembershipFormula(element, set, required)
        if _has_contextual_source_dependencies(retained)
            return _scoped_membership(element, set, context)
        end
    end
    if _has_free_surface_variables(element)
        return _scoped_membership(element, set, context)
    end
    # Validate before any branch can erase or substitute structural input.
    _available_formation_facts(context, element, set)
    return _lower_membership_semantics(element, set, context, (),
        _ReductionEnvironment((), context))
end

function _membership_formula_from_validated_source(element::FormalTerm,
        set::FormalTerm, context::FormationContext, member)
    if set isa PowerSetTerm
        formal_kind(element) === SetKind ||
            throw(ArgumentError("PowerSet elements must be SetKind"))
        return formal_subset_formula(element, set.base;
            element_kind=set.element_kind, context)
    elseif !(set isa _BoundedSetTerm)
        return membership_formula(element, set)
    end
    local_context = _set_member_context(element, set, context)
    if set isa EmptySetTerm
        return BottomFormula()
    elseif set isa SingletonSetTerm
        return element_equality_formula(set.ambient, element, set.element;
            formation_context=FormationContext((local_context.facts...,
                set.qualification)))
    elseif set isa FiniteSetTerm
        formulas = Tuple(element_equality_formula(set.ambient, element, entry;
            formation_context=FormationContext((local_context.facts...,
                qualification))) for (entry, qualification) in
                zip(set.elements, set.qualifications))
        return isempty(formulas) ? BottomFormula() :
            foldl(OrFormula, formulas)
    elseif set isa ComprehensionSetTerm
        # Lower the whole replacement, including compound term children and
        # their qualifications, before rebuilding canonical inner binders.
        replacement = _lower_substitution_replacement(element, local_context)
        return substitute_bound(set.body, replacement)
    elseif set isa UnionSetTerm
        return OrFormula(member(element, set.left, local_context, ()),
            member(element, set.right, local_context, ()))
    elseif set isa IntersectionSetTerm
        return AndFormula(member(element, set.left, local_context, ()),
            member(element, set.right, local_context, ()))
    elseif set isa DifferenceSetTerm
        return AndFormula(member(element, set.left, local_context, ()),
            not_formula(member(element, set.right, local_context, ())))
    elseif set isa ComplementSetTerm
        return not_formula(member(element, set.operand, local_context, ()))
    elseif set isa SymmetricDifferenceSetTerm
        left = member(element, set.left, local_context, ())
        right = member(element, set.right, local_context, ())
        return OrFormula(AndFormula(left, not_formula(right)),
            AndFormula(right, not_formula(left)))
    elseif set isa IndexedUnionSetTerm || set isa IndexedIntersectionSetTerm
        family = set.family
        index_domain = _semantic_domain(family.index_set, family.index_kind)
        index = BoundVariableTerm(0, family.index_kind)
        shifted_element = shift_bound_variables(element, 1)
        shifted_domain = _shift_semantic_domain(index_domain, 1)
        shifted_index_set = shifted_domain.semantic_set
        shifted_ambient = shift_bound_variables(family.ambient, 1)
        shifted_body = shift_bound_variables(family.body, 1; cutoff=1)
        value = substitute_bound(shifted_body, index)
        index_fact = membership_formula(index, shifted_domain.formation_domain)
        element_fact = membership_formula(shifted_element, shifted_ambient)
        body_context = FormationContext((index_fact, element_fact,
            Tuple(_shift_formula(fact, 1, 0) for fact in local_context.facts)...))
        body = member(shifted_element, value, body_context,
            (family.index_kind,))
        if _has_free_surface_variables(body)
            outer = _surface_context_binders(context)
            body_context = _canonicalization_context_under_binder(context, index_fact)
            body_context = FormationContext((body_context.facts..., element_fact))
            body = _canonicalize_formula(body, (nothing, outer...), body_context)
        end
        index_context = FormationContext((index_fact,
            Tuple(_shift_formula(fact, 1, 0) for fact in local_context.facts)...))
        index_guard = shifted_domain.guard_kind === :phase_f ?
            member(index, shifted_domain.semantic_set, index_context,
                (family.index_kind,)) :
            _semantic_domain_guard(shifted_domain, index, index_context)
        index_guard === nothing && return set isa IndexedUnionSetTerm ?
            _make_exists_in(shifted_domain.formation_domain, family.index_kind, body) :
            _make_forall_in(shifted_domain.formation_domain, family.index_kind, body)
        return set isa IndexedUnionSetTerm ?
            _make_exists_in(shifted_domain.formation_domain, family.index_kind,
                AndFormula(index_guard, body)) :
            _make_forall_in(shifted_domain.formation_domain, family.index_kind,
                ImpliesFormula(index_guard, body))
    end
    throw(ArgumentError("unknown bounded set term"))
end

function _lower_membership_semantics(element::FormalTerm, set::FormalTerm,
        context::FormationContext, binders, environment::_ReductionEnvironment)
    member = function (child_element, child_set, child_context, extra_kinds)
        local_environment = _reduction_environment_context(environment,
            child_context)
        local_binders = binders
        for kind in extra_kinds
            local_environment = _reduction_environment_under(local_environment,
                nothing, kind, child_context)
            local_binders = (nothing, local_binders...)
        end
        return _lower_membership_semantics(child_element, child_set,
            child_context, local_binders, local_environment)
    end
    return _membership_formula_from_validated_source(element, set, context, member)
end

function _lower_scoped_membership(recipe::_ScopedMembershipFormula, binders,
        context, environment::_ReductionEnvironment)
    _validate_reduction_source_lexically(recipe, environment)
    actual_binders = _reduction_binder_identities(environment)
    element = _canonicalize_term(recipe.element, actual_binders, context, environment)
    set = _canonicalize_term(recipe.set, actual_binders, context, environment)
    qualification = _canonicalize_formula(recipe.qualification, actual_binders,
        context, environment)
    set isa _BoundedSetTerm || throw(ArgumentError(
        "scoped membership set no longer has bounded-set semantics"))
    formal_kind(element) === _phase_f_element_kind(set) || throw(ArgumentError(
        "set element kind mismatch after contextual lowering"))
    expected = membership_formula(element, _phase_f_ambient(set))
    _ir_equal(qualification, expected) || throw(ArgumentError(
        "scoped membership requirement no longer matches its element and set"))

    current = _reduction_formation_context(context, binders, environment)
    _validate_canonical_formations(element, current)
    _validate_canonical_formations(set, current)
    _validate_canonical_formations(qualification, current)
    _check_qualification(_formation_facts(current), expected,
        "bounded set membership", structural_terms=(element,))
    return _lower_membership_semantics(element, set, current, binders,
        _reduction_environment_context(environment, current))
end

function set_inclusion_formula(left::FormalTerm, right::FormalTerm,
        ambient::FormalTerm; element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _set_ambient(ambient, element_kind)
    return forall_in(ambient; kind=element_kind, context) do x, ctx
        shifted_left = shift_bound_variables(left, 1)
        shifted_right = shift_bound_variables(right, 1)
        ImpliesFormula(set_membership_formula(x, shifted_left; context=ctx),
            set_membership_formula(x, shifted_right; context=ctx))
    end
end

"""State extensional equivalence of `left` and `right` relative to a core
formation/equality domain `ambient`. A semantic Phase-F subset is not a new
equality context; use semantic bounded quantification to range over one.
"""
function set_extensional_equivalence_formula(left::FormalTerm,
        right::FormalTerm, ambient::FormalTerm;
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    return forall_in(ambient; kind=element_kind, context) do x, ctx
        shifted_left = shift_bound_variables(left, 1)
        shifted_right = shift_bound_variables(right, 1)
        iff_formula(set_membership_formula(x, shifted_left; context=ctx),
            set_membership_formula(x, shifted_right; context=ctx))
    end
end

function set_respectfulness_formula(subset::FormalTerm, ambient::FormalTerm;
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    return forall_in(ambient; kind=element_kind, context) do x, xctx
        shifted_ambient = shift_bound_variables(ambient, 1)
        forall_in(shifted_ambient; kind=element_kind, context=xctx) do y, yctx
            nested_ambient = shift_bound_variables(ambient, 2)
            nested_subset = shift_bound_variables(subset, 2)
            ImpliesFormula(element_equality_formula(nested_ambient, x, y;
                    formation_context=yctx),
                iff_formula(set_membership_formula(x, nested_subset; context=yctx),
                    set_membership_formula(y, nested_subset; context=yctx)))
        end
    end
end

comprehension_respectfulness_formula(
        set::Union{ComprehensionSetTerm,_ScopedComprehension};
        context::FormationContext=FormationContext()) =
    set_respectfulness_formula(set, set.ambient;
        element_kind=set.element_kind, context)

function formal_subset_formula(subset::FormalTerm, ambient::FormalTerm;
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    return AndFormula(set_respectfulness_formula(subset, ambient; element_kind,
        context),
        subset_formula(subset, ambient))
end

proper_subset_formula(left::FormalTerm, right::FormalTerm,
    ambient::FormalTerm; element_kind::FormalKind=ObjectKind,
    context::FormationContext=FormationContext()) = AndFormula(
    set_inclusion_formula(left, right, ambient; element_kind, context),
    not_formula(set_extensional_equivalence_formula(left, right, ambient;
        element_kind, context)))

function disjoint_formula(left::FormalTerm, right::FormalTerm,
        ambient::FormalTerm; element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    return forall_in(ambient; kind=element_kind, context) do x, ctx
        shifted_left = shift_bound_variables(left, 1)
        shifted_right = shift_bound_variables(right, 1)
        not_formula(AndFormula(set_membership_formula(x, shifted_left; context=ctx),
            set_membership_formula(x, shifted_right; context=ctx)))
    end
end

function nonempty_formula(set::FormalTerm, ambient::FormalTerm;
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    _require_formation_domain(ambient)
    _require_term_kind(element_kind)
    return exists_in(ambient; kind=element_kind, context) do x, ctx
        set_membership_formula(x, shift_bound_variables(set, 1); context=ctx)
    end
end

function set_family_subset_formula(family::Union{FormalSetFamily,_ScopedSetFamily};
        context::FormationContext=FormationContext())
    return forall_in_set(family.index_set; element_kind=family.index_kind,
            context) do index, ctx
        formal_subset_formula(family_value(family, index; context=ctx),
            shift_bound_variables(family.ambient, 1);
            element_kind=family.element_kind, context=ctx)
    end
end

function set_family_respectfulness_formula(family::Union{FormalSetFamily,_ScopedSetFamily};
        context::FormationContext=FormationContext())
    equality_ambient = _semantic_domain(family.index_set,
        family.index_kind).formation_domain
    return forall_in_set(family.index_set; element_kind=family.index_kind,
            context) do left, lctx
        forall_in_set(family.index_set; element_kind=family.index_kind,
                context=lctx) do right, rctx
            nested_index_ambient = shift_bound_variables(equality_ambient, 2)
            nested_element_ambient = shift_bound_variables(family.ambient, 2)
            ImpliesFormula(element_equality_formula(nested_index_ambient, left, right;
                    formation_context=rctx),
                set_extensional_equivalence_formula(
                    family_value(family, left; context=rctx),
                    family_value(family, right; context=rctx),
                    nested_element_ambient; element_kind=family.element_kind,
                    context=rctx))
        end
    end
end

"""Extensional equality of two prospective elements of a PowerSet."""
powerset_element_equivalence_formula(left::FormalTerm, right::FormalTerm,
    powerset::PowerSetTerm) = set_extensional_equivalence_formula(left, right,
    powerset.base; element_kind=powerset.element_kind)

function forall_in_set(body_builder::Function, set::FormalTerm,
        ambient::FormalTerm; element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    domain = _semantic_domain(set, element_kind; formation_domain=ambient)
    return _semantic_domain_quantifier(body_builder, domain, true; context)
end
forall_in_set(set::FormalTerm, ambient::FormalTerm, body_builder::Function;
    kwargs...) = forall_in_set(body_builder, set, ambient; kwargs...)

function exists_in_set(body_builder::Function, set::FormalTerm,
        ambient::FormalTerm; element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    domain = _semantic_domain(set, element_kind; formation_domain=ambient)
    return _semantic_domain_quantifier(body_builder, domain, false; context)
end
exists_in_set(set::FormalTerm, ambient::FormalTerm, body_builder::Function;
    kwargs...) = exists_in_set(body_builder, set, ambient; kwargs...)

"""Quantify over a semantic set using its core formation domain.

For a bounded Phase-F subset, the builder receives only the stored core
ambient qualification and the resulting formula uses semantic membership as
its guard. Primitive core sets retain direct core quantification. PowerSet is
unsupported as a semantic quantifier domain.
"""
function forall_in_set(body_builder::Function, set::FormalTerm;
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    domain = set isa Union{_BoundedSetTerm,_ScopedRecipeSet} ?
        _semantic_domain(set, _phase_f_element_kind(set)) :
        _semantic_domain(set, element_kind)
    return _semantic_domain_quantifier(body_builder, domain, true; context)
end
forall_in_set(set::FormalTerm, body_builder::Function; kwargs...) =
    forall_in_set(body_builder, set; kwargs...)

"""Existential semantic quantification with core formation and a membership guard."""
function exists_in_set(body_builder::Function, set::FormalTerm;
        element_kind::FormalKind=ObjectKind,
        context::FormationContext=FormationContext())
    domain = set isa Union{_BoundedSetTerm,_ScopedRecipeSet} ?
        _semantic_domain(set, _phase_f_element_kind(set)) :
        _semantic_domain(set, element_kind)
    return _semantic_domain_quantifier(body_builder, domain, false; context)
end
exists_in_set(set::FormalTerm, body_builder::Function; kwargs...) =
    exists_in_set(body_builder, set; kwargs...)
