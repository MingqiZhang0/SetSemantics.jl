using Test, SetSemantics, SHA

const RIF = SetSemantics

# ---------------------------------------------------------------- shared fixture
# Snapshot with index carrier I (ObjectKind elements), a second declared set J
# for foreign-carrier negatives, and a declared domain set D for qualifications.
function _rif_declare_set(theory, key, name, kind=ObjectKind)
    candidate = set_candidate(theory, key, name, kind)
    evidence = Tuple(assume_obligation(theory, candidate, label)
        for (label, _) in required_obligations(theory, candidate))
    return declare_set(theory, key, name, kind, evidence)
end

_rif_theory = TheorySnapshot()
_rif_theory, _rif_Idecl = _rif_declare_set(_rif_theory, "rif.hardening.index", "I")
_rif_theory, _rif_Jdecl = _rif_declare_set(_rif_theory, "rif.hardening.foreign", "J")
_rif_theory, _rif_Ddecl = _rif_declare_set(_rif_theory, "rif.hardening.domain", "D")

const RIF_I = formal_symbol(_rif_Idecl)
const RIF_D = formal_symbol(_rif_Ddecl)
const RIF_A = DeclaredConstantTerm("rif.hardening.A", SetKind)
const RIF_B = DeclaredConstantTerm("rif.hardening.B", SetKind)
const RIF_BV0 = BoundVariableTerm(0, ObjectKind)
const RIF_P = DeclaredConstantTerm("rif.hardening.p", ObjectKind)
const RIF_EQ = RIF._RIFEqualityInterpretationID("foundation.set-equality.v1")
const RIF_EQ2 = RIF._RIFEqualityInterpretationID("foundation.set-equality.v2")
const RIF_FMAP = formal_total_map("rif.hardening.f", RIF_I, RIF_A; result_kind=SetKind)
const RIF_FOUNDATION_DIGEST = semantic_digest(SemanticSetCore())
const RIF_FOREIGN_DIGEST = SemanticDigest(bytes2hex(sha256(
    codeunits("rif.hardening.foreign-foundation"))))

_rif_fact_context(term, set) = FormationContext((membership_formula(term, set),))
_rif_singleton(element) = singleton_set(RIF_I, element;
    context=_rif_fact_context(element, RIF_I))
_rif_compr(body::FormalFormula) =
    RIF.ComprehensionSetTerm(RIF_I, ObjectKind, body, RIF._SET_CALCULUS_SEAL)
_rif_family(body::FormalTerm) =
    RIF.FormalSetFamily(RIF_I, ObjectKind, RIF_I, ObjectKind, body, RIF._SET_CALCULUS_SEAL)
function _rif_mk(body; parent=theory_digest(_rif_theory),
        foundation=RIF_FOUNDATION_DIGEST, carrier=declaration_ref(_rif_Idecl),
        kind=ObjectKind, reqs=(), resp=(), eq=RIF_EQ, deps=nothing)
    return RIF._RangeIndependentFamilyDescriptor(parent, foundation, carrier, kind,
        body, reqs, resp, eq; dependencies=deps)
end
function _rif_state(; parent=theory_digest(_rif_theory),
        foundation=RIF_FOUNDATION_DIGEST, carrier=declaration_ref(_rif_Idecl),
        known=("foundation.set-equality.v1", "foundation.set-equality.v2"),
        required=())
    return RIF._RIFValidationState(parent, foundation, carrier, known, required)
end

# Test-side envelope framing oracle for codec surgery (mirrors plan §7 layout).
# read! into explicit buffers: read(io, n) results do not survive GC on this
# runtime (their storage is reclaimed as string-layout memory).
function _rif_envelope_fields(bytes)
    reader = IOBuffer(bytes)
    magic_length = Int(ntoh(read(reader, UInt32)))
    magic = read!(reader, Vector{UInt8}(undef, magic_length))
    version = read(reader, UInt8)
    fields = Tuple{UInt8,Vector{UInt8}}[]
    while !eof(reader)
        tag = read(reader, UInt8)
        count = Int(ntoh(read(reader, UInt32)))
        push!(fields, (tag, read!(reader, Vector{UInt8}(undef, count))))
    end
    return (magic=magic, version=version, fields=fields)
end
function _rif_envelope_build(magic, version, fields)
    io = IOBuffer()
    write(io, hton(UInt32(length(magic))))
    write(io, magic)
    write(io, version)
    for (tag, payload) in fields
        write(io, tag)
        write(io, hton(UInt32(length(payload))))
        write(io, payload)
    end
    return take!(io)
end
function _rif_find_subsequence(haystack, needle)
    first_byte = needle[1]
    for index in 1:(length(haystack) - length(needle) + 1)
        haystack[index] == first_byte &&
            haystack[index:index + length(needle) - 1] == needle && return index
    end
    return nothing
end
_rif_wformal_bytes(node) = (buffer = IOBuffer(); RIF._wformal(buffer, node); take!(buffer))

@testset "V03-3B1-RP descriptor shape and authority firewall" begin
    descriptor = _rif_mk(_rif_singleton(RIF_BV0); reqs=(membership_formula(RIF_BV0, RIF_D),))
    @test descriptor isa RIF._RangeIndependentFamilyDescriptor
    @test !(descriptor isa RIF.FormalTerm)
    @test !(descriptor isa RIF._FormalIRNode)
    @test !(RIF._RangeIndependentFamilyDescriptor <: RIF.FormalTerm)
    @test !(RIF._RangeIndependentFamilyDescriptor <: RIF._FormalIRNode)
    @test !(RIF._RangeIndependentFamilyDescriptor <: RIF.FormalSetFamily)
    for forbidden in (:target_set, :output_carrier, :range_set, :ambient,
            :universal_sets, :authorized, :trusted, :formation_evidence,
            :proof_evidence, :is_core, :target, :output, :range)
        @test !hasfield(RIF._RangeIndependentFamilyDescriptor, forbidden)
    end
    @test fieldnames(RIF._RangeIndependentFamilyDescriptor) ==
        (:parent_digest, :foundation_digest, :index_carrier, :index_kind, :body,
         :membership_requirements, :respectfulness_requirements,
         :equality_interpretation, :dependencies)
    # Equality interpretation ids are shape-validated (RIR-EQ-05).
    @test_throws ArgumentError RIF._RIFEqualityInterpretationID("")
    @test_throws ArgumentError RIF._RIFEqualityInterpretationID("has space")
    @test_throws ArgumentError RIF._RIFEqualityInterpretationID("tab\there")
    # The formation-domain classifier and every carrier position reject the
    # descriptor (RIR-AUTH-01): no structural laundering into a set carrier.
    @test_throws MethodError RIF._require_formation_domain(descriptor)
    @test_throws MethodError membership_formula(RIF_P, descriptor)
    @test_throws MethodError power_set(descriptor)
    @test_throws MethodError product_set(descriptor, RIF_I)
    @test_throws MethodError product_set(RIF_I, descriptor)
    @test_throws MethodError apply_term(RIF_FMAP, descriptor)
    @test_throws MethodError formal_total_map("rif.hardening.laundered", descriptor, RIF_A)
    @test_throws MethodError formal_kind(descriptor)
    # Wrapper laundering: nesting the descriptor in a tuple/vector still rejects.
    @test_throws MethodError membership_formula(RIF_P, (descriptor,))
    @test_throws MethodError power_set([descriptor])
    @test_throws MethodError product_set((descriptor,), RIF_I)
end

@testset "V03-3B1-RP range circularity" begin
    # A descriptor for f : I → Set constructs, digests, encodes, and validates in
    # a theory and validation state containing no set that could contain the
    # family values (RIR-T01). No API path demands an output carrier.
    body = apply_term(RIF_FMAP, RIF_BV0; context=_rif_fact_context(RIF_BV0, RIF_I))
    descriptor = _rif_mk(body)
    @test !RIF._rif_session_local(descriptor)
    @test RIF._rif_descriptor_digest(descriptor) isa SemanticDigest
    @test RIF._parse_rif_descriptor(RIF._encode_rif_descriptor(descriptor)) == descriptor
    @test RIF._validate_rif_descriptor(descriptor, _rif_state()) === true
    @test fieldnames(RIF._RIFValidationState) ==
        (:parent_digest, :foundation_digest, :index_carrier,
         :known_equality_interpretations, :respectfulness_required)
    for forbidden in (:range_set, :output_carrier, :target_set, :ambient)
        @test !hasfield(RIF._RIFValidationState, forbidden)
    end
    # The map target A is admitted nowhere; resolution of such an id against the
    # parent snapshot rejects, yet value() never consults it (RIR-VAL-03).
    @test_throws UnknownDeclarationReferenceError lookup(_rif_theory,
        DeclarationRef(RIF_A.semantic_id, RIF_FOREIGN_DIGEST))
    value = RIF._rif_family_value(descriptor, RIF_P;
        context=_rif_fact_context(RIF_P, RIF_I))
    @test value isa RIF.MapApplicationTerm
    @test formal_kind(value) === SetKind
    @test !(value isa RIF._ScopedRecipeSet)
end

@testset "V03-3B1-RP universal set firewall" begin
    # The descriptor work introduces no universe constant or universal set.
    for name in (:Sets, :AllSets, :Universe, :UniversalSet, :UniversalSets,
            :SetOfAllSets, :UniversalFamily)
        @test !isdefined(SetSemantics, name)
    end
    # A body referencing an undeclared "Sets" constant is plain syntax, but the
    # dependency it derives cannot resolve against the parent snapshot (foreign
    # dependency): the production resolution path rejects it.
    sets_body = DeclaredConstantTerm("Sets", SetKind)
    descriptor = _rif_mk(sets_body)
    @test "Sets" in descriptor.dependencies
    @test_throws UnknownDeclarationReferenceError lookup(_rif_theory,
        DeclarationRef("Sets", RIF_FOREIGN_DIGEST))
    # A caller-supplied manifest naming an unreferenced id is never accepted as
    # authority: the constructor recomputes and rejects (RIR-ID-11).
    @test_throws ArgumentError _rif_mk(RIF_A; deps=("Sets",))
    @test_throws ArgumentError _rif_mk(RIF_A; deps=())
    legal = _rif_mk(RIF_A; deps=_rif_mk(RIF_A).dependencies)
    @test legal == _rif_mk(RIF_A)
    @test RIF._rif_descriptor_digest(legal) == RIF._rif_descriptor_digest(_rif_mk(RIF_A))
end

@testset "V03-3B1-RP binder scope validation" begin
    eq = RIF_EQ
    # Valid: body using BV0 : index_kind.
    direct = _rif_mk(_rif_singleton(RIF_BV0))
    @test !RIF._rif_session_local(direct)
    # Valid: BV1 legitimately bound by a genuine nested binder inside the body.
    nested = _rif_mk(_rif_compr(membership_formula(BoundVariableTerm(1, ObjectKind), RIF_A)))
    @test !RIF._rif_session_local(nested)
    @test free_variables(nested.body) == ((:bound, 0, ObjectKind),)
    # Invalid: unbound external BV1/BV2 at top level of body constructs as
    # session-local syntax only and is terminally rejected.
    for open_body in (_rif_singleton(BoundVariableTerm(1, ObjectKind)),
            _rif_singleton(BoundVariableTerm(2, ObjectKind)),
            _rif_compr(membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A)))
        descriptor = _rif_mk(open_body)
        @test RIF._rif_session_local(descriptor)
        @test_throws ArgumentError RIF._encode_rif_descriptor(descriptor)
        @test_throws ArgumentError RIF._rif_descriptor_digest(descriptor)
        @test_throws ArgumentError RIF._rif_family_value(descriptor, RIF_P)
        @test_throws ArgumentError RIF._validate_rif_descriptor(descriptor, _rif_state())
    end
    # Kind mismatch: BV0 carrying the wrong kind for the declared index kind.
    wrong_kind_body = singleton_set(RIF_I, BoundVariableTerm(0, SetKind);
        context=_rif_fact_context(BoundVariableTerm(0, SetKind), RIF_I))
    @test_throws ArgumentError _rif_mk(wrong_kind_body)
    # Body must have SetKind under the implicit binder.
    @test_throws ArgumentError _rif_mk(RIF_BV0)
    # Missing-shift / double-shift: real production substitute_bound against a
    # hand-built oracle. Substituting an open BV0 replacement into a depth-1
    # body must land on BV1 (a missing shift yields BV0; a double shift BV2).
    depth_one = _rif_compr(membership_formula(BoundVariableTerm(1, ObjectKind), RIF_A))
    got = substitute_bound(depth_one, RIF_BV0; index=0)
    @test got == depth_one
    @test got != _rif_compr(membership_formula(RIF_BV0, RIF_A))
    @test got != _rif_compr(membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A))
    # Alpha-renaming: two display-name surface paths canonicalize identically
    # and produce identical descriptor digests (de Bruijn identity).
    alpha_x = comprehension_set(RIF_I; name=:x) do x, context
        membership_formula(x, RIF_A)
    end
    alpha_z = comprehension_set(RIF_I; name=:zeta) do zeta, context
        membership_formula(zeta, RIF_A)
    end
    @test alpha_x == alpha_z
    @test RIF._rif_descriptor_digest(_rif_mk(alpha_x)) ==
        RIF._rif_descriptor_digest(_rif_mk(alpha_z))
    # Same-name foreign binder does not capture: surface variables sharing a
    # display name across scopes have distinct identities, and substituting a
    # foreign same-named variable cannot launder a capture into a closed body.
    captured = Ref{Any}()
    recipe = Ref{Any}()
    forall_in(RIF_I; name=:i) do i, context
        captured[] = i
        recipe[] = comprehension_set(RIF_I; name=:x, context=context) do x, inner
            membership_formula(i, RIF_A)
        end
        BottomFormula()
    end
    foreign = Ref{Any}()
    forall_in(RIF_I; name=:i) do other, _
        foreign[] = other
        BottomFormula()
    end
    @test captured[].identity !== foreign[].identity
    @test captured[] != foreign[]
    @test recipe[] isa RIF._ScopedComprehension
    # Pin (stronger than the design evidence): a session-local recipe body fails
    # at CONSTRUCTION inside declaration_ids, before any session-local grace.
    @test_throws ArgumentError _rif_mk(recipe[])
    foreign_substituted = substitute_term(recipe[], captured[], foreign[])
    @test !is_portable(foreign_substituted)
    @test_throws ArgumentError _rif_mk(foreign_substituted)
    resolved = substitute_term(recipe[], captured[], RIF_P)
    @test is_portable(resolved)
    resolved_descriptor = _rif_mk(resolved)
    @test !RIF._rif_session_local(resolved_descriptor)
    @test RIF._rif_descriptor_digest(resolved_descriptor) ==
        RIF._rif_descriptor_digest(_rif_mk(_rif_compr(membership_formula(RIF_P, RIF_A))))
end

@testset "V03-3B1-RP nested binder matrix" begin
    p = RIF_P
    # s1: BV0 body (direct index use).
    body1 = _rif_singleton(RIF_BV0)
    # s2: BV1 under a nested comprehension binder.
    body2 = _rif_compr(membership_formula(BoundVariableTerm(1, ObjectKind), RIF_A))
    # s3: family-like nested structure inside a binder (the descriptor index
    # sits at depth 2: comprehension binder + family binder).
    body3 = _rif_compr(membership_formula(BoundVariableTerm(0, ObjectKind),
        indexed_union(_rif_family(_rif_singleton(BoundVariableTerm(2, ObjectKind))))))
    # s4: binder inside a family body (comprehension under the family binder).
    body4 = indexed_union(_rif_family(
        _rif_compr(membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A))))
    # s5: forall binder inside the body.
    body5 = _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind,
        membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A)))
    # s6: exists binder inside the body.
    body6 = _rif_compr(RIF._make_exists_in(RIF_I, ObjectKind,
        membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A)))
    # s7: plain comprehension body (constant family).
    body7 = comprehension_set(RIF_I; name=:x) do x, context
        membership_formula(x, RIF_A)
    end
    # s8: application under a nested binder.
    body8 = _rif_compr(membership_formula(BoundVariableTerm(0, ObjectKind),
        apply_term(RIF_FMAP, BoundVariableTerm(1, ObjectKind);
            context=_rif_fact_context(BoundVariableTerm(1, ObjectKind), RIF_I))))
    # s9: map application depending directly on the index.
    body9 = apply_term(RIF_FMAP, RIF_BV0; context=_rif_fact_context(RIF_BV0, RIF_I))
    # s10-s12: substitution depths 1/2/3.
    depth1 = body2
    depth2 = _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind,
        membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A)))
    depth3 = _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind,
        RIF._make_exists_in(RIF_I, ObjectKind,
            membership_formula(BoundVariableTerm(3, ObjectKind), RIF_A))))
    # s13: alpha-renamed construction.
    alpha_a = comprehension_set(RIF_I; name=:m) do m, context
        membership_formula(m, RIF_A)
    end
    alpha_b = comprehension_set(RIF_I; name=:n) do n, context
        membership_formula(n, RIF_A)
    end

    bodies = (body1, body2, body3, body4, body5, body6, body7, body8, body9,
        depth1, depth2, depth3, alpha_a)
    for body in bodies
        descriptor = _rif_mk(body)
        @test !RIF._rif_session_local(descriptor)
        @test formal_kind(body) === SetKind
        decoded = RIF._parse_rif_descriptor(RIF._encode_rif_descriptor(descriptor))
        @test decoded == descriptor
        @test RIF._rif_descriptor_digest(decoded) ==
            RIF._rif_descriptor_digest(descriptor)
    end

    # Value oracles against hand-built expected canonical terms.
    @test RIF._rif_family_value(_rif_mk(body1), p) == _rif_singleton(p)
    @test RIF._rif_family_value(_rif_mk(body2), p) ==
        _rif_compr(membership_formula(p, RIF_A))
    @test RIF._rif_family_value(_rif_mk(body3), p) ==
        _rif_compr(membership_formula(BoundVariableTerm(0, ObjectKind),
            indexed_union(_rif_family(_rif_singleton(p)))))
    @test RIF._rif_family_value(_rif_mk(body4), p) ==
        indexed_union(_rif_family(_rif_compr(membership_formula(p, RIF_A))))
    @test RIF._rif_family_value(_rif_mk(body5), p) ==
        _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind, membership_formula(p, RIF_A)))
    @test RIF._rif_family_value(_rif_mk(body6), p) ==
        _rif_compr(RIF._make_exists_in(RIF_I, ObjectKind, membership_formula(p, RIF_A)))
    @test RIF._rif_family_value(_rif_mk(body7), p) == body7
    @test RIF._rif_family_value(_rif_mk(body8), p) ==
        _rif_compr(membership_formula(BoundVariableTerm(0, ObjectKind),
            apply_term(RIF_FMAP, p; context=_rif_fact_context(p, RIF_I))))
    @test RIF._rif_family_value(_rif_mk(body9), p) ==
        apply_term(RIF_FMAP, p; context=_rif_fact_context(p, RIF_I))
    # Depth 1/2/3: substituting an open BV0 replacement preserves the de Bruijn
    # coordinate exactly (missing or double shift would move it observably).
    @test substitute_bound(depth1, RIF_BV0; index=0) == depth1
    @test substitute_bound(depth2, RIF_BV0; index=0) == depth2
    @test substitute_bound(depth3, RIF_BV0; index=0) == depth3
    @test substitute_bound(depth3, RIF_BV0; index=0) !=
        _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind,
            RIF._make_exists_in(RIF_I, ObjectKind,
                membership_formula(RIF_BV0, RIF_A))))
    @test RIF._rif_family_value(_rif_mk(depth2), p) ==
        _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind, membership_formula(p, RIF_A)))
    @test RIF._rif_family_value(_rif_mk(depth3), p) ==
        _rif_compr(RIF._make_forall_in(RIF_I, ObjectKind,
            RIF._make_exists_in(RIF_I, ObjectKind, membership_formula(p, RIF_A))))
    # s13: alpha-renamed constructions share identity.
    @test RIF._rif_descriptor_digest(_rif_mk(alpha_a)) ==
        RIF._rif_descriptor_digest(_rif_mk(alpha_b))
end

@testset "V03-3B1-RP qualification matrix" begin
    requirement = membership_formula(RIF_BV0, RIF_D)
    body = _rif_singleton(RIF_BV0)
    descriptor = _rif_mk(body; reqs=(requirement,))
    met_context = _rif_fact_context(RIF_P, RIF_D)

    # Satisfied requirement: value is READY.
    ready = RIF._rif_family_value(descriptor, RIF_P; context=met_context)
    @test ready == _rif_singleton(RIF_P)
    @test !(ready isa RIF._ScopedRecipeSet)
    # Missing requirement: value is DEFERRED and the recipe is session-local.
    deferred = RIF._rif_family_value(descriptor, RIF_P)
    @test deferred isa RIF._ScopedFamilyValue{RIF._RangeIndependentFamilyDescriptor}
    if deferred isa RIF._ScopedFamilyValue
        @test deferred.family === descriptor && deferred.index === RIF_P
    else
        # Keep mutation failures as ordinary assertion failures.
        @test false
    end
    @test !is_portable(deferred)
    @test_throws ArgumentError RIF._wformal(IOBuffer(), deferred)
    # Stale requirement: re-invoking with an empty or wrong context still
    # defers; only the current right context lowers (RIR-QUAL-08).
    @test RIF._rif_family_value(descriptor, RIF_P;
        context=FormationContext()) isa RIF._ScopedFamilyValue
    @test RIF._rif_family_value(descriptor, RIF_P;
        context=_rif_fact_context(RIF_P, RIF_A)) isa RIF._ScopedFamilyValue
    @test RIF._rif_family_value(descriptor, RIF_P; context=met_context) ==
        _rif_singleton(RIF_P)
    # Foreign-binder requirement: a requirement mentioning a BV beyond the
    # implicit binder makes the descriptor session-local.
    foreign_requirement = membership_formula(BoundVariableTerm(1, ObjectKind), RIF_D)
    foreign_descriptor = _rif_mk(body; reqs=(foreign_requirement,))
    @test RIF._rif_session_local(foreign_descriptor)
    @test_throws ArgumentError RIF._encode_rif_descriptor(foreign_descriptor)
    @test_throws ArgumentError RIF._rif_descriptor_digest(foreign_descriptor)
    @test_throws ArgumentError RIF._rif_family_value(foreign_descriptor, RIF_P)
    # Saved-context: a FormationContext built earlier and stored mints nothing;
    # descriptor closedness is unchanged and a fresh context has no facts.
    saved_context = met_context
    rebuilt = _rif_mk(body; reqs=(requirement,))
    @test !RIF._rif_session_local(rebuilt)
    @test rebuilt.dependencies == descriptor.dependencies
    @test isempty(FormationContext().facts)
    @test RIF._rif_family_value(rebuilt, RIF_P) isa RIF._ScopedFamilyValue
    @test RIF._rif_family_value(rebuilt, RIF_P; context=saved_context) ==
        _rif_singleton(RIF_P)
    # Post-substitution requirement: transport is about p, never about BV0.
    transported = substitute_bound(requirement, RIF_P; index=0)
    @test transported isa MembershipFormula
    @test transported.element == RIF_P
    @test transported.set == RIF_D
    @test isempty(free_variables(transported))
    # The manifest never self-authorizes: a descriptor with a requirement and an
    # empty context defers, and validation does not check requirement truth —
    # it passes with the requirement unmet (requirements are not evidence).
    @test RIF._rif_family_value(descriptor, RIF_P) isa RIF._ScopedFamilyValue
    @test RIF._validate_rif_descriptor(descriptor, _rif_state()) === true
    # Index-kind consistency against the resolved declaration (RIR-ID-09).
    @test RIF._validate_rif_descriptor(descriptor, _rif_state();
        index_kind=ObjectKind) === true
    @test_throws ArgumentError RIF._validate_rif_descriptor(descriptor,
        _rif_state(); index_kind=SetKind)
    # Respectfulness completeness (RIR-EQ-08(a)): a body map flagged in the
    # validation state must be listed in the descriptor manifest.
    map_body = apply_term(RIF_FMAP, RIF_BV0; context=_rif_fact_context(RIF_BV0, RIF_I))
    flagged_state = _rif_state(; required=(RIF_FMAP.semantic_id,))
    @test_throws ArgumentError RIF._validate_rif_descriptor(_rif_mk(map_body),
        flagged_state)
    @test RIF._validate_rif_descriptor(
        _rif_mk(map_body; resp=(RIF_FMAP.semantic_id,)), flagged_state) === true
end

@testset "V03-3B1-RP value matrix" begin
    p = RIF_P
    # Constant SetKind family.
    constant = _rif_mk(RIF_A)
    constant_value = RIF._rif_family_value(constant, p)
    @test constant_value == RIF_A
    @test is_portable(constant_value)
    # Index-dependent family.
    dependent = _rif_mk(_rif_singleton(RIF_BV0))
    @test RIF._rif_family_value(dependent, p) == _rif_singleton(p)
    # Nested family-derived SetKind body.
    nested_body = indexed_union(_rif_family(
        _rif_compr(membership_formula(BoundVariableTerm(2, ObjectKind), RIF_A))))
    nested_value = RIF._rif_family_value(_rif_mk(nested_body), p)
    @test nested_value == substitute_bound(nested_body, p; index=0)
    @test nested_value ==
        indexed_union(_rif_family(_rif_compr(membership_formula(p, RIF_A))))
    # Qualified application: requirement met -> READY, unmet -> DEFERRED.
    qualified = _rif_mk(_rif_singleton(RIF_BV0);
        reqs=(membership_formula(RIF_BV0, RIF_D),))
    ready = RIF._rif_family_value(qualified, p; context=_rif_fact_context(p, RIF_D))
    @test ready isa FormalTerm
    @test formal_kind(ready) === SetKind
    @test is_portable(ready)
    @test !(ready isa RIF._ScopedRecipeSet)
    deferred = RIF._rif_family_value(qualified, p)
    @test deferred isa RIF._ScopedFamilyValue{RIF._RangeIndependentFamilyDescriptor}
    if deferred isa RIF._ScopedFamilyValue
        @test deferred.family === qualified && deferred.index === p
    else
        # Keep mutation failures as ordinary assertion failures.
        @test false
    end
    @test !is_portable(deferred)
    @test_throws ArgumentError RIF._wformal(IOBuffer(), deferred)
    # Wrong-kind index rejects.
    @test_throws ArgumentError RIF._rif_family_value(dependent, RIF_A)
    # Session-local / foreign indices reject: open BV and non-portable terms.
    @test_throws ArgumentError RIF._rif_family_value(dependent, RIF_BV0)
    @test_throws ArgumentError RIF._rif_family_value(dependent,
        RuntimeConstantTerm(42, ObjectKind))
    # Value of a session-local descriptor rejects.
    session_local = _rif_mk(_rif_singleton(BoundVariableTerm(1, ObjectKind)))
    @test RIF._rif_session_local(session_local)
    @test_throws ArgumentError RIF._rif_family_value(session_local, p)
end

@testset "V03-3B1-RP dependency integrity" begin
    requirement = membership_formula(RIF_BV0, RIF_D)
    map_body = apply_term(RIF_FMAP, RIF_BV0; context=_rif_fact_context(RIF_BV0, RIF_I))
    rich = _rif_mk(map_body; reqs=(requirement,), resp=(RIF_FMAP.semantic_id,))
    expected = Tuple(sort!(collect(Set{String}((
        declaration_ids(map_body)..., declaration_ids(requirement)...,
        declaration_ref(_rif_Idecl).semantic_id, RIF_FMAP.semantic_id)))))
    # Dependencies include: body declaration ids, qualification declaration
    # ids, the index carrier id, and respectfulness ids.
    @test rich.dependencies == expected
    @test RIF_FMAP.semantic_id in rich.dependencies
    @test RIF_D.semantic_id in rich.dependencies
    @test declaration_ref(_rif_Idecl).semantic_id in rich.dependencies
    @test RIF_A.semantic_id in rich.dependencies

    baseline = _rif_mk(RIF_A)
    baseline_digest = RIF._rif_descriptor_digest(baseline)
    other_root = TheorySnapshot()
    other_theory, _ = _rif_declare_set(other_root, "rif.hardening.other", "O")
    # Per-field digest mutation matrix: exactly one semantic field at a time.
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A;
        parent=theory_digest(other_theory))) != baseline_digest
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A;
        foundation=RIF_FOREIGN_DIGEST)) != baseline_digest
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A;
        carrier=declaration_ref(_rif_Jdecl))) != baseline_digest
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A; kind=SetKind)) != baseline_digest
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_B)) != baseline_digest
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A;
        reqs=(membership_formula(RIF_P, RIF_D),))) != baseline_digest
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A; eq=RIF_EQ2)) != baseline_digest
    map_plain = _rif_mk(map_body)
    map_flagged = _rif_mk(map_body; resp=(RIF_FMAP.semantic_id,))
    @test RIF._rif_descriptor_digest(map_flagged) !=
        RIF._rif_descriptor_digest(map_plain)
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A; reqs=(requirement,))) !=
        RIF._rif_descriptor_digest(_rif_mk(RIF_A))
    # Two independently built identical descriptors share identity.
    twin_a = _rif_mk(_rif_singleton(RIF_BV0); reqs=(requirement,))
    twin_b = _rif_mk(_rif_singleton(RIF_BV0); reqs=(requirement,))
    @test twin_a == twin_b
    @test isequal(twin_a, twin_b)
    @test hash(twin_a) == hash(twin_b)
    @test RIF._rif_descriptor_digest(twin_a) == RIF._rif_descriptor_digest(twin_b)
    # Caller-supplied manifests: correct accepted, wrong rejected — the manifest
    # is never caller-authoritative (RIR-ID-11).
    @test _rif_mk(RIF_A; deps=baseline.dependencies) == baseline
    @test_throws ArgumentError _rif_mk(RIF_A; deps=("rif.hardening.forged",))
    @test_throws ArgumentError _rif_mk(RIF_A; deps=(RIF_A.semantic_id,))
end

@testset "V03-3B1-RP codec attack matrix" begin
    descriptor = _rif_mk(_rif_singleton(RIF_BV0);
        reqs=(membership_formula(RIF_BV0, RIF_D),))
    bytes = RIF._encode_rif_descriptor(descriptor)
    digest = RIF._rif_descriptor_digest(descriptor)
    envelope = _rif_envelope_fields(bytes)
    magic, version, fields = envelope.magic, envelope.version, envelope.fields
    @test magic == codeunits("SetSemanticsRIFDescriptor")
    @test version == 0x01
    @test Tuple(tag for (tag, _) in fields) == (0x01, 0x02, 0x03, 0x04, 0x05,
        0x06, 0x07, 0x08, 0x09)

    # Unknown schema magic.
    forged_magic = _rif_envelope_build(codeunits("SetSemanticsRIFDescriptorX"),
        version, fields)
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(forged_magic)
    # Unknown version byte.
    @test_throws PortableArtifactVersionError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, 0x02, fields))
    # Truncated frames at multiple cut points.
    for cut in (3, 10, 30, 60, div(length(bytes), 2), length(bytes) - 1)
        @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(bytes[1:cut])
    end
    # Trailing bytes.
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        vcat(bytes, UInt8[0x00]))
    # Wrong field order (swap the first two TLV records).
    swapped = [fields[2], fields[1], fields[3:end]...]
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, swapped))
    # Duplicate field.
    duplicated = [fields[1], fields[1], fields[2:end]...]
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, duplicated))
    # Missing required field.
    missing = [fields[1:6]..., fields[8:end]...]
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, missing))
    # Forged dependency manifest: edit a byte inside the dependency list;
    # recomputation must reject (RIR-ID-11).
    forged_fields = copy(fields)
    forged_payload = copy(fields[9][2])
    forged_payload[end - 2] ⊻= 0x01
    forged_fields[9] = (0x09, forged_payload)
    @test_throws Exception RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, forged_fields))
    # Altered body bytes: corrupt the outer _wformal tag of the body payload.
    body_fields = copy(fields)
    body_payload = copy(fields[5][2])
    body_payload[1] ⊻= 0xff
    body_fields[5] = (0x05, body_payload)
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, body_fields))
    # Altered body identifier bytes: derived dependencies no longer match.
    id_offset = _rif_find_subsequence(bytes, codeunits(RIF_I.semantic_id))
    @test id_offset !== nothing
    id_forged = copy(bytes)
    id_forged[id_offset + 4] ⊻= 0x01
    @test_throws Exception RIF._parse_rif_descriptor(id_forged)
    # Altered parent / foundation digest bytes: decode succeeds (any 32 bytes
    # form a valid digest) but identity flips and revalidation rejects.
    for field_index in (1, 2)
        digest_fields = copy(fields)
        payload = copy(fields[field_index][2])
        payload[1] ⊻= 0x01
        digest_fields[field_index] = (fields[field_index][1], payload)
        decoded = RIF._parse_rif_descriptor(
            _rif_envelope_build(magic, version, digest_fields))
        @test decoded != descriptor
        @test RIF._rif_descriptor_digest(decoded) != digest
        @test_throws ArgumentError RIF._validate_rif_descriptor(decoded, _rif_state())
    end
    # Altered equality interpretation id: decodes as syntax, rejects at
    # revalidation against the known-id fixture.
    equality_fields = copy(fields)
    equality_payload = copy(fields[8][2])
    equality_payload[6] = UInt8('X')
    equality_fields[8] = (0x08, equality_payload)
    equality_decoded = RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, equality_fields))
    @test equality_decoded != descriptor
    @test RIF._rif_descriptor_digest(equality_decoded) != digest
    @test_throws ArgumentError RIF._validate_rif_descriptor(equality_decoded,
        _rif_state())
    # Authority-bit injection: an unknown TLV field rejects as a trailing /
    # unknown field (authority has no tag).
    injected = [fields..., (0x7f, Vector{UInt8}(codeunits("true")))]
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, injected))
    # Session-local descriptors reject at encode and digest.
    session_local = _rif_mk(_rif_singleton(BoundVariableTerm(1, ObjectKind)))
    @test_throws ArgumentError RIF._encode_rif_descriptor(session_local)
    @test_throws ArgumentError RIF._rif_descriptor_digest(session_local)
    # Defense in depth: crafted session-local-shaped bytes decode to a
    # session-local descriptor (syntax only) that remains unencodable and
    # undigestable.
    crafted_fields = copy(fields)
    crafted_fields[5] = (0x05,
        _rif_wformal_bytes(_rif_singleton(BoundVariableTerm(1, ObjectKind))))
    crafted = RIF._parse_rif_descriptor(_rif_envelope_build(magic, version,
        crafted_fields))
    @test RIF._rif_session_local(crafted)
    @test_throws ArgumentError RIF._encode_rif_descriptor(crafted)
    @test_throws ArgumentError RIF._rif_descriptor_digest(crafted)
    # Wrong field type: a formula node in the body field rejects.
    typed_fields = copy(fields)
    typed_fields[5] = (0x05,
        _rif_wformal_bytes(membership_formula(RIF_P, RIF_I)))
    @test_throws PortableArtifactParseError RIF._parse_rif_descriptor(
        _rif_envelope_build(magic, version, typed_fields))
    # Decode determinism: identity and byte equality across the round trip.
    decoded = RIF._parse_rif_descriptor(bytes)
    @test decoded == descriptor
    @test RIF._encode_rif_descriptor(decoded) == bytes
    @test RIF._rif_descriptor_digest(decoded) == digest
end

@testset "V03-3B1-RP failure atomicity" begin
    descriptor = _rif_mk(_rif_singleton(RIF_BV0);
        reqs=(membership_formula(RIF_BV0, RIF_D),))
    state = _rif_state()
    parent_before = theory_digest(_rif_theory)
    declarations_before = declarations(_rif_theory)
    digest_before = RIF._rif_descriptor_digest(descriptor)
    bytes_before = RIF._encode_rif_descriptor(descriptor)
    deps_before = descriptor.dependencies
    state_before = (state.parent_digest, state.foundation_digest,
        state.index_carrier, state.known_equality_interpretations,
        state.respectfulness_required)

    good_fields = _rif_envelope_fields(bytes_before)
    bad_fields = copy(good_fields.fields)
    bad_fields[1] = (0x02, good_fields.fields[1][2])
    attack_bytes = (
        vcat(bytes_before, UInt8[0x00]),
        bytes_before[1:end - 1],
        _rif_envelope_build(good_fields.magic, 0x7f, good_fields.fields),
        _rif_envelope_build(codeunits("WrongMagic"), good_fields.version,
            good_fields.fields),
        _rif_envelope_build(good_fields.magic, good_fields.version, bad_fields))
    errors = Exception[]
    for bytes in attack_bytes
        try
            RIF._parse_rif_descriptor(bytes)
        catch error
            push!(errors, error)
        end
    end
    @test length(errors) == length(attack_bytes)
    # Failed decodes throw only documented error types and leave nothing behind.
    @test all(error -> error isa Union{PortableArtifactParseError,
        PortableArtifactVersionError, PortableArtifactLimitError, ArgumentError},
        errors)
    # Failed constructor, failed validation, and failed value operations.
    @test_throws ArgumentError _rif_mk(RIF_BV0)
    @test_throws ArgumentError RIF._validate_rif_descriptor(descriptor,
        _rif_state(; parent=theory_digest(TheorySnapshot())))
    @test_throws ArgumentError RIF._rif_family_value(descriptor, RIF_A)
    @test_throws ArgumentError RIF._encode_rif_descriptor(
        _rif_mk(_rif_singleton(BoundVariableTerm(1, ObjectKind))))

    @test theory_digest(_rif_theory) == parent_before
    @test declarations(_rif_theory) == declarations_before
    @test RIF._rif_descriptor_digest(descriptor) == digest_before
    @test RIF._encode_rif_descriptor(descriptor) == bytes_before
    @test descriptor.dependencies == deps_before
    @test (state.parent_digest, state.foundation_digest, state.index_carrier,
        state.known_equality_interpretations, state.respectfulness_required) ==
        state_before
end

@testset "V03-3B1-RP design differential" begin
    # Bounded semantic-observation bridge against the design evidence module.
    # Byte equality across the two codecs is explicitly NOT required (Part 37.109).
    include(joinpath(@__DIR__, "..", "design",
        "campaign3b1_range_independent_family_prototype.jl"))
    DP = Campaign3B1RIRPrototype
    fx = DP.fixtures()
    p_design = DP.tconst("i0", :ObjKind)

    # Tiny structural comparator over the shared const/bv/union/compr/mem
    # fragment of the two ASTs.
    function observes(design, production)
        kind_matches(symbol, kind) =
            (symbol === :SetKind && kind === SetKind) ||
            (symbol === :ObjKind && kind === ObjectKind)
        if design isa DP.Term
            if design.tag === :const
                return production isa DeclaredConstantTerm &&
                    production.semantic_id == design.id &&
                    kind_matches(design.kind, production.kind)
            elseif design.tag === :bv
                return production isa BoundVariableTerm &&
                    production.index == design.n &&
                    kind_matches(design.kind, production.kind)
            elseif design.tag === :union
                return production isa UnionSetTerm &&
                    observes(design.args[1], production.left) &&
                    observes(design.args[2], production.right)
            elseif design.tag === :compr
                return production isa RIF.ComprehensionSetTerm &&
                    observes(design.args[1], production.ambient) &&
                    observes(design.args[2], production.body)
            end
            return false
        end
        design.tag === :mem || return false
        return production isa MembershipFormula &&
            observes(design.args[1], production.element) &&
            observes(design.args[2], production.set)
    end

    # (a) Constant family: both models construct/validate and produce READY values.
    @test DP.admit(fx.d_const, fx.reg) === true
    design_constant = DP.value(fx.d_const, p_design; schemas=DP.SCHEMAS)
    @test design_constant isa DP.Term
    production_constant = _rif_mk(RIF_A)
    @test RIF._validate_rif_descriptor(production_constant, _rif_state()) === true
    @test RIF._rif_family_value(production_constant, RIF_P) == RIF_A

    # (b) Alpha-equivalent families: equal identities in both models.
    design_alpha_i = DP.mkdesc(DP.lower(DP.ncompr(DP.nconst("D", :SetKind), "i",
        DP.nmem(DP.nvar("i", :ObjKind), DP.nconst("A", :SetKind)))))
    design_alpha_j = DP.mkdesc(DP.lower(DP.ncompr(DP.nconst("D", :SetKind), "j",
        DP.nmem(DP.nvar("j", :ObjKind), DP.nconst("A", :SetKind)))))
    @test DP.digest(design_alpha_i) == DP.digest(design_alpha_j)
    production_alpha_x = _rif_mk(comprehension_set(RIF_I; name=:x) do x, context
        membership_formula(x, RIF_A)
    end)
    production_alpha_z = _rif_mk(comprehension_set(RIF_I; name=:zeta) do z, context
        membership_formula(z, RIF_A)
    end)
    @test RIF._rif_descriptor_digest(production_alpha_x) ==
        RIF._rif_descriptor_digest(production_alpha_z)

    # (c) Index-dependent family: value at an index is SetKind/canonical in both.
    design_dependent = DP.value(fx.d_dep, DP.tconst("i1", :ObjKind); schemas=DP.SCHEMAS)
    @test design_dependent isa DP.Term && design_dependent.kind === :SetKind
    production_dependent = RIF._rif_family_value(_rif_mk(_rif_singleton(RIF_BV0)), RIF_P)
    @test production_dependent isa FormalTerm &&
        formal_kind(production_dependent) === SetKind &&
        is_portable(production_dependent) &&
        !(production_dependent isa RIF._ScopedRecipeSet)

    # (d) Qualification: unmet defers in both, met is ready in both.
    design_unmet = DP.value(fx.d_qual, p_design; schemas=DP.SCHEMAS)
    @test design_unmet isa DP.DeferredRecipe
    design_met = DP.value(fx.d_qual, p_design;
        current_facts=Set{Tuple{Symbol,DP.Term,String}}([(:membership, p_design, "D")]),
        schemas=DP.SCHEMAS)
    @test design_met isa DP.Term
    production_qualified = _rif_mk(_rif_singleton(RIF_BV0);
        reqs=(membership_formula(RIF_BV0, RIF_D),))
    @test RIF._rif_family_value(production_qualified, RIF_P) isa RIF._ScopedFamilyValue
    @test RIF._rif_family_value(production_qualified, RIF_P;
        context=_rif_fact_context(RIF_P, RIF_D)) == _rif_singleton(RIF_P)

    # (e) Depth-2 substitution: each model satisfies its own oracle and both
    # land the substituted variable on the same observable de Bruijn index.
    design_domain = "rif.hardening.diff.D"
    design_target = "rif.hardening.diff.A"
    design_body = DP.tcompr(DP.tconst(design_domain, :SetKind),
        DP.fmem(DP.tbv(1, :ObjKind), DP.tconst(design_target, :SetKind)))
    design_result = DP.subst(design_body, 0, DP.tbv(0, :ObjKind))
    design_oracle = DP.tcompr(DP.tconst(design_domain, :SetKind),
        DP.fmem(DP.tbv(1, :ObjKind), DP.tconst(design_target, :SetKind)))
    @test design_result == design_oracle
    production_body = RIF.ComprehensionSetTerm(
        DeclaredConstantTerm(design_domain, SetKind), ObjectKind,
        membership_formula(BoundVariableTerm(1, ObjectKind),
            DeclaredConstantTerm(design_target, SetKind)),
        RIF._SET_CALCULUS_SEAL)
    production_result = substitute_bound(production_body, RIF_BV0; index=0)
    @test production_result == production_body
    @test observes(design_result, production_result)

    # (f) Descriptor field mutation flips identity in both models.
    @test DP.digest(DP.mkdesc(DP.tconst("A", :SetKind); parent="T0b")) !=
        DP.digest(fx.d_const)
    other_root = TheorySnapshot()
    other_theory, _ = _rif_declare_set(other_root, "rif.hardening.diff-other", "O")
    @test RIF._rif_descriptor_digest(_rif_mk(RIF_A;
        parent=theory_digest(other_theory))) !=
        RIF._rif_descriptor_digest(_rif_mk(RIF_A))

    # (g) Codec round trip preserves identity in both models.
    design_decoded = DP.decode_descriptor(DP.encode(fx.d_const), DP.SCHEMAS)
    @test DP.digest(design_decoded) == DP.digest(fx.d_const)
    production_decoded = RIF._parse_rif_descriptor(
        RIF._encode_rif_descriptor(production_constant))
    @test production_decoded == production_constant
    @test RIF._rif_descriptor_digest(production_decoded) ==
        RIF._rif_descriptor_digest(production_constant)
end
