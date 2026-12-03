# Campaign 3B1-RP Repair — Dedicated Regression & Bounded Adversarial Suite
#
# Covers:
#   - IV-3B1RP-01 (P1): Portable decoder MUST reject session-local wire payloads
#     (open BV >= 1 in body or membership_requirements, including ill-kinded combinations).
#   - Contract D: Valid nested BV1 under inner binder and in-memory session-local
#     construction remain preserved.
#   - IV-3B1RP-02: ParameterTerm closure & replay boundary probes.

using Test
using SetSemantics

const SS = SetSemantics

function craft_rif_wire(parent_digest, foundation_digest, index_carrier, index_kind,
        body, membership_requirements, respectfulness_requirements, eq_id, dependencies)
    io = IOBuffer()
    SS._wstr(io, SS._RIF_DESCRIPTOR_SCHEMA)
    SS._wbyte(io, SS._RIF_DESCRIPTOR_VERSION)
    SS._rif_wfield(io, 0x01, SS._rif_payload(b -> SS._rif_wdigest_raw(b, parent_digest)))
    SS._rif_wfield(io, 0x02, SS._rif_payload(b -> SS._rif_wdigest_raw(b, foundation_digest)))
    SS._rif_wfield(io, 0x03, SS._rif_payload(b -> begin
        SS._wstr(b, index_carrier.semantic_id)
        SS._rif_wdigest_raw(b, index_carrier.digest)
    end))
    SS._rif_wfield(io, 0x04, SS._rif_payload(b -> SS._wkind(b, index_kind)))
    SS._rif_wfield(io, 0x05, SS._rif_payload(b -> SS._wformal(b, body)))
    SS._rif_wfield(io, 0x06, SS._rif_payload(b -> begin
        SS._wu32(b, length(membership_requirements))
        foreach(r -> SS._wformal(b, r), membership_requirements)
    end))
    SS._rif_wfield(io, 0x07, SS._rif_payload(b -> begin
        SS._wu32(b, length(respectfulness_requirements))
        foreach(id -> SS._wstr(b, id), respectfulness_requirements)
    end))
    SS._rif_wfield(io, 0x08, SS._rif_payload(b -> SS._wstr(b, eq_id.id)))
    SS._rif_wfield(io, 0x09, SS._rif_payload(b -> begin
        SS._wu32(b, length(dependencies))
        foreach(id -> SS._wstr(b, id), dependencies)
    end))
    return take!(io)
end

@testset "Campaign 3B1-RP Repair Regression (IV-3B1RP-01 & Bounded Adversarial)" begin
    t0 = TheorySnapshot()
    t1, I_decl = declare_object(t0, "rep.index.I", "I")
    t2, D_decl = declare_object(t1, "rep.domain.D", "D")
    t3, A_decl = declare_object(t2, "rep.const.A", "A")
    t4, p_decl = declare_object(t3, "rep.elem.p", "p")

    I_ref = declaration_ref(I_decl)
    I_term = DeclaredConstantTerm("rep.index.I", SetKind)
    D_term = DeclaredConstantTerm("rep.domain.D", SetKind)
    A_term = DeclaredConstantTerm("rep.const.A", SetKind)
    p_term = DeclaredConstantTerm("rep.elem.p", ObjectKind)
    eq_id = SS._RIFEqualityInterpretationID("rep.foundation.set-equality.v1")
    pd = theory_digest(t4)
    fd = semantic_digest(foundation(t4))
    state = SS._RIFValidationState(pd, fd, I_ref, ("rep.foundation.set-equality.v1",), ())

    mk_sing(amb, el) = singleton_set(amb, el; context=FormationContext((membership_formula(el, amb),)))

    @testset "1. IV-3B1RP-01: Portable decoder rejects open BV >= 1 wire payloads" begin
        # Case 1a: Open BV1 + wrong kind (ObjectKind != SetKind)
        b_bv1_obj = craft_rif_wire(pd, fd, I_ref, ObjectKind,
            BoundVariableTerm(1, ObjectKind), (), (), eq_id, (I_ref.semantic_id,))
        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(b_bv1_obj)

        # Case 1b: Open BV1 + valid SetKind body
        body_bv1_set = mk_sing(I_term, BoundVariableTerm(1, ObjectKind))
        deps_1b = SS._rif_derived_dependencies(body_bv1_set, (), (), I_ref)
        b_bv1_set = craft_rif_wire(pd, fd, I_ref, ObjectKind,
            body_bv1_set, (), (), eq_id, deps_1b)
        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(b_bv1_set)

        # Case 1c: Closed body (BV0), but open BV1 in membership_requirements
        body_bv0 = mk_sing(I_term, BoundVariableTerm(0, ObjectKind))
        req_bv1 = membership_formula(BoundVariableTerm(1, ObjectKind), D_term)
        deps_1c = SS._rif_derived_dependencies(body_bv0, (req_bv1,), (), I_ref)
        b_req_bv1 = craft_rif_wire(pd, fd, I_ref, ObjectKind,
            body_bv0, (req_bv1,), (), eq_id, deps_1c)
        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(b_req_bv1)

        # Case 1d: Higher open index BV2
        b_bv2 = craft_rif_wire(pd, fd, I_ref, ObjectKind,
            BoundVariableTerm(2, SetKind), (), (), eq_id, (I_ref.semantic_id,))
        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(b_bv2)
    end

    @testset "2. Contract D: Valid nested BV1 and in-memory session-local preserved" begin
        # Valid nested BV1 inside comprehension (inner binder is x=BV0, outer implicit index is i=BV1)
        pred = membership_formula(BoundVariableTerm(0, ObjectKind), mk_sing(I_term, BoundVariableTerm(1, ObjectKind)))
        comp_body = ComprehensionSetTerm(A_term, ObjectKind, pred, SS._SET_CALCULUS_SEAL)
        d_nested = SS._RangeIndependentFamilyDescriptor(pd, fd, I_ref, ObjectKind, comp_body, (), (), eq_id)
        @test !SS._rif_session_local(d_nested)
        wire = SS._encode_rif_descriptor(d_nested)
        parsed = SS._parse_rif_descriptor(wire)
        @test parsed == d_nested
        @test SS._encode_rif_descriptor(parsed) == wire
        @test SS._validate_rif_descriptor(parsed, state; index_kind=ObjectKind) === true

        # Valid in-memory session-local descriptor still constructible, rejected at portable boundaries
        d_sl = SS._RangeIndependentFamilyDescriptor(pd, fd, I_ref, ObjectKind,
            mk_sing(I_term, BoundVariableTerm(1, ObjectKind)), (), (), eq_id)
        @test SS._rif_session_local(d_sl) === true
        @test_throws ArgumentError SS._encode_rif_descriptor(d_sl)
        @test_throws ArgumentError SS._validate_rif_descriptor(d_sl, state)
    end

    @testset "3. IV-3B1RP-02: ParameterTerm boundary probes" begin
        param_k = ParameterTerm("rep.param.k", ObjectKind)
        body_p = mk_sing(I_term, param_k)
        d_p = SS._RangeIndependentFamilyDescriptor(pd, fd, I_ref, ObjectKind, body_p, (), (), eq_id)
        @test !SS._rif_session_local(d_p)
        wire_p = SS._encode_rif_descriptor(d_p)
        @test SS._parse_rif_descriptor(wire_p) == d_p
        # Parameter substitution preserves closedness and produces expected term
        val_p = SS._rif_family_value(d_p, p_term)
        @test val_p == body_p
    end
end
