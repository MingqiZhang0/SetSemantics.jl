# Campaign 3B1-PP-IV: Real Isolated Production Source Mutation Runner
# Each mutant modifies an isolated copy of `src/theory/carrier_origin.jl` and runs
# our independent verification oracle in a fresh Julia 1.13.1 subprocess.

const REPO_ROOT = normpath(joinpath(@__DIR__, "..", ".."))
const JULIA_EXE = Base.julia_cmd().exec[1]

struct RealMutant
    id::String
    description::String
    relpath::String
    target::String
    replacement::String
    oracle_expr::String
end
RealMutant(id, desc, target, repl, oracle) =
    RealMutant(id, desc, joinpath("src", "theory", "carrier_origin.jl"), target, repl, oracle)

const MUTANTS = RealMutant[
    RealMutant(
        "RM01",
        "Schema-only issuer resolution in _lookup_issuer_entry",
        "entry.spec == spec && return entry",
        "entry.spec.schema == spec.schema && return entry",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec1 = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        spec2 = S._OriginIssuerSpec(t0.profile.digest, "issuer.impostor", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec1, "cap", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d_imp = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec2, ObjectKind, eq1, art, "X")
        @test_throws ArgumentError S._verify_carrier_origin(reg, d_imp)
        """
    ),
    RealMutant(
        "RM02",
        "Skip existence basis capability match in _validate_existence_basis",
        "basis.capability_id == expected_capability_id || throw(ArgumentError(",
        "true || throw(ArgumentError(",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        r = S._verify_carrier_origin(reg, d)
        cand = S._constructed_carrier_candidate(t0, d)
        obs = Tuple(assume_obligation(t0, cand, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity"))
        bad_basis = S._assume_carrier_existence(d, "cap.wrong", "wrong")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d, r, bad_basis, obs, reg)
        """
    ),
    RealMutant(
        "RM03",
        "Skip per-carrier setoid obligation validation in _validate_constructed_obligations",
        "length(evidence) == length(required) || throw(ArgumentError(\"missing carrier setoid obligation\"))",
        "return nothing # mutated: skipped obligation validation",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        r = S._verify_carrier_origin(reg, d)
        basis = S._assume_carrier_existence(d, "cap.real", "ok")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d, r, basis, (), reg)
        """
    ),
    RealMutant(
        "RM04",
        "Skip defensive receipt digest check in _admit_constructed_carrier",
        "receipt.digest == fresh_receipt.digest || throw(ArgumentError(",
        "true || throw(ArgumentError(",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d1 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X1")
        d2 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X2")
        r1 = S._verify_carrier_origin(reg, d1)
        cand2 = S._constructed_carrier_candidate(t0, d2)
        obs2 = Tuple(assume_obligation(t0, cand2, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity"))
        basis2 = S._assume_carrier_existence(d2, "cap.real", "ok")
        @test_throws ArgumentError S._admit_constructed_carrier(t0, d2, r1, basis2, obs2, reg)
        """
    ),
    RealMutant(
        "RM05",
        "Skip hidden dependency check in _verify_carrier_origin",
        "ref in descriptor.dependencies || throw(ArgumentError(",
        "true || throw(ArgumentError(",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        cB = set_candidate(t0, "B", "B", ObjectKind)
        t0, setB = declare_set(t0, "B", "B", ObjectKind, Tuple(assume_obligation(t0, cB, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=(declaration_ref(setB),))),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        @test_throws ArgumentError S._verify_carrier_origin(reg, d)
        """
    ),
    RealMutant(
        "RM06",
        "Drop equality_interpretation from _carrier_identity (PP-G03)",
        "        string(descriptor.element_kind),\r\n        descriptor.equality_interpretation.id,\r\n        _parameter_digest(descriptor.parameter).hex\r\n    ), \"\\0\")",
        "        string(descriptor.element_kind),\r\n        \"FIXED_EQ\",\r\n        _parameter_digest(descriptor.parameter).hex\r\n    ), \"\\0\")",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        eq2 = S._RIFEqualityInterpretationID("eq.v2")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d1 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        d2 = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq2, art, "X")
        @test S._carrier_identity(d1) != S._carrier_identity(d2)
        """
    ),
    RealMutant(
        "RM07",
        "Reintroduce IV-3B1PP-01: restrict _check_signature_symbols! to primitive SetDeclaration only",
        joinpath("src", "theory", "research_declarations.jl"),
        "(found isa Union{ObjectDeclaration,Definition} || _is_set_declaration(found)) ||",
        "found isa Union{ObjectDeclaration,Definition,SetDeclaration} ||",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        t0, obj0 = declare_object(t0, "a0", "a0")
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        r = S._verify_carrier_origin(reg, d)
        cand = S._constructed_carrier_candidate(t0, d)
        obs = Tuple(assume_obligation(t0, cand, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity"))
        basis = S._assume_carrier_existence(d, "cap.real", "ok")
        t1, X = S._admit_constructed_carrier(t0, d, r, basis, obs, reg)
        phi = MembershipFormula(formal_symbol(obj0), formal_symbol(X))
        ax_ok = try
            t2, ax = declare_axiom(t1, "ax.x", "ax", phi)
            declaration_ref(X) in dependencies(ax)
        catch
            false
        end
        @test ax_ok
        """
    ),
    RealMutant(
        "RM08",
        "Reintroduce IV-3B1PP-02: accept unsealed existence basis subtype in _validate_existence_basis",
        joinpath("src", "theory", "carrier_origin.jl"),
        "basis isa _AssumedExistenceBasis || throw(ArgumentError(",
        "true || throw(ArgumentError(",
        """
        using Test, SetSemantics
        const S = SetSemantics
        struct _MutFakeBasis <: S._AbstractCarrierExistenceBasis
            origin_id::SemanticDigest
            foundation_digest::SemanticDigest
            capability_id::String
            digest::SemanticDigest
        end
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        r = S._verify_carrier_origin(reg, d)
        cand = S._constructed_carrier_candidate(t0, d)
        obs = Tuple(assume_obligation(t0, cand, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity"))
        fake = _MutFakeBasis(S._structural_origin_id(d), t0.profile.digest, "cap.real", S._hash_fields("FAKE", "1"))
        @test_throws ArgumentError S._validate_existence_basis(fake, S._structural_origin_id(d), t0.profile.digest, "cap.real")
        """
    ),
    RealMutant(
        "RM09",
        "Drop carrier_origin.existence assumption propagation in provenance.jl",
        joinpath("src", "theory", "provenance.jl"),
        "push!(assumptions, AdmissionAssumptionRef(entry.digest,\r\n                \"carrier_origin.existence\", evidence.existence_basis.digest))",
        "nothing # mutated: dropped existence assumption propagation",
        """
        using Test, SetSemantics
        const S = SetSemantics
        t0 = TheorySnapshot()
        cA = set_candidate(t0, "A", "A", ObjectKind)
        t0, setA = declare_set(t0, "A", "A", ObjectKind, Tuple(assume_obligation(t0, cA, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity")))
        t0, obj0 = declare_object(t0, "a0", "a0")
        eq1 = S._RIFEqualityInterpretationID("eq.v1")
        spec = S._OriginIssuerSpec(t0.profile.digest, "issuer.alpha", "S.Op", 1)
        reg = S._ClosedIssuerRegistry((S._RegisteredIssuerEntry(spec, "cap.real", "1.0", S._hash_fields("T","1"), d -> (ok=true, extracted_refs=())),))
        art = S._OriginParameterArtifact("S.Op", 1, UInt8[1], (declaration_ref(setA),), ())
        d = S._CarrierOriginDescriptor(t0.digest, t0.profile.digest, spec, ObjectKind, eq1, art, "X")
        r = S._verify_carrier_origin(reg, d)
        cand = S._constructed_carrier_candidate(t0, d)
        obs = Tuple(assume_obligation(t0, cand, l) for l in ("setoid.reflexivity","setoid.symmetry","setoid.transitivity"))
        basis = S._assume_carrier_existence(d, "cap.real", "ok")
        t1, X = S._admit_constructed_carrier(t0, d, r, basis, obs, reg)
        phi = MembershipFormula(formal_symbol(obj0), formal_symbol(X))
        stmt = ImpliesFormula(phi, phi)
        pf = checked_proof(t1, stmt, (), ProofCertificate((HypothesisNode(1), ImplicationIntroNode(phi, 1)), 2))
        t2, thm = declare_theorem(t1, "thm.x", "thm", stmt, pf)
        exp = explain(t2, thm)
        @test any(a -> a.label == "carrier_origin.existence", exp.admission_assumptions)
        """
    ),
]

function run_mutant(m::RealMutant)
    mktempdir() do tmp
        cp(joinpath(REPO_ROOT, "Project.toml"), joinpath(tmp, "Project.toml"))
        if isfile(joinpath(REPO_ROOT, "Manifest.toml"))
            cp(joinpath(REPO_ROOT, "Manifest.toml"), joinpath(tmp, "Manifest.toml"))
        end
        cp(joinpath(REPO_ROOT, "src"), joinpath(tmp, "src"))

        target_file = joinpath(tmp, m.relpath)
        src = read(target_file, String)
        if !occursin(m.target, src)
            return (:INVALID, "target snippet not found")
        end
        mutated = replace(src, m.target => m.replacement; count=1)
        write(target_file, mutated)

        out = IOBuffer()
        err = IOBuffer()
        cmd = `$JULIA_EXE --startup-file=no --project=$tmp -e $(m.oracle_expr)`
        proc = run(pipeline(ignorestatus(cmd); stdout=out, stderr=err))
        out_str = String(take!(out)) * "\n" * String(take!(err))
        if proc.exitcode == 0
            return (:SURVIVED, "oracle passed on mutated source")
        elseif occursin("Test Failed", out_str) || occursin("TestSetException", out_str) || occursin("Did not throw", out_str)
            return (:KILLED, "killed by test assertion")
        else
            return (:INFRASTRUCTURE_FAILURE, first(split(strip(out_str), '\n')))
        end
    end
end

println("Running $(length(MUTANTS)) real isolated production source mutations...")
killed = 0
for m in MUTANTS
    status, detail = run_mutant(m)
    println("$(m.id) [$status] $(m.description) -> $detail")
    status === :KILLED && (global killed += 1)
end
println("Summary: $killed/$(length(MUTANTS)) KILLED")
exit(killed == length(MUTANTS) ? 0 : 1)
