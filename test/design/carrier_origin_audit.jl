# EXPERIMENTAL / NON-PRODUCTION / NOT PUBLIC API.
# Falsifies architecture assumptions against existing APIs. No shadow foundation,
# carrier issuer, schema implementation, or production test integration.
using Test
using SetSemantics
using TOML

@testset "Campaign 3A.1 existing carrier-origin boundaries" begin
    root = TheorySnapshot()
    @test foundation_id(foundation(root)) == "setsemantics.foundation.semantic-set-core.v1"
    # Set-valued elements are representable. Admission is declaration authority,
    # not a theorem constructing a replacement image.
    candidate = set_candidate(root, "CO.sets", "Sets", SetKind)
    @test candidate.element_kind === SetKind
    obligations = required_obligations(root, candidate)
    @test length(obligations) == 3
    evidence = Tuple(assume_obligation(root, candidate, label) for (label, _) in obligations)
    @test all(e -> verification_class(e) === Assumed, evidence)
    next, admitted = admit_mathematical(root, candidate, evidence)
    @test length(declarations(root)) == 0
    @test length(declarations(next)) == 1
    @test formal_kind(formal_symbol(admitted)) === SetKind
    @test theory_digest(next) != theory_digest(root)

    I = DeclaredConstantTerm("CO.index", SetKind)
    U = DeclaredConstantTerm("CO.carrier", SetKind)
    Sets = formal_symbol(admitted)
    f = formal_total_map("CO.f", I, Sets; result_kind=SetKind)
    i = ParameterTerm("CO.i", ObjectKind)
    ic = FormationContext(membership_formula(i, I))
    fi = map_apply_term(f, i; context=ic)
    @test formal_kind(fi) === SetKind
    @test_throws ArgumentError comprehension_set(fi; context=ic) do _
        BottomFormula()
    end
    @test_throws ArgumentError comprehension_set(product_set(I, fi); context=ic) do _
        BottomFormula()
    end
    bounded = comprehension_set(U) do _
        BottomFormula()
    end
    @test bounded isa ComprehensionSetTerm
    @test_throws ArgumentError comprehension_set(bounded) do _
        BottomFormula()
    end

    # Actual correction to a possible design assumption: atomic SetKind binder
    # variables already pass structural formation. This is bounded by Sets and
    # supplies neither an unbounded existential nor a persistent declaration.
    existence = exists_in(Sets; kind=SetKind) do carrier
        forall_in(I) do index, c
            forall_in(map_apply_term(f, index; context=c); context=c) do x
                membership_formula(x, carrier)
            end
        end
    end
    @test existence isa ExistsInFormula
    @test existence.domain == Sets && existence.binder_kind === SetKind
    @test is_closed(existence) && is_portable(existence)
    local_formula = exists_in(Sets; kind=SetKind) do carrier, c
        family = set_family(I, carrier; context=c) do _
            empty_set(carrier)
        end
        # Post-v0.2.1 contract (BIND-11 zero-capture / BIND-14 source
        # retention; re-audited in the v0.2.2 continuation campaign): a
        # family whose body references the still-surface carrier is retained
        # as a deferred scoped recipe instead of lowering eagerly. Mixing
        # that deferred family into a membership over the still-surface
        # carrier never becomes canonical: the surface construction is
        # session-local and is rejected at every canonical boundary
        # (closure, portability, canonicalize, digest). Verified by direct
        # probe under Julia 1.13.1 on the continuation candidate.
        @test family isa SetSemantics._ScopedSetFamily
        mixed = forall_in(carrier; context=c) do x, xc
            set_membership_formula(x, indexed_union(family); context=xc)
        end
        @test !is_closed(mixed) && !is_portable(mixed)
        @test_throws ArgumentError canonicalize(mixed)
        @test_throws ArgumentError semantic_digest(mixed)
        membership_formula(carrier, Sets)
    end
    @test is_closed(local_formula) && is_portable(local_formula)
    identity = ImpliesFormula(existence, existence)
    @test proof_accepted(check_certificate(ProofCertificate((HypothesisNode(1),
        ImplicationIntroNode(existence, 1)), 2); goal=identity))
    @test !proof_accepted(check_certificate(ProofCertificate((HypothesisNode(1),), 1);
        goal=existence))

    # Existing existential elimination enforces freshness and conclusion scope.
    eigen = ParameterTerm("CO.local", SetKind)
    independent = membership_formula(I, Sets)
    safe = ProofCertificate((HypothesisNode(1), HypothesisNode(2),
        ExistsElimNode(1, eigen, 2)), 3)
    @test proof_accepted(check_certificate(safe;
        context=ProofContext((existence, independent)), goal=independent))
    escaping = ProofCertificate((HypothesisNode(1), HypothesisNode(3),
        ExistsElimNode(1, eigen, 2)), 3)
    @test !proof_accepted(check_certificate(escaping;
        context=ProofContext((existence,)), goal=membership_formula(eigen, Sets)))
    @test length(declarations(next)) == 1

    # Independent finite oracles: oversize coverage is enough; relative checking
    # misses omitted elements; collecting one relational witness is not all.
    values = Dict(1 => Set((2, 3)), 2 => Set((4,)))
    cover = Set((2, 3, 4, 9))
    exact = union(values[1], values[2])
    @test all(v -> issubset(v, cover), Base.values(values))
    @test cover != exact
    @test all(x -> !(x in exact) || x in cover, exact)
    omitted = Set((2, 3))
    @test all(x -> !(x in exact) || x in omitted, omitted)
    @test !issubset(exact, omitted)
    relation_values = (Set((2,)), Set((7,)))
    @test union(relation_values[1]) != union(relation_values...)

    # Local metadata is offline. Design completion never resolves the gap.
    gaps = TOML.parsefile(joinpath(@__DIR__, "..", "papers", "gaps.toml"))
    gap = only(filter(g -> g["id"] == "GAP-PC001-002", gaps["gap"]))
    @test gap["status"] == "OPEN"
    @test gap["implementation_status"] == "NOT_IMPLEMENTED"
    @test !gap["incorrect_behavior"]
end
