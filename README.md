# SetSemantics.jl

SetSemantics.jl provides small Julia protocols for mathematical sets,
relations, maps, quotients, and evidence. It does not treat mathematical sets
as Julia collections or attempt to prove arbitrary theorems. The package
includes predicate-defined sets, proposition-bound subset inclusions, map
restriction, lazy image/preimage descriptors, indexed families, quotient
classes, and a private operation-descent experiment. It has no non-stdlib
runtime dependencies.

The current package release is v0.2.2. See the [release seal report](docs/V0.2.2_Release_Seal_Report.md)
for its scope, limits, and qualification. The historical v0.2.1 [release seal report](docs/V0.2.1_Release_Seal_Report.md),
v0.2.0 [release notes](docs/V0.2_Release_Notes.md), and [release seal](docs/V0.2_Release_Seal.md) remain available.

## Phase F formal set calculus

Phase F adds ambient-scoped formal set syntax. These constructors build
portable mathematical expressions; they do not enumerate mathematical sets.
The examples assume `X`, `A`, `B`, and `I` are `SetKind` formal terms, `a` is
an `ObjectKind` term, and `ctx` contains the formation fact `a ∈ X`.

```julia
E = empty_set(X)
S = singleton_set(X, a; context=ctx)
U = union_set(X, A, B)

C = comprehension_set(X) do x, local_ctx
    membership_formula(x, A)
end

PX = power_set(X)

F = set_family(I, X) do i, local_ctx
    empty_set(X)
end
IU = indexed_union(F)
II = indexed_intersection(F)

x = ParameterTerm("example-x", ObjectKind)
x_context = FormationContext(membership_formula(x, X))
set_membership_formula(x, IU; context=x_context) # ExistsInFormula

empty_family = set_family(empty_set(I), X) do i
    empty_set(X)
end
# Membership in indexed_union(empty_family) quantifies over I with a
# Bottom conjunction; indexed_intersection uses a Bottom implication.
```

`set_membership_formula` gives Phase F semantic membership. The older
`membership_formula` and `subset_formula` remain atomic. `PowerSet` is formal
and never materialized. Its membership includes the core subset proposition.
`set_inclusion_formula` is relative to a chosen ambient. Core `forall_in` and
`exists_in` remain atomic; `forall_in_set` and `exists_in_set` elaborate
ambient-scoped Phase F domains semantically. PowerSet is unsupported as a
semantic quantifier domain. Indexed union and intersection elaborate to bounded
existential and universal formulas without iterating indices, even for
infinite index sets. FiniteSet entry count is not mathematical cardinality;
entry order and duplicates remain syntax. Runtime judgments remain evidence,
distinct from kernel-checked proofs. Set extensional equivalence is expressed
with `set_extensional_equivalence_formula`, never Julia equality.

Phase-F set constructors are bounded over a core formation context `X`.
Derived subsets such as `A ∪ B` or `{x ∈ X | P(x)}` inherit `X` as their
formation and equality context; they are semantic subsets, not independent
setoid contexts. A family indexed by a semantic subset `S ⊆ I` is formed over
`I` and guarded semantically by membership in `S`.

Core formation domains are SetKind atomic contexts and recursively formed
products: both factors of a product must themselves be core domains. A
semantic Phase-F set cannot become a formation domain by appearing inside a
product, including at a nested depth. A SetKind map application remains a
well-formed term qualified in its declared target, but does not automatically
become a formation domain or a valid product factor. Ordinary ObjectKind map
applications keep their target-membership qualification.

## Phase G formal maps and relations

When `X`, `D`, `Y`, and `Z` are formal set terms and `f` and `g` are
signature-known formal maps, Phase G builds map and relation expressions in
the existing formula language:

```julia
idY = identity_map(Y)
gf = compose_maps(g, f)                 # requires an exact target/domain match
left_identity = map_extensional_equivalence_formula(compose_maps(idY, f), f)

preimage = map_preimage_set(f, B)        # B is a Phase-F subset of target(f)
image = map_image_set(f, A)              # A is a Phase-F subset of domain(f)
graph = map_graph_relation(f)
restricted = restrict_relation(R, A, B) # A ⊆ left(R), B ⊆ right(R)

injectivity = map_injective_formula(f)
bijection = map_bijective_formula(f)
descent_obligations = map_relation_respectfulness_formula(f, R, S)
```

Map signatures keep their ambient source, actual application domain, and
target distinct. Applications and map properties use the actual domain.
Composition requires the inner target to be exactly the outer map's actual
domain and requires matching element kinds; it does not transport membership
along a subset inclusion. Atomic map and relation endpoints use core formation
domains; Phase-F semantic subsets remain semantic subsets. Full map
extensionality requires the complete signatures to match, including source.
For partial `f : D ⊆ X → Y`, the right unit changes the composite's source, so
it is expressed by action equivalence:

```julia
left = compose_maps(identity_map(Y), f)
map_extensional_equivalence_formula(left, f) # same complete signature

right = compose_maps(f, identity_map(D))
map_action_equivalence_formula(right, f)     # same action on D into Y
map_extensional_equivalence_formula(right, f) # rejected: sources differ
```

`map_action_equivalence_formula` requires the same actual domain, target, and
argument/result kinds. It states pointwise agreement and leaves each map's
complete structural signature intact. General partial-map composition remains
deferred because its natural domain is a semantic subset that is not
automatically a formation domain.

Image, preimage, range, and fibers are Phase-F bounded set expressions and do
not enumerate elements. Relation restriction keeps the original endpoint
formation domains and adds semantic subset guards. Map restriction to a
Phase-F subset remains deferred because a semantic membership guard is not
formation evidence for a map application. Map and relation syntax does not
imply respectfulness, injectivity, surjectivity, bijectivity, or descent.
A bijectivity formula does not construct an inverse map, and runtime behavior
does not prove any formal map or relation property. Descent formulas state
explicit hypotheses and respectfulness criteria. For example,
`quotient_descent_requirements_formula(f, R, S)` is a proposition to be proved;
it does not construct a quotient map or quotient object. A complete criterion
can be KernelChecked from explicit setoid and respectfulness premises.

Canonical `InclusionMap`, `FirstProjection`, `SecondProjection`, and
`ProductMap` are deferred until certified formation transport and generic
product elimination are represented honestly.

## Semantic contracts

- `Judgment` separates outcome (`Affirmed`, `Denied`, `Unknown`, or
  `NotApplicable`) from evidence basis (`Established` or
  `AssumptionDependent`). `Established` means accepted under the provider or
  evidence contract, not machine-checked theoremhood; judgments do not convert
  to `Bool`. Evidence is proposition-scoped: assumptions are propagated only
  to conclusions that logically depend on them.
- Equivalence-law assumptions do not change raw `relates(eq, x, y)` results.
  Quotient judgments such as `same_class` and quotient-element membership
  inherit quotient-validity evidence where that validity matters.
- `same_context(a, b)` means the descriptors are identified as the same direct
  mathematical context for endpoint use, without transport, conversion,
  coercion, or isomorphism. Its generic fallback is `Unknown`. Equal
  `PredicateSet` descriptors do not establish context identity; each set has
  private nominal identity.
- `membership` is a provider protocol. Missing capability raises `MethodError`
  and is distinct from mathematical `Unknown` or `NotApplicable`. Providers
  may explicitly return `NotApplicable` when membership does not apply.
- `subseteq(A, B)` returns a mathematical `Judgment`. Its generic rule knows
  only reflexivity from affirmative direct context identity; unrelated or
  merely similar contexts remain `Unknown`. `SubsetInclusion` binds accepted
  evidence to its two endpoints. `assume_subset` records an explicit
  assumption, while `subset_inclusion` asks the provider for accepted evidence.
- Third-party set, relation, and map types participate by implementing the
  relevant `SetSemantics` methods; no SetSemantics superclass is required.
- `domain_inclusion(f)` provides proposition-bound evidence for
  `domain(f) ⊆ source(f)`. `restrict(f, D, inclusion)` requires evidence for
  `D ⊆ domain(f)` and returns a partial map with actual domain `D`, while
  preserving the original ambient source and target.
- A partial map `f : D ⊆ X → Y` applies when membership in its actual domain
  `D` is accepted. Ambient membership in `X` is an optional consistency check:
  an unavailable method or an `Unknown` result does not block application,
  while `Denied` or `NotApplicable` evidence conflicts with the accepted
  inclusion.
- Map composition requires affirmed `same_context` evidence between the output
  and input endpoints. Target membership is optional validation: an unavailable
  method, `Affirmed`, and `Unknown` succeed; `Denied` raises
  `TargetViolationError`; and `NotApplicable` raises
  `MapMembershipNotApplicableError`.
- A quotient class stores a representative but is not that representative.
  Construction requires a valid `QuotientSet` and accepted representative
  membership. `same_class` is mathematical comparison; Julia `==`, `isequal`,
  `hash`, `Dict`, and `Set` retain conservative software identity semantics.
- `composition_context_evidence(f)` reports the direct same-context evidence
  for the intermediate endpoint of a composite; it does not summarize all
  assumptions affecting the composite map or its domain.
- Quotient creation does not copy carrier operations. Private descent samples
  check supplied implications only; they do not prove a universal law.
- `ImageSet` and `PreimageSet` are lazy mathematical set descriptors, not
  enumerable collections. Generic image membership is `Unknown` because it
  requires an existential solver; target membership alone does not establish
  image membership or image containment in the declared target. Preimage
  membership checks actual-domain membership and then applies the map.
- `IndexedFamily` stores an index context and a rule. It does not imply integer
  indices, finite storage, iteration, an array representation, or a common
  Julia concrete type for all family values.

Reference constructors `SetSemantics.Relation`, `SetSemantics.Map`, and
`SetSemantics.PartialMap` are qualified to avoid collision-prone names in
`using SetSemantics`. Julia 1.13 or newer is required.

## Formal reasoning and Phase D theory admission

The initial Phase D layer separates formal syntax identity from theory
admission. `semantic_digest` uses a deterministic, domain-separated SHA-256
encoding for the package's known portable formal IR. A `SymbolDescriptor`
keeps a stable `semantic_key` separate from its presentation-only
`display_name`. `VerificationClass` is independent of both the v0.1 judgment
evidence basis and the formal syntax portability class.

`TheorySnapshot` values are immutable. Extending one returns a new snapshot
whose digest includes the exact parent environment and declaration identity.
The declaration's own ID uses its foundation, semantic key, intrinsic content,
and actual dependency references; unrelated earlier declarations do not change
it. Admission remains specific to a parent theory, and lookup resolves only in
that theory's ancestry. A Phase D snapshot admits only package-owned portable
declarations. An admitted object is `AdmissionChecked`, meaning its admission
conditions were checked, without asserting a proof of further properties.
For example:

```julia
root = TheorySnapshot()
theory, x_declaration = declare_object(root, "example.x", "x")
x = formal_symbol(x_declaration)
```

This registers an uninterpreted `ObjectKind` symbol in the theory. Primitive
set, map, and relation declarations require explicit formal obligation
evidence before admission. Construct a candidate, inspect its package-generated
obligations, then supply `AssumedObligation` or `ProvenObligation` items in
canonical order:

```julia
root = TheorySnapshot()
candidate = set_candidate(root, "example.S", "S", ObjectKind)
evidence = Tuple(assume_obligation(root, candidate, label)
    for (label, _) in required_obligations(candidate))
theory, set_declaration = admit_mathematical(root, candidate, evidence)
```

An assumption is recorded as formal admission provenance. A proven obligation
must carry a proof checked by the closed natural-deduction kernel against the
exact parent theory. `checked_proof` accepts only explicit references to
admitted axioms, theorems, or admission assumptions. `declare_theorem` admits
a closed statement only with such an artifact. `declare_theorem_schema` checks
an explicit rigid-parameter schema; `instantiate_schema` specializes and
rechecks its certificate. `explain(theory, declaration)` reports transitive
statement, proof, and admission provenance under the supplied exact snapshot.
The kernel can check session-local formal terms, but Phase D checked proof
artifacts require every certificate payload to be portable and every formal
symbol to match the exact checking theory. Proven obligations permit only the
candidate declaration named by their generated target; pass that candidate as
`candidate=candidate` to `checked_proof`. Schema proofs permit only their
explicit schema parameters and rule-local eigenparameters.

`TheoryBundle`, `encode_bundle`, and `replay_bundle` provide a versioned,
non-executable binary artifact. Replay parses with finite resource limits,
rebuilds every admission, reruns the kernel, checks every claimed digest, and
rejects noncanonical bytes. A fresh Julia process can replay the bundle without
an in-memory registry. The declaration digest is a domain-separated derivative
of its intrinsic semantic ID; the admission and snapshot digests separately
bind evidence and exact history. `consistency_status` reports only
`NoKnownContradiction` or `KnownInconsistent`.

Raw portable formal syntax remains distinct from admission. Runtime
`Judgment`, membership, subset, relation, and map providers do not become
formal proof evidence. The package does not claim to be a complete ZFC proof
assistant. Runtime evidence promotion and later set-calculus and tactic phases
remain deferred.

## Phase E runtime ↔ formal bridge

Runtime realization requires the full formal signature admitted in the exact
theory snapshot. A valid semantic ID with altered kind or map/relation
endpoints is rejected before runtime provider use. Bindings, observations,
interpreted support, and comparisons are created through their validated
bridge APIs; their raw field constructors are unavailable. `RuntimeHandle`
remains directly constructible. Runtime observations are diagnostic evidence,
never formal proofs.

Phase E connects the two worlds explicitly without collapsing them. A
`RuntimeInterpretation` is an immutable, session-local assignment of runtime
Julia objects to admitted formal denotations within one exact
`TheorySnapshot`. Every binding is an explicit interpretation assumption —
it is not an axiom, and structural endpoint checks never prove that a runtime
object mathematically realizes a formal symbol. Runtime observations evaluate
formal propositions through the existing runtime providers and stay evidence:
`Unknown` stays `Unknown`, missing bindings are configuration errors, and no
observation can become a premise, theorem, or obligation proof. In the other
direction, `formal_judgment` reflects checked proposition status into a
provenance-aware `Judgment`, and `interpret_theorem` reads a theorem as a
claim about the bound runtime objects while recording the binding assumptions.
Before runtime realization or observation, Phase E validates the entire formal
tree against the exact interpretation theory, including contexts and unused
branches. Well-formed syntax alone does not imply admission in that theory.
Valid formulas without a runtime evaluation rule still produce `Unknown`.

```julia
interp = RuntimeInterpretation(theory)
interp, _ = assume_set_binding(interp, X_declaration, X_runtime)
interp, _ = assume_object_binding(interp, a_declaration, a_runtime)

obs = observe(interp, membership_formula(
    formal_symbol(a_declaration), formal_symbol(X_declaration)))
formal = formal_judgment(theory, theorem_declaration)
support = interpret_theorem(interp, theorem_declaration)
comparison = compare(support, obs)
```

`compare` reports `Agreement`, `Conflict`, `Undetermined`, or `NotComparable`
for the same canonical proposition under the same interpretation. Agreement is
diagnostic only and does not strengthen a theorem; conflict means an
interpretation assumption or provider is incompatible with the formal claim,
not that the theory is inconsistent. Two interpretations of one theory may
disagree while the theory digest is unchanged. All bridge artifacts are
`SessionLocal`: they never enter `TheoryBundle`, semantic digests, or portable
proof identity, and formal replay in a fresh process is unaffected.

## Phase H certified finite reasoning

Phase H keeps mathematical finiteness separate from Julia collections. A
`Vector`, `Tuple`, `Set`, or iterator is only operational data; it does not
prove that a formal set has exactly those elements. A
`CertifiedFinitePresentation` refers to an existing set and a direct Phase F
finite enumerator, together with checked evidence for both listed-member
soundness and coverage. Duplicate representatives are allowed. Their stored
order controls deterministic search only.

Finite predicate cases are obligations, not evidence. A witness proof or a
universal counterexample needs checked membership and checked case evidence.
Exhaustive universal proofs and existential refutations additionally need the
complete presentation and an explicit predicate-respectfulness proof. Coverage
uses contextual equality; it does not grant unrestricted substitution for an
arbitrary predicate.

```julia
presentation = certify_finite_presentation(
    theory, X, enumerator, presentation_proof;
    qualification_evidence=(a_membership_proof, b_membership_proof),
)
schema = finite_predicate_schema((x, ctx) -> predicate_formula(x), X)
env = FiniteDecisionEnvironment(theory;
    presentations=(presentation,),
    atomic_evidence=(FiniteAtomicEvidence(case_a_proof),
        FiniteAtomicEvidence(case_b_proof)),
    respectfulness_evidence=(respectfulness_proof,),
)
result = finite_decide_forall(presentation, schema, env)
result.proof       # checked positive artifact, or nothing
result.refutation  # checked proof of the negation, or nothing
finite_counterexample(result)
```

The constructive decision layer supports positive and negative evidence at
once, so inconsistent theories can produce a `:both` state. Unknown atoms stay
unknown even on a completely enumerated set. Budget exhaustion and completed
search are reported separately from proof status. In particular, “search
completed without finding a counterexample” is not a proof of the theorem.
Only the checked `proof` and `refutation` artifacts carry mathematical
authority; traces and search metadata do not. These artifacts can be admitted
as ordinary theorems with `finite_declare_theorem` and use the existing
portable proof format.

Phase H property wrappers consume the exact Phase G map and relation formulas.
They do not infer a formal function table or relation truth table from Julia
values. Every used atomic fact still needs exact checked formal evidence.
Finite coverage also does not make an arbitrary predicate decidable.

## Phase I structured proof UX

Phase I adds a named, goal-oriented front end over the existing natural-
deduction proof kernel. The session is local editing state; only its ordinary
`CheckedProofArtifact` returned after finalization carries checked proof
authority.

```julia
target = implies_formula(P, P)
proof = begin_structured_proof(theory, target)
intro!(proof, :h)
exact!(proof, :h)
result = finish_structured_proof(proof)
result.artifact # rechecked by the existing kernel
```

Sessions also support bounded universal introduction, conjunction and
disjunction rules, implication application, bounded specialization,
existential introduction and elimination, Bottom elimination, named local
`have!` proofs, deterministic subgoal navigation, and structured diagnostics.
Names and goal IDs are display/navigation metadata. Exact formula matching,
theory binding, formation checks, respectfulness, and eigenvariable freshness
remain in force.

Bounded specialization and witness introduction prevalidate formation against
the existing kernel rules. Root membership premises, local kernel hypotheses,
and structurally qualified map results are recognized; derived proof facts do
not become formation facts. Local fact names and displayed summaries belong to
one session and cannot transfer evidence to another.

The end-to-end examples are in
[Phase I Research Corpus](docs/PhaseI_Research_Corpus.md), with the runnable
corpus source at [phase_i_research_corpus.jl](examples/phase_i_research_corpus.jl).
It covers logic, a Phase F intersection-inclusion law, maps, a relation
double-converse law, a descent criterion assembled from checked components,
and Phase H proof and refutation artifacts. Admission and axiom assumptions
stay explicit in provenance. General rewriting, `simp`, classical automation, fuzzy theorem
search, proof holes, formation transport, and generalized partial-map
composition remain deferred.
