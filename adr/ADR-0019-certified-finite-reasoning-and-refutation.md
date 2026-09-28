# ADR-0019: Certified finite reasoning and refutation

## Status

Proposed implementation for SetSemantics.jl v0.2 Phase H; pending external
Phase H audit.

## Context

Julia collections and iterators describe operational data. They do not prove
that a formal mathematical set is finite or that a chosen enumeration is
complete. Phase H therefore keeps search outside the trusted kernel and accepts
finite presentations only when ordinary checked evidence proves the exact
soundness-and-coverage proposition for an existing set.

Phase F finite set expressions (`EmptySetTerm`, `SingletonSetTerm`, and
`FiniteSetTerm`) are valid direct enumerators. Other set expressions are not
enumerated by calling Julia iteration. A presentation is evidence about an
existing core domain or supported Phase F semantic subset; it does not create
a new set identity. Empty presentations use the existing proposition
`Bottom → Bottom` for the empty listed-member conjunction and universal
coverage by `Bottom`. Duplicate representatives are permitted. Stored order
controls reproducible search and does not assert mathematical order or
distinctness.

## Decision

### Evidence-bearing presentations

`CertifiedFinitePresentation` stores the target set, its core formation
ambient and element kind, a direct finite enumerator, its ordered
representatives, exact checked presentation evidence, explicit qualification
evidence where required, and the exact `TheorySnapshot`. Its proposition is
an ordinary formula: every representative is in the target and every target
element is contextually equal to a listed representative. Construction checks
the exact target formula and theory. It rejects Boolean or runtime evidence,
cross-theory evidence, and evidence for another target. Structural empty-set
certification creates and checks an ordinary proof; nonempty structural sets
need explicit evidence because the kernel does not have a reflexivity shortcut
for contextual equality.

### Predicate obligations and equality

`FinitePredicateSchema` stores a canonical open body, formation ambient, and
element kind. A builder supplied to `finite_predicate_schema` runs once and
is not retained. Case obligations are made with the existing capture-avoiding
bound-variable substitution. No case obligation is itself proof evidence.

Exhaustive compilation requires explicit proof that the predicate respects
the presentation's contextual equality. Finite coverage alone does not allow
substitution into an arbitrary predicate. The respectfulness formula quantifies
over the target subset while keeping equality in its core formation ambient.
No respectfulness proof is generated from agreement among the listed cases.

### Proof compilation

Four operations compile ordinary checked proof certificates through existing
natural-deduction nodes:

- A checked member and positive case prove a bounded existential.
- A checked member and negative case prove the negation of a bounded
  universal; completeness is not needed for this direction.
- Complete coverage, all positive cases, and respectfulness prove a bounded
  universal.
- Complete coverage, all negative cases, and respectfulness prove the
  negation of a bounded existential.

The compilers add no kernel rule or certificate node. They do not promote
semantic-subset membership into formation membership. A finite set itself and
its core formation ambient remain separate notions.

### Constructive decision and search

`FiniteDecisionEnvironment` explicitly carries one exact theory, finite
presentations, exact atomic proof evidence, and respectfulness evidence. Its
atomic table accepts only exact formal atoms and their exact negations, backed
by `Axiom`, `Theorem`, or `CheckedProofArtifact`. Julia `Bool`, `Judgment`,
`RuntimeObservation`, `Conjecture`, and callbacks are not proof sources.
Lookup confirms formal structural equality; diagnostic rendering is not an
identity key.

The recursive engine constructs positive and negative evidence for `Bottom`,
`And`, `Or`, implication, and supported bounded quantifiers. It is constructive:
finite enumeration does not imply that each predicate case is decidable. The
result can contain a proof, a refutation, both, or neither. A refutation is an
ordinary checked proof of `P → Bottom`. Search completeness is independent
metadata: a completed search with unknown cases is not a proof or refutation.

The engine is synchronous, deterministic, and single-threaded. Explicit
budgets limit formula-node visits, recursion depth, quantifier expansions,
case count, proof size, and presentation size. Exhaustion marks search
incomplete but retains any proof already independently checked. Traces,
witness paths, and counterexample paths are diagnostic data and do not enter
the target formula, theorem identity, or portable proof identity.

### Phase G wrappers and theorem admission

Map and relation wrappers call the existing Phase G formula constructors.
They do not add map, relation, quotient, or truth-table semantics. Any map
application, equality, membership, or relation fact used by search must have
exact checked formal evidence. A Julia function table or relation matrix is
not evidence.

`finite_declare_theorem` stores either checked direction as an ordinary
Phase D `Theorem`. Assumptions remain explicit dependencies. The result,
presentation, environment, and trace are not serialized. Generated theorem
statements and proof artifacts use the existing portable bundle format and
must replay in a fresh process.

## Trust boundary

Phase H adds no `FormalTerm`, `FormalFormula`, `FormalKind`, inference rule,
certificate node, codec tag, global truth cache, or runtime-to-proof
promotion. Search may be incomplete or wrong; exact target checking and the
existing kernel remain the authority for every mathematical conclusion.

## Consequences

- Unknown predicates remain unknown on finite sets without sufficient atomic
  evidence.
- Universal refutations and existential witnesses can be found without
  exhaustive coverage when one checked case suffices.
- Exhaustive conclusions may be more demanding because they require explicit
  coverage and predicate respectfulness.
- Proof and refutation can coexist in an inconsistent theory.
- A complete finite search is not synonymous with a decided proposition.
- Solver integration, general formation transport, quotient construction,
  background search, and Phase I tactics remain deferred.

## Verification

The implementation is expected to pass a focused Phase H corpus, the full
direct test runner, Phase D–G regressions, ambiguity checks, package
instantiation/precompilation/tests, and fresh-process portable bundle replay.
Final reports must distinguish executed checks from unimplemented or deferred
cases. Phase H is not sealed by this ADR; external audit determines whether it
is ready to proceed.
