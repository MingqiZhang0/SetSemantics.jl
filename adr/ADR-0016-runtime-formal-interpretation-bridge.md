# ADR-0016 — Session-local runtime interpretation bridge

## Context

SetSemantics maintains two deliberately separated worlds. The runtime
semantic world (`PredicateSet`, `Map`, `Relation`, `membership`, `subseteq`,
`relates`, `equal_in`, `Judgment`) computes with Julia providers and may
return `Unknown`, but is not formal proof. The formal world (`FormalTerm`,
`FormalFormula`, declarations, `CheckedProofArtifact`, `TheorySnapshot`,
portable replay) provides semantic identity, explicit assumptions, and
closed-kernel proof, and was sealed in Phase D. Phase E needed a bridge that
lets the two worlds refer to one another, observe one another, and compare
results without silently elevating one trust class into the other.

## Decision

The bridge is built from explicit, immutable, session-local artifacts.

- `RuntimeInterpretation` binds one exact `TheorySnapshot` to a persistent
  tuple of explicit bindings. There is no package-global or task-local
  current interpretation; extending an interpretation returns a new one.
- `RuntimeHandle` wraps a Julia runtime object behind a package-owned nominal
  token. Its identity is local software identity only. It is never derived
  from `objectid`, `repr`, `hash`, or Julia `==` of the wrapped value, and the
  same raw object may be wrapped by separate handles or bound in separate
  interpretations without any mathematical identification.
- `RuntimeBinding` records one `DeclarationRef`, one `RuntimeHandle`, and a
  `RuntimeBindingCategory` (`ObjectBinding`, `SetBinding`, `MapBinding`,
  `RelationBinding`). Only denotational declarations bind: objects and
  ObjectKind definitions, sets, maps, and relations. Axioms, theorems,
  conjectures, and schemas are rejected. Every user-created binding is an
  interpretation assumption, not a formal axiom, and never proof that the
  runtime object mathematically realizes the formal symbol. `check_binding`
  validates only local structural endpoint consistency for maps and relations
  through `same_context`; an affirmed check is still not semantic proof, an
  `Unknown` check is not treated as affirmed, and a `Denied` check makes
  `checked_map_binding`/`checked_relation_binding` reject.
- Binding requires exact ancestry resolution in the interpretation's
  `TheorySnapshot`; sibling-branch references are rejected
  (`RuntimeBindingTheoryError`), kind mismatches are rejected
  (`RuntimeBindingKindError`), duplicates are rejected
  (`RuntimeBindingConflictError`), and a missing binding is a configuration
  error (`MissingRuntimeBindingError`), never `Denied` or `NotApplicable`.
- `realize_term` realizes formal terms conservatively: runtime constants
  recover their own session-local value, declared constants and map/relation
  symbols resolve through explicit bindings, map applications invoke the
  existing `apply` protocol, pairs realize componentwise, and parameters and
  bound variables realize only from explicitly supplied environments.
- `observe` evaluates atomic membership, subset, relation, and
  contextual-equality formulas through the existing runtime protocols and
  returns a `RuntimeObservation`, preserving the provider's judgment
  faithfully. `Unknown` stays `Unknown`; a missing decision procedure never
  becomes `Denied`; provider exceptions propagate rather than being laundered
  into `Unknown`. Conjunction uses the package's existing
  requirement-conjunction model. Quantifiers, disjunction, implication, and
  bottom are not evaluated: there is no enumeration layer, so they report
  `Unknown`. Mathematical equality goes through `equal_in`, whose generic
  answer is `Unknown`; it never falls back to Julia `==`.
- `formal_judgment` is the only formal-to-runtime direction: an admitted
  axiom is `Affirmed`/`AssumptionDependent`; a kernel-checked theorem is
  `Affirmed`, with basis `Established` only when its transitive provenance
  contains no axiom and no admission assumption. Kernel checking means the
  proof checked, not that the theorem is assumption-free. Conjectures and
  non-proposition declarations are rejected.
- `interpret_theorem` reads a theorem as a claim about the bound runtime
  objects. Every denotational symbol in its statement must have a binding,
  and because bindings are interpretation assumptions, the interpreted
  judgment is `Affirmed`/`AssumptionDependent` even when the formal theorem
  is assumption-free.
- `compare` produces a `BridgeComparison` with status `Agreement`,
  `Conflict`, `Undetermined`, or `NotComparable` using canonical formal
  structure and exact interpretation identity, never display strings or
  runtime object identity. Agreement is diagnostic evidence and creates no
  stronger theorem. Conflict means at least one interpretation assumption or
  provider is incompatible with the formal claim; it does not make the formal
  theory inconsistent, generate `Bottom`, or refute the theorem.

All bridge artifacts are `SessionLocal` and carry no portable codec. Runtime
values never enter `semantic_id`, `DeclarationRef`, theory digests, theorem
identity, or portable proof identity. Two interpretations of one theory may
disagree while the theory digest is unchanged, and `encode_bundle` bytes are
unaffected by the existence of any interpretation.

Runtime realization checks each declared constant, map symbol, and relation
symbol against the complete canonical formal signature of its admitted
declaration in the interpretation's exact theory ancestry before consulting a
runtime binding. A matching semantic ID alone is insufficient. Unknown,
foreign-branch, and signature-spoofed symbols are rejected as configuration
errors. `RuntimeConstantTerm` remains session-local and needs no declaration.
Before `realize_term` or `observe` invokes any runtime provider, Phase E checks
the complete formal tree against that exact theory, including stored contexts,
qualifications, logical branches, and quantifier bodies. Well-formed formal
syntax need not be admitted in a particular interpretation. Signature checking
does not require runtime bindings: valid unsupported formulas still yield
`Unknown`, and observation provenance records only bindings actually used.

The trusted construction surface for semantic bridge artifacts is
`RuntimeInterpretation(theory)`, `assume_*_binding`, `observe`,
`interpret_theorem`, and `compare`. Their raw field constructors are sealed by
package-private capabilities. `RuntimeHandle(value)` remains an ordinary
session-local handle. Constructor sealing gives observations and comparisons
their diagnostic provenance; it never makes an observation formal proof.

## Consequences

Runtime evidence and formal proof can be observed, explained, and compared in
one session while remaining distinct trust classes. A conflict benchmark can
flag a bad runtime provider or binding assumption without touching the sealed
formal theory. Users who want a runtime observation to become formal knowledge
must perform an explicit Phase D admission action; the bridge offers no
promotion API, and adversarial tests prove `RuntimeObservation` and `Judgment`
cannot serve as premises, axioms, theorems, or obligation proofs.

## Rejected alternatives

A global or task-local current interpretation (ambient hidden state);
automatic promotion of affirmed runtime judgments to theorems or axioms;
treating Julia type membership or Julia `==` as mathematical membership or
equality; silent finite enumeration of bounded quantifiers; and declaring a
formal theory inconsistent when a runtime interpretation disagrees with it.
