# Phase I structured proof UX and research corpus

Phase I adds a local, human-facing proof elaborator over the existing natural-
deduction certificate language. A `StructuredProofSession` holds one exact
`TheorySnapshot`, a target formula, ordered external evidence, named local
context, and an operational goal tree. It is mutable editor state, not a
formal declaration or portable artifact.

## Proof session

```julia
target = implies_formula(P, P)
proof = begin_structured_proof(theory, target)
intro!(proof, :h)
exact!(proof, :h)
result = finish_structured_proof(proof)

result.artifact # ordinary CheckedProofArtifact, rechecked by the kernel
```

`finish_structured_proof` rejects open goals, compiles the proof tree to the
existing `ProofCertificate` nodes, and calls `checked_proof`. The kernel is
still the authority. The front end adds no certificate node or inference rule.
`declare_structured_theorem` passes the resulting artifact to the existing
theorem declaration API and returns the extended theory, theorem, and result.

External evidence is listed explicitly and in a stable order:

```julia
proof = begin_structured_proof(theory, target;
    premises=(:symmetry => symmetry_theorem,
        :finite_case => checked_finite_artifact))
```

Accepted sources are `Axiom`, `Theorem`, exact-theory `CheckedProofArtifact`,
and existing exact `AbstractProofPremise` values such as
`AdmissionAssumptionPremise`. Checked artifacts are rechecked and inlined;
their declared root dependencies are retained in the ordinary artifact. A
`FiniteDecisionResult`, search trace, `Conjecture`, `Bool`, raw formula, or
runtime observation is not proof evidence. A formula supplied as evidence for
another goal fails exact structural formula matching.

## Available operations

| Operation | Structured behavior |
| --- | --- |
| `exact!`, `assumption!` | Close a goal with exact named evidence; assumption search checks visible locals, then external evidence in supplied order. |
| `intro!`, `fix!` | Introduce an implication hypothesis or a fresh bounded eigenvariable and its membership guard. |
| `and_intro!`, `and_left!`, `and_right!`, `and_elim!` | Construct conjunctions or project named conjunction evidence. |
| `or_left!`, `or_right!`, `cases!` | Introduce a disjunct or prove one target in both branches. |
| `apply!`, `specialize!` | Apply an exact implication or bounded universal evidence. The named-result overload records a local derived fact. |
| `exists_intro!`, `exists_cases!` | Supply a witness with visible membership evidence or eliminate an existential in its membership/body branch context. |
| `exfalso!`, `contradiction!` | Eliminate `Bottom` or derive `Bottom` from `P` and `P → Bottom`. |
| `have!` | Prove a local proposition, then make its checked derivation reusable in the continuation. Compilation inlines the proof; no Cut/Have kernel rule is added. |
| `open_goals`, `current_goal`, `focus_goal!`, `next_goal!` | Inspect and navigate the deterministic left-to-right, depth-first goal order. |
| `render_goal`, `render_context`, `render_proof_state`, `proof_summary` | Render UI state and the checked result; rendered strings do not participate in matching. |

Goal IDs are deterministic within a session. Names, goal IDs, focus, and render
text never enter the target formula or theorem identity. Duplicate names are
rejected across the whole session. Local assumptions are appended after the
root premise context, matching the sealed kernel's 1-based hypothesis order.
Disjunction branches append one assumption; existential elimination appends
membership and then the instantiated body. Finalization requires every branch
to close.

`specialize!` and `exists_intro!` prevalidate bounded-domain formation using
the kernel's existing term validator and formation predicates. Exact root
membership premises and actual local membership hypotheses count; a
`_StructuredDerivedFact` remains a proof expression and does not change the
kernel formation context. A well-formed `MapApplicationTerm` remains
structurally qualified in its declared target, as it is in the kernel. Failed
formation checks leave the focused goal and proof tree unchanged.

Fact names and displayed `(name, formula)` summaries are session-local. They
are not transferable fact handles: another session cannot use a copied name or
summary as evidence. `StructuredGoal` is the session-owned navigation handle;
`focus_goal!` rejects one from another session.

The UX does not provide general rewriting, equality substitution, `simp`,
classical tactics, fuzzy theorem search, proof holes, or formation transport.
Formation requirements remain kernel-checked side conditions.

## Corpus

`examples/phase_i_research_corpus.jl` builds the corpus with public
SetSemantics declaration, calculus, reasoning, and structured-proof APIs. It
contains:

- implication identity, theorem reuse, and an implication-application chain;
- bounded membership identity and the Phase F law that an intersection is
  contained in its left factor, proved through `set_inclusion_formula` and
  structured natural deduction;
- a partial-map right action identity. The corresponding full-map extensional
  formula is rejected because the partial composite has a different full
  source signature;
- a declared relation reflexivity theorem with its explicit axiom;
- a structured double-converse identity proved by relation extensionality;
- a map respectfulness theorem with the declaration's explicit admission
  assumption;
- identity-map respectfulness followed by a quotient-descent criterion
  assembled from that checked theorem and the setoid's explicit assumptions;
- a Phase H result with both a checked proof and checked refutation, reused as
  exact evidence by the structured layer.

The relation, map respectfulness, and descent examples deliberately retain
their stated assumptions. `KernelChecked` identifies how the proof artifact
was checked; it does not erase axiom or admission-assumption dependencies.
The descent theorem's proof reuses the checked identity-map respectfulness
theorem and carries the three setoid admission assumptions. Inspect
`explain(theory, theorem)` and the returned `provenance` entries before
interpreting any result. The corpus is an internal research-style benchmark;
it does not claim to reproduce an external paper.

The test suite checks a fresh Julia process can replay canonical bundles for
the corpus theory and both finite theorem branches, verifies the intersection
theorem in the replayed theory, and checks canonical bytes.

## Verification commands

```powershell
julia --project=. --startup-file=no test/phase_i_structured_proof_ux.jl
julia --project=. --startup-file=no test/phase_h_finite_reasoning.jl
julia --project=. --startup-file=no test/runtests.jl
```

Additional compatibility checks include the Phase G, F, E, and D suites,
`Pkg.test()`, dispatch ambiguity detection, inference checks, canonical bundle
replay, trust-boundary diffs, and `git diff --check`.
