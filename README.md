# SetSemantics.jl

[![Julia](https://img.shields.io/badge/Julia-1.13%2B-9558B2?logo=julia&logoColor=white)](https://julialang.org/)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Dependencies](https://img.shields.io/badge/Dependencies-stdlib%20only%20(SHA)-brightgreen)](#requirements--installation)

**SetSemantics.jl** is a zero-dependency, intuitionistic, setoid-aware formal set semantics library and closed proof kernel written in Julia. It serves as the foundational layer of the **MathConstructs** mathematical software ecosystem.

Rather than equating mathematical sets with Julia collections or collapsing mathematical truth into `Bool`, `SetSemantics.jl` enforces strict epistemic boundaries between **runtime evidence**, **theory admission**, and **kernel-checked formal proofs**, with deterministic content-addressed theory snapshots and defensive fresh-process binary replay.

---

## Core Design Principles

1. **Mathematical sets are not Julia collections.** `PredicateSet`, `ImageSet`, `PreimageSet`, `IndexedFamily`, `QuotientSet`, and formal `PowerSetTerm` expressions represent mathematical semantics without forcing enumeration or finite storage.
2. **Evidence is not boolean truth, and evidence is not proof.**
   - Runtime `Judgment` separates outcome (`Affirmed`, `Denied`, `Unknown`, `NotApplicable`) from basis (`Established`, `AssumptionDependent`) and never silently converts to `Bool`.
   - `Established` runtime evidence and `AdmissionChecked` declarations remain strictly distinct from `KernelChecked` theorems verified by the closed proof kernel.
3. **Closed intuitionistic natural-deduction kernel (`ADR-0009`).** No silent Law of Excluded Middle (LEM), Double Negation Elimination, or Axiom of Choice. Every axiom, admission obligation, and assumption is tracked transitively via `explain`.
4. **Content-addressed, replayable theories (`ADR-0010`, `ADR-0015`).** `TheorySnapshot` values are immutable and identified by deterministic SHA-256 digests. `TheoryBundle` serializes theories into a non-executable binary format verified from scratch during fresh-process replay under finite `ReplayLimits`.
5. **Zero non-stdlib runtime dependencies.** Depends exclusively on Julia's `SHA` standard library.

---

## Architecture Overview

```text
┌──────────────────────────────────────────────────────────────────────┐
│  Upper-Layer Ecosystem (e.g. Algebra.jl on backup/algebra-phase5a)   │
├──────────────────────────────────────────────────────────────────────┤
│  Structured Proof UX (Phase I)  │  Certified Finite Reasoning (Ph.H) │
├─────────────────────────────────┴────────────────────────────────────┤
│  Runtime ↔ Formal Bridge (Phase E: RuntimeInterpretation, observe)   │
├──────────────────────────────────────────────────────────────────────┤
│  Theory Admission, Provenance & Portable Replay (Phase D, Tags 1–9)  │
│  Closed Intuitionistic Proof Kernel (Phase C, ADR-0009)              │
├──────────────────────────────────────────────────────────────────────┤
│  Formal IR, Scoped Binders & Set/Map/Relation Calculi (Phases A,B,F,G)│
├──────────────────────────────────────────────────────────────────────┤
│  Runtime Semantic Protocols (v0.1: Judgment, Sets, Maps, Quotients)  │
├──────────────────────────────────────────────────────────────────────┤
│  Constructive Foundation Research Candidates (v0.3 RC + ST0–ST3)     │
└──────────────────────────────────────────────────────────────────────┘
```

| Layer | Scope | Key Public APIs |
|---|---|---|
| **Runtime Protocols** (v0.1) | Provider-based sets, relations, total/partial maps, lazy images/preimages, indexed families, quotients & proposition-scoped evidence | `Judgment`, `PredicateSet`, `membership`, `same_context`, `subseteq`, `SubsetInclusion`, `SetSemantics.Relation`, `SetSemantics.Map`, `SetSemantics.PartialMap`, `restrict`, `compose`, `ImageSet`, `PreimageSet`, `IndexedFamily`, `EquivalenceRelation`, `QuotientSet`, `EquivalenceClass` |
| **Formal IR & Calculi** (Phases A, B, F, G) | Typed portable terms/formulas, capture-avoiding scoped binders, ambient-scoped formal sets, maps & relations | `ObjectKind`, `SetKind`, `MapKind`, `RelationKind`, `FormulaKind`, `FormationContext`, `forall_in`, `exists_in`, `comprehension_set`, `power_set`, `set_family`, `indexed_union`, `indexed_intersection`, `compose_maps`, `map_preimage_set`, `map_image_set`, `quotient_descent_requirements_formula` |
| **Closed Proof Kernel & Proof UX** (Phases C, I) | Sound intuitionistic natural deduction kernel and untrusted tactic-style session compiling to kernel certificates | `ProofContext`, `ProofCertificate`, `check_certificate`, `checked_proof`, `CheckedProofArtifact`, `KernelChecked`, `StructuredProofSession`, `begin_structured_proof`, `intro!`, `fix!`, `apply!`, `specialize!`, `exact!`, `have!`, `finish_structured_proof`, `declare_structured_theorem` |
| **Theory Admission, Provenance & Replay** (Phase D) | Immutable theory snapshots, explicit obligation admission, transitive dependency accounting, defensive binary replay | `TheorySnapshot`, `SemanticSetCore`, `SetDeclaration`, `MapDeclaration`, `RelationDeclaration`, `set_candidate`, `map_candidate`, `relation_candidate`, `required_obligations`, `assume_obligation`, `prove_obligation`, `admit_mathematical`, `Theorem`, `TheoremSchema`, `explain`, `TheoryBundle`, `encode_bundle`, `replay_bundle` |
| **Runtime ↔ Formal Bridge & Finite Reasoning** (Phases E, H) | Session-local runtime realization, diagnostic comparison, and certified finite presentations/deciders | `RuntimeInterpretation`, `assume_set_binding`, `observe`, `formal_judgment`, `interpret_theorem`, `compare`, `CertifiedFinitePresentation`, `certify_finite_presentation`, `finite_decide_forall`, `finite_decide_exists` |
| **v0.3 RC & ST0–ST3** *(v0.3 RC on `main`; ST0–ST3 on research branches)* | Real-paper validation corpus (`PC-001`–`PC-006`), public carrier/map interfaces, CZF Δ₀ bounded separation, Cartesian products, functional-relation map formation, quotient carriers, Tag 10/11 replay candidates | `AbstractCarrierDeclaration`, `is_carrier_declaration`, `verify_carrier_in_theory`, `is_map_declaration`, `verify_map_in_theory` *(constructive admission providers remain unexported research candidates)* |

---

## Repository Branches & Releases

This repository preserves clean versioned release baselines alongside active v0.3 research and ecosystem backups:

| Branch / Tag | Contents | Status |
|---|---|---|
| `main` | v0.3 RC qualification baseline (Phases A–I, real-paper validation corpus `PC-001`–`PC-006`, stable Tier A interface contract) + Apache-2.0 `LICENSE` & `NOTICE` | Default branch (v0.3 RC baseline) |
| `v0.2.0`, `v0.2.1`, `v0.2.2` | Sealed v0.2 releases (Phases A–I, scoped binder & context-cycle repairs) | Tagged releases |
| `codex/v0.3-campaign5-release-qualification` | v0.3 RC qualification, real-paper validation corpus (`PC-001`–`PC-006`), stable Tier A interface contract | v0.3 RC source branch (merged into `main`) |
| `backup/v0.3-st3` | Latest `SetSemantics.jl` (v0.3 RC + ST0–ST3 constructive carriers/maps + GEN3A binder optimization + ST0 `ImpliesFormula` fix) + Apache-2.0 `LICENSE` & `NOTICE` | Latest full `SetSemantics.jl` snapshot |
| `codex/st0-bounded-separation-implication-fix` | Exact `SetSemantics.jl` commit (`539c142`) locked by `Algebra.jl` Phase 5A regression | Research tip (no extra commits) |
| `backup/algebra-phase5a` | Complete independent commit history of **`Algebra.jl`** (Phase 1 → Phase 5A: Groups, Rings, Fields, Localization, Polynomials/PID/UFD, Field Extensions, Modules, Vector Spaces, Smith/Rational Canonical Forms, Duality/Forms/Adjoints, Tensor Products & Universal Multilinear Maps; 2,212/2,212 tests passing) + Apache-2.0 `LICENSE` & `NOTICE` | Independent ecosystem backup branch |

---

## Requirements & Installation

- **Julia**: `1.13` or newer (tested on Julia `1.13.1`).
- **Runtime Dependencies**: `SHA` (Julia standard library only).

Install a specific release or branch using Julia's package manager:

```julia
using Pkg

# Install the latest full v0.3 + ST0–ST3 snapshot
Pkg.add(url="https://github.com/MingqiZhang0/SetSemantics.jl", rev="backup/v0.3-st3")

# Or install a sealed v0.2.2 release tag
Pkg.add(url="https://github.com/MingqiZhang0/SetSemantics.jl", rev="v0.2.2")
```

### Running the Test Suite

```bash
# Run full package tests
julia --project=. --startup-file=no -e "using Pkg; Pkg.test()"

# Run a single hardening phase (A through I) on v0.2+ / v0.3 branches
SETSEMANTICS_FOCUSED_PHASE=F julia --project=. --startup-file=no -e "using Pkg; Pkg.test()"
```

On the `backup/v0.3-st3` branch, standalone ST0–ST3 constructive foundation suites can also be run directly:

```bash
julia --project=. --startup-file=no test/test_st0_bounded_separation.jl
julia --project=. --startup-file=no test/test_st1_cartesian_product.jl
julia --project=. --startup-file=no test/test_st2_functional_relation_map.jl
julia --project=. --startup-file=no test/test_st3_quotient_carrier.jl
```

---

## Quick Start

### 1. Runtime Semantic Protocols & Evidence

```julia
using SetSemantics

# Define a predicate-defined mathematical set (not a Julia collection)
Evens = PredicateSet(:even_integers, x -> x isa Int && iseven(x))
membership(4, Evens)        # Judgment(Affirmed; basis=Established, ...)
membership(3, Evens)        # Judgment(Denied;   basis=Established, ...)

# Total maps require qualified constructor `SetSemantics.Map` to avoid name collisions
double_map = SetSemantics.Map(Evens, Evens, x -> 2 * x)
apply(double_map, 4)        # 8

# Equivalence relations and quotient classes preserve representative separation
mod4 = SetSemantics.Relation(Evens, Evens, (x, y) -> mod(x - y, 4) == 0)
eq   = EquivalenceRelation(mod4;
           reflexive  = assume(Affirmed; provenance="reflexivity assumed"),
           symmetric  = assume(Affirmed; provenance="symmetry assumed"),
           transitive = assume(Affirmed; provenance="transitivity assumed"))
Q    = QuotientSet(eq)
same_class(EquivalenceClass(Q, 2), EquivalenceClass(Q, 6))
# Judgment(Affirmed; basis=AssumptionDependent, ...)
```

### 2. Formal Theory Admission, Structured Proofs & Portable Replay *(v0.2+ / v0.3)*

```julia
using SetSemantics

# 1. Admit a set declaration with explicit obligation evidence
root = TheorySnapshot()
cand = set_candidate(root, "demo.X", "X", ObjectKind)
evidence = Tuple(
    assume_obligation(root, cand, label)
    for (label, _) in required_obligations(cand)
)
theory, X_decl = admit_mathematical(root, cand, evidence)
X = formal_symbol(X_decl)

# 2. Prove a closed bounded theorem via a structured proof session, verified by the kernel
goal = forall_in(X) do x
    membership_formula(x, X)
end

session = begin_structured_proof(theory, goal)
fix!(session, :x)
exact!(session, :x)

theory, thm, _ = declare_structured_theorem(session, "demo.bounded_mem", "Bounded membership")
verification_class(thm)    # KernelChecked
explain(theory, thm)       # Complete transitive dependency & assumption report

# 3. Serialize and defensively replay in a fresh process
bytes = encode_bundle(TheoryBundle(theory))
replayed = replay_bundle(bytes)
theory_digest(replayed.theory) == theory_digest(theory) # true
```

---

## Interface Stability & Explicit Non-Goals

Detailed public contracts are specified in [docs/V0.3_Stable_Interface_Contract.md](docs/V0.3_Stable_Interface_Contract.md):

- **Tier A — Stable Public Core**: All exported symbols covering theory snapshots, mathematical declarations, formal IR/binders, the closed natural-deduction kernel, structured proof sessions, provenance accounting, and `TheoryBundle` Tags 1–9 replay.
- **Tier B — Internal Research Prototypes**: Unexported `_`-prefixed internals (e.g., range-independent family specs, carrier-origin internals, ST0–ST3 provisional foundation providers) are experimental and subject to change prior to formal promotion.

**Explicit Non-Goals:**
- Not a full ZFC/ZF interactive proof assistant (e.g., Lean, Coq, Isabelle) or automated theorem prover.
- No silent promotion of runtime `Judgment`s or `observe` results into formal proof premises.
- No hidden classical axioms (`LEM`, `DNE`, Axiom of Choice) inside the closed proof kernel.
- Upper-layer algebraic structures (Groups, Rings, Fields, Modules, Tensor Products) are deliberately kept out of `SetSemantics.jl` and live in **`Algebra.jl`**.

---

## Documentation & Architecture Decision Records

Design rationales and qualification reports are maintained in-tree:

- `adr/ADR-0001` – `adr/ADR-0026`: Architecture Decision Records covering the formal IR, scoped setoid formation, closed proof kernel (`ADR-0009`), theory snapshots (`ADR-0010`), checked proofs & provenance (`ADR-0014`), portable replay (`ADR-0015`), runtime–formal bridge (`ADR-0016`), formal calculi (`ADR-0017`–`0018`), finite reasoning (`ADR-0019`), structured proof UX (`ADR-0020`), and v0.3 carrier/family proposals (`ADR-0021`–`0026`).
- `docs/V0.3_Stable_Interface_Contract.md`: Tier A / Tier B / Tier C interface boundary specification.
- `docs/V0.3_Campaign5_Architecture_and_ADR_Review.md`: v0.3 RC capabilities, paper corpus results, and governance review.
- `docs/PhaseI_Research_Corpus.md` & `examples/phase_i_research_corpus.jl`: End-to-end formal proof examples.

---

## License & Attribution

Copyright © 2026 **MingqiZhang0**.

This project is licensed under the **Apache License, Version 2.0** — see the [LICENSE](LICENSE) and [NOTICE](NOTICE) files for full details.

You are free to use, modify, and distribute this software (including for commercial purposes), **provided that you retain the copyright notice, include a copy of the License, clearly state any modifications, and preserve the attribution notice in [NOTICE](NOTICE)** in accordance with Section 4 of the Apache License, Version 2.0.

### Attribution Example

If you use or build upon `SetSemantics.jl` (or `Algebra.jl` from the MathConstructs ecosystem) in software, research, or documentation, please include attribution such as:

```text
Based on SetSemantics.jl by MingqiZhang0 (https://github.com/MingqiZhang0/SetSemantics.jl),
licensed under the Apache License, Version 2.0.
```
