# Algebra.jl

[![Julia](https://img.shields.io/badge/Julia-1.13%2B-9558B2?logo=julia&logoColor=white)](https://julialang.org/)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Foundation](https://img.shields.io/badge/Foundation-SetSemantics.jl%20(v0.3%20%2B%20ST0--ST3)-blueviolet)](https://github.com/MingqiZhang0/SetSemantics.jl)
[![Tests](https://img.shields.io/badge/Pkg.test()-2212%2F2212%20PASS-brightgreen)](#verification--testing)

**Algebra.jl** is the first upper-layer mathematical library in the **MathConstructs** ecosystem. Built directly on top of [`SetSemantics.jl`](https://github.com/MingqiZhang0/SetSemantics.jl), it unifies **formal abstract algebra** (evidence-validated structures, definition-driven equational reasoning, and `KernelChecked` theorems) with **exact, verifiable algebraic computation** (noncommutative symbolic rewriting, exact linear algebra, polynomials & factorization, algebraic field extensions, modules over PIDs, duality & forms, and tensor products).

> **Repository Note:** This branch (`backup/algebra-phase5a`) preserves the complete independent commit history of `Algebra.jl` (Phase 1 → Phase 5A) inside `MingqiZhang0/SetSemantics.jl` prior to splitting out a dedicated repository.

---

## Core Design Philosophy

1. **Definition-driven & evidence-validated structures.** Structures (`Magma`, `Group`, `Ring`, `Field`, `LeftModule`, `EffectiveVectorSpace`, `FinitelyPresentedModule`, `EffectiveTensorProduct`, etc.) carry explicit mathematical axioms, contracts, and verification evidence—never unverified boolean flags (`is_group = true`).
2. **Strict epistemic separation.** `KernelChecked` formal proofs verified by `SetSemantics.jl` remain strictly distinct from exact certified computations, conditional results, and numerical diagnostics.
3. **Constructive logic awareness.** Formal theorems operate in intuitionistic bounded-quantifier logic without silent Law of Excluded Middle or Axiom of Choice, explicitly distinguishing constructive vs. classical boundaries (e.g., disjunctive vs. negated zero-divisor laws, characteristic-2 quadratic form guards, non-flatness of tensor functors).
4. **Post-freeze generativity discipline.** Major phases (Phase 3C through Phase 5A) are validated against unseen user-defined mathematical objects (e.g., `𝔽₂₅[t]` modules, `ℤ[i]`, Frobenius-involuted `𝔽₂₅` Hermitian spaces, custom dual-number modules) with **zero edits to `src/`**.

---

## Implemented Mathematical Scope (Phase 1 → Phase 5A)

| Milestone | Key Capabilities | Source Modules |
|---|---|---|
| **Phases 1–2A** — Foundations & Core Hierarchy | Multi-sorted operations (`Nullary`, `Unary`, `Binary`, `HeterogeneousBinary`, `Ternary`), `AlgTerm` elaboration, `Magma` → `Semigroup` → `Monoid` → `Group` → `AbelianGroup`, `Semiring` → `Ring` → `UnitalRing` → `CommutativeRing` → `IntegralDomain` → `DivisionRing` → `Field`, `LeftModule`/`RightModule`/`Bimodule`/`VectorSpace`, homomorphisms & `KernelChecked` theorems | `src/*.jl`, `src/theorems/` |
| **GEN0–GEN3A & ST0–ST3** — Generativity & Constructive Integration | Equational proof search & compiler (`KernelChecked`), compositional proof lifting, `RelationalOperation`, substructures, fixed points, equalizers, bounded separation (`ST0`), Cartesian products (`ST1`), functional-relation maps (`ST2`), universal quotient carriers & descent (`ST3`), definitional relation abbreviations & equational reflection | `src/generative/` |
| **GEN4A–GEN4D** — Exact Symbolic & Spectral Engine | Effective finite/general representations, property-guided strategy dispatch, noncommutative polynomial algebra & certified rewriting/Knuth–Bendix completion (`DegLexOrder`, confluence certificates), exact linear equation solving with replayable row-operation traces, `EffectiveLinearSpace`, `MatrixRealization`, exact characteristic/minimal polynomials, invariant subspaces & spectral verification | `src/computation/` |
| **Phases 2B–2C** — Quotients, Free & Presented Structures | Ideals, normal subgroups, submodules, quotient rings/groups/modules, First Isomorphism Theorem, generated subalgebras & congruences, free monoids/term algebras/associative algebras & presentation homomorphisms | `src/phase2b/`, `src/phase2c/` |
| **Phases 3A–3D** — Rings, Localization, Polynomials & Field Extensions | Units & unit groups, directional zero divisors, nilpotents, idempotents, ring centers; multiplicative sets, general localization, fraction fields (`Frac(ℤ)`, `ℤ[1/2]`, `ℤ_(5)`), prime/maximal ideals & residue fields; univariate/multivariate polynomials, Euclidean domains, extended GCD/Bézout, PID/UFD, content/Gauss's Lemma, finite-field Rabin irreducibility & DDF/EDF factorization, rational function fields `K(x)` & symbolic resolvents `G(z) = (zI - H)⁻¹`; finite simple algebraic extensions `K[x]/(f)`, extension towers, Frobenius, trace/norm & exact algebraic diagonalization | `src/phase3a/` – `src/phase3d/` |
| **Phases 4A–4D** — Modules, Vector Spaces, PIDs & Duality | Effective left/right/bimodules, free modules, submodules, quotients, direct sums, short exact sequences; `EffectiveVectorSpace`, bases, Steinitz exchange, Grassmann formula, rank-nullity & linear maps; `EffectiveEuclideanDomain`, unimodular operations with replay, **Smith Normal Form**, finitely presented PID module structure decomposition, **Rational Canonical Form** & similarity; dual spaces, annihilators, PID module duality, bilinear/sesquilinear/quadratic forms, inner products, Gram–Schmidt & adjoints | `src/phase4a/` – `src/phase4d/` |
| **Phase 5A** — Tensor Products & Universal Multilinear Maps | Overflow-guarded `TensorComputationBudget`, bilinear module maps, `EffectiveTensorProduct` over vector spaces & finitely presented PID modules (`D = [A ⊗ Iₙ  Iₘ ⊗ B]` via SNF), universal factorization & uniqueness, tensor functoriality (with non-flatness), canonical isomorphisms & Pentagon/Triangle/Hexagon coherence, fixed-arity `IteratedTensorProduct` & `MultilinearMap`, tensor forms & composite quantum operator bridge `H = H₁ ⊗ I + I ⊗ H₂`, plus `KernelChecked` balance & swap-involution theorems | `src/phase5a/` |

---

## Requirements & Setup

- **Julia**: `1.13` or newer (verified on Julia `1.13.1`).
- **Dependencies**:
  - `LinearAlgebra` (Julia stdlib)
  - [`SetSemantics.jl`](https://github.com/MingqiZhang0/SetSemantics.jl) (`backup/v0.3-st3` or commit `539c14286f4a0842d6399911b91d1147a3d43ff2`)
  - *Note*: `Algebra.jl` relies on `SetSemantics.jl` Tier A public APIs plus ST0–ST3 constructive foundation candidates (`_st0`–`_st3` providers).

### Local Development Bootstrap

```julia
using Pkg

# Point Algebra.jl to your local SetSemantics.jl checkout (branch backup/v0.3-st3 or 539c142)
Pkg.activate(".")
Pkg.develop(path="/path/to/SetSemantics.jl")
Pkg.instantiate()
```

---

## Quick Start

### 1. Vector Space Tensor Products & Non-Pure Tensor Rank

```julia
using Algebra

Q = RationalDomain()
V = coordinate_vector_space(Q, 2; name="Q^2")
W = coordinate_vector_space(Q, 3; name="Q^3")
T = vector_space_tensor_product(V, W)  # dim(V ⊗ W) == 6

BV, BW = canonical_basis(V), canonical_basis(W)
e1, e2 = BV.vectors[1], BV.vectors[2]
f1, f2 = BW.vectors[1], BW.vectors[2]

# Non-pure (entangled) tensor e1⊗f1 + e2⊗f2 has exact rank 2
t = tensor_add(pure_tensor(T, e1, f1), pure_tensor(T, e2, f2))
dec = check_pure_tensor_decomposable(t)
dec.is_pure  # false
dec.rank     # 2
```

### 2. Finitely Presented PID Module Tensor Products & Non-Flatness

```julia
using Algebra

Z = integer_effective_pid()
zmod(n)  = finitely_presented_module(ring_matrix(Z, BigInt[n;;]); name="Z/$(n)Z")
zfree(r) = finitely_presented_module(ring_matrix(Z, Matrix{BigInt}(undef, r, 0)); name="Z^$(r)")

# Z/6Z ⊗ Z/4Z ≅ Z/2Z (independently verified via Smith Normal Form)
T64 = presented_module_tensor_product(zmod(6), zmod(4))
verify_presented_tensor_product(T64).verified  # true
T64.decomposition.torsion_factors              # BigInt[2]

# Non-flatness counterexample: (2·id_Z) is injective, but (2·id_Z) ⊗ id_{Z/2Z} == 0
Z1, Z2 = zfree(1), zmod(2)
f_mul2 = presented_module_hom(Z1, Z1, ring_matrix(Z, BigInt[2;;]); name="mul2")
is_zero_tensor_linear_map(tensor_linear_map(f_mul2, identity_presented_hom(Z2)))  # true
```

---

## Verification & Testing

- **Full regression (`Pkg.test()`)**: **2,212 / 2,212 PASS** across 30 test suites (recorded on Julia `1.13.1`, SetSemantics `539c142`).
- **Focused suite execution**:

```bash
# Run a single phase suite (e.g., Phase 5A: 94/94 tests)
julia --project=. --startup-file=no test/test_phase5a.jl

# Run standalone examples
julia --project=. --startup-file=no examples/phase5a/vector_space_tensor_products.jl
julia --project=. --startup-file=no examples/phase5a/pid_module_tensor_products.jl
```

---

## Documentation & Reports

- `docs/Roadmap.md`: Long-term mathematical roadmap across Tracks A–H and phase completion status.
- `docs/Phase1_Report.md` – `docs/Phase5A_Report.md`, `docs/GEN1_Report.md` – `docs/GEN4D_Report.md`, `docs/ST0_Report.md` – `docs/ST3_Report.md`: Phase-by-phase engineering & verification reports.
- `docs/adr/`: Foundation boundary ADRs (infinite free objects, duality/forms, tensor universal property).
- `examples/`: Runnable domain demos and post-freeze generativity experiments across Phases 2B–5A and GEN3A–4D.

---

## License & Attribution

Copyright © 2026 **MingqiZhang0**.

This project is licensed under the **Apache License, Version 2.0** — see the [LICENSE](LICENSE) and [NOTICE](NOTICE) files for full details.

You are free to use, modify, and distribute this software (including for commercial purposes), **provided that you retain the copyright notice, include a copy of the License, clearly state any modifications, and preserve the attribution notice in [NOTICE](NOTICE)** in accordance with Section 4 of the Apache License, Version 2.0.
