# Algebra.jl — Formal Abstract Algebra on SetSemantics.jl

`Algebra.jl` is the first upper-layer mathematical library in the **MathConstructs** ecosystem. It expresses abstract algebraic structures (`Magma`, `Semigroup`, `Monoid`, `Group`, `GroupHomomorphism`), their mathematical axioms, and kernel-checked abstract theorems directly over `SetSemantics.jl` (Tier A public API only) — without finite enumeration, Cayley tables, or unverified Julia type tags.

## Development Bootstrap

`Algebra.jl` depends on `SetSemantics.jl` (v0.3 RC). Do not commit machine-local absolute paths in `Project.toml` or `Manifest.toml`. To bootstrap a local development environment:

```powershell
julia --project=. --startup-file=no scripts/bootstrap_dev.jl [path/to/SetSemantics]
julia --project=. --startup-file=no -e "using Pkg; Pkg.test()"
```

## Phase 1 Mathematical Highlights

- **Binary Operations (`ALG0`)**: Represented via an explicit **Abstract Setoid Product Presentation** `(P, p₁, p₂, μ_P, pair_exists, pair_unique)`, because `SetSemantics.map_candidate` v0.3 requires admitted `SetDeclaration` endpoints rather than `ProductSetTerm`.
- **Algebraic Structure Hierarchy (`ALG1`)**: Immutable, evidence-validated `Magma`, `Semigroup`, `Monoid`, `Group` with forgetful projections and zero `is_group = true` flags.
- **Kernel-Checked Abstract Theorems (`ALG2`–`ALG5`)**:
  - `prove_identity_uniqueness` (on `Magma`, zero associativity)
  - `prove_inverse_uniqueness` (on `Monoid`)
  - `prove_left_cancellation` (on `Group`)
  - `prove_homomorphism_preserves_identity` (on `GroupHomomorphism`, chained from `left_cancellation`)
- **Provenance & Fresh-Process Replay**: Full `SetSemantics.explain` dependency accounting and `TheoryBundle` Tags 1–9 fresh-process replay.
