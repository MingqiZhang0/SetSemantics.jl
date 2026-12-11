# ADR-001: SetSemantics Foundation Boundary for Infinite Free Objects

## Status
Accepted (Phase 2C Research Record — No SetSemantics Trusted Boundary Expanded)

## Context
Algebra Phase 2C studies free monoids `X*`, multi-sorted free term algebras `T_Σ(X)`, and free associative `K`-algebras `K⟨X⟩`.
Currently, `SetSemantics` (`2b937edc3feb7c83c0e4e1db8bacb1daf4cba946`) provides:
- ST0: Bounded separation `{x ∈ A : P(x)}`
- ST1: Binary Cartesian product `A × B`
- ST2: Functional-relation map formation
- ST3: Quotient carriers `A / E`

## Foundation Gap
For any non-empty generator set `X ≠ ∅`, `X*` (all finite sequences over `X`) and `T_Σ(X)` (all finite syntax trees over `Σ` and `X`) are **infinite inductive sets**:
1. ST0 bounded separation can only carve subsets out of an *already existing* ambient carrier; it cannot supply an ambient superset of all finite words or all finite syntax trees.
2. Iterated finite Cartesian products `X^n` for all `n ∈ ℕ` and their countable union `⋃_{n ∈ ℕ} X^n` require:
   - A Natural Numbers Object (NNO) `ℕ` with primitive recursion / induction,
   - Indexed family / Replacement or Strong Collection, and
   - Inductive set / W-type formation with structural recursion and induction principles.

## Decision
1. **Do NOT** add an unapproved "arbitrary free object exists" axiom or expand `SetSemantics` trusted authority during Phase 2C.
2. Represent infinite free monoids, free term algebras, and free associative algebras honestly at **Layer C (Effective Generated Structures)** with exact universal extension algorithms and explicit `:bounded_enumeration` labels.
3. Use ST1 + ST2 (`construct_universal_product_with_pairing`) for genuine `KernelChecked` formal universal property constructions in Phase 2C.
4. Defer formal infinite inductive carrier formation (Finite Sequences, Inductive Term Formation) to a future Owner-approved SetSemantics foundation ADR.
