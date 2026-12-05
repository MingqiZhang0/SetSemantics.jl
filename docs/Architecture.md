# Algebra.jl — Architecture & Mathematical Contracts (Phase 1)

## 1. Layering & Dependency Boundary

- `Algebra.jl` depends **exclusively** on the **Tier A Stable Public Core** of `SetSemantics.jl` (see `SetSemantics/docs/V0.3_Stable_Interface_Contract.md` §1.1).
- `Algebra.jl` imports **zero** `SetSemantics._*` internals and does not duplicate the proof kernel, `TheorySnapshot`, binder calculus, or provenance engine.
- `SetSemantics.jl` has **zero** reverse dependency on `Algebra.jl`.

## 2. Binary Operation Representation (`ALG0`)

### ALG0-A (Direct Product Carrier) — Blocked in v0.3 RC
`SetSemantics.map_candidate(theory, key, name, source, domain, target)` requires admitted `SetDeclaration` endpoints (`DeclarationRef`). `ProductSetTerm` (`product_set(G_sym, G_sym)`) is a `FormalTerm`, not an `AbstractDeclaration`. Thus a direct admitted `MapDeclaration` with `ProductSetTerm` as source is genuinely blocked in SetSemantics v0.3 RC.

### ALG0-B (Abstract Setoid Product Presentation) — Adopted in Phase 1
A binary operation $\mu : S \times S \to S$ is represented by:
- Carrier set $S$ (`SetDeclaration`, explicit setoid obligations)
- Product presentation carrier $P$ (`SetDeclaration`, explicit setoid obligations)
- Total projections $p_1 : P \to S$, $p_2 : P \to S$ (`MapDeclaration`, explicit `map.respectfulness`)
- Total operation map $\mu_P : P \to S$ (`MapDeclaration`, explicit `map.respectfulness`)
- Explicit `Axiom`s in `TheorySnapshot`:
  - `pair_exists`: $\forall a, b \in S, \exists p \in P, p_1(p) =_S a \land p_2(p) =_S b$
  - `pair_unique`: $\forall p, q \in P, (p_1(p) =_S p_1(q) \land p_2(p) =_S p_2(q)) \implies p =_P q$

$P$ is **not** claimed to be a ZFC-constructed Cartesian product; its presentation axioms are explicitly tracked by `SetSemantics.explain` and `axiom_dependencies`.

## 3. Structure & Evidence Contract (`ALG1`)

- `Magma(carrier, op)`: verifies `op.carrier == carrier`.
- `Semigroup(magma, associativity)`: verifies `associativity` is admitted in `TheorySnapshot` and its canonical statement equals `associativity_formula(op)`.
- `Monoid(semigroup, e, e_mem, left_id, right_id)`: verifies `e ∈ S` and left/right identity formulas.
- `Group(monoid, inv_map, inv_resp, left_inv, right_inv)`: adopts **Option A** (explicit total inverse endomap $\iota : S \to S$, avoiding implicit Axiom of Choice) and verifies left/right inverse formulas.
- `GroupHomomorphism(G, H, f, f_resp, preserves_mul)`: distinguishes ordinary maps from homomorphisms by requiring verified `multiplication_preservation_formula(opG, opH, f)`.

## 4. Future Extension Points (`ALG6`)

The composition-based, evidence-carrying design directly supports future `AbelianGroup`, `Subgroup`, `NormalSubgroup`, `QuotientGroup` (once `SetTheory` provides quotient carriers `GAP-PC005-001`), `Ring`, `Field`, `Module`, `VectorSpace`, and `LinearMap` without deep Julia subtype hierarchies.
