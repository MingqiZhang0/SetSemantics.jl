# ADR: SetSemantics ST0 `_verify_bounded_czf_predicate` Bug on `ImpliesFormula`

## Status
Recorded in Algebra Phase 3A (SetSemantics left unmodified per Phase 3A trust-boundary contract).

## Context
In Algebra Phase 3A, we implemented formal ST0 bounded-separation carrier constructors for:
- The unit group carrier `R× = {a ∈ R : Unit(a)}` (`construct_formal_unit_carrier`), with KernelChecked setoid-compatibility theorem `prove_unit_predicate_compatibility`.
- The ring center carrier `Z(R) = {a ∈ R : ∀r ∈ R, a·r = r·a}` (`construct_formal_center_carrier`), with KernelChecked setoid-compatibility theorem `prove_center_predicate_compatibility`.

Both predicates are bounded CZF formulas over the ring carrier `R` and its product presentation `P`, and both use `ImpliesFormula` to express projection-conditioned multiplication (`(p1(p) = a ∧ p2(p) = b) ⇒ mul(p) = ...`).

## Minimal Reproduction
Calling `construct_formal_unit_carrier(t, ur)` or `construct_formal_center_carrier(t, ur.ring)` triggers:
```text
FieldError: type ImpliesFormula has no field `left`, available fields: `antecedent`, `consequent`
  @ SetSemantics SetSemantics-st1-cartesian-product/src/foundation/bounded_separation.jl:105
```

## Root Cause
`SetSemantics._verify_bounded_czf_predicate` in `src/foundation/bounded_separation.jl:105` accesses `.left` / `.right` on `ImpliesFormula`, whereas `ImpliesFormula` defines fields `antecedent` and `consequent`.

## Decision & Next Steps
- **No unauthorized SetSemantics modification**: Per Phase 3A rules, `SetSemantics` (`2b937edc3feb7c83c0e4e1db8bacb1daf4cba946`) is kept completely untouched.
- **What is already KernelChecked in Algebra.jl**: Both `prove_unit_predicate_compatibility` and `prove_center_predicate_compatibility` are full `KernelChecked` theorems.
- **Required Owner-approved SetSemantics fix**: Change `.left` / `.right` to `.antecedent` / `.consequent` in `SetSemantics/src/foundation/bounded_separation.jl:105` for `ImpliesFormula`, after which `construct_formal_unit_carrier` and `construct_formal_center_carrier` will succeed immediately with zero changes to `Algebra.jl`.
