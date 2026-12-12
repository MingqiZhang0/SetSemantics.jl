# ADR: SetSemantics ST0 `_verify_bounded_czf_predicate` Bug on `ImpliesFormula`

## Status
**RESOLVED** in Algebra Phase 3B (Task A) via strictly scoped implementation fix in `SetSemantics` branch `codex/st0-bounded-separation-implication-fix`.

- **Pre-fix SetSemantics SHA**: `2b937edc3feb7c83c0e4e1db8bacb1daf4cba946`
- **Post-fix SetSemantics SHA**: `539c14286f4a0842d6399911b91d1147a3d43ff2`
- **Trust Boundary Impact**: None. No change to `_KERNEL_MAX_WORK`, proof kernel acceptance rules, SS IR semantics, mathematical equality semantics, foundation authority, `TheoryBundle` wire schema, default axioms, or `VerificationClass`.

## Context
In Algebra Phase 3A, we implemented formal ST0 bounded-separation carrier constructors for:
- The unit group carrier `R× = {a ∈ R : Unit(a)}` (`construct_formal_unit_carrier`), with KernelChecked setoid-compatibility theorem `prove_unit_predicate_compatibility`.
- The ring center carrier `Z(R) = {a ∈ R : ∀r ∈ R, a·r = r·a}` (`construct_formal_center_carrier`), with KernelChecked setoid-compatibility theorem `prove_center_predicate_compatibility`.

Both predicates are bounded CZF Δ₀ formulas over the ring carrier `R` and its product presentation `P`, and both use `ImpliesFormula` to express projection-conditioned multiplication (`(p1(p) = a ∧ p2(p) = b) ⇒ mul(p) = ...`).

## Pre-Fix Minimal Reproduction (on `2b937edc3feb7c83c0e4e1db8bacb1daf4cba946`)
Calling `construct_formal_unit_carrier(t, ur)` or `construct_formal_center_carrier(t, ur.ring)` triggered:
```text
FieldError: type ImpliesFormula has no field `left`, available fields: `antecedent`, `consequent`
  [1] getproperty at Base_compiler.jl:57 [inlined]
  [2] _verify_bounded_czf_predicate(pred::ExistsInFormula / ForAllInFormula, el_kind::FormalKind)
      at SetSemantics-st1-cartesian-product/src/foundation/bounded_separation.jl:105
```

## Root Cause & Minimal Fix
`SetSemantics._verify_bounded_czf_predicate` in `src/foundation/bounded_separation.jl:104-106` grouped `ImpliesFormula` with `AndFormula` and `OrFormula` and accessed `.left` / `.right`, whereas `ImpliesFormula` defines fields `antecedent` and `consequent`.

Fixed in `src/foundation/bounded_separation.jl` by splitting `ImpliesFormula` into its own branch pushing `f.antecedent` and `f.consequent` onto the traversal stack, and adding 8 targeted regression tests in `test/test_st0_bounded_separation.jl` (33/33 PASS).

## Recovered Phase 3A Formal Constructions (Layered Status)
With `539c14286f4a0842d6399911b91d1147a3d43ff2`:
1. **Predicate setoid-compatibility**: `KernelChecked` (`prove_unit_predicate_compatibility`, `prove_center_predicate_compatibility`).
2. **Formal ST0 separated carriers**: Recovered and verified (`construct_formal_unit_carrier` produces `AlgebraicCarrier` $R^\times$; `construct_formal_center_carrier` produces `AlgebraicCarrier` $Z(R)$).
3. **Canonical inclusion maps**: Recovered and verified (`SubcarrierInclusion` $\iota : R^\times \hookrightarrow R$ and $\iota : Z(R) \hookrightarrow R$ with foundation-certified soundness, completeness, and equality reflection).
4. **Full formal group/subring closure structures**: Not automatically conferred by carrier separation alone; inducing the full `Group` structure on $R^\times$ and `Subring` structure on $Z(R)$ remains an explicit higher-layer closure obligation.
