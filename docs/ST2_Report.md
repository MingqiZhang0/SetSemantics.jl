# JMC-ST2 Report: Functional-Relation Map Formation & Compositional Morphisms

## 1. Baseline, Candidate & Dependency Identity

- **Julia runtime**: `1.13.1` (executed with `JULIA_NUM_THREADS=1`, `JULIA_NUM_PRECOMPILE_TASKS=1`, `OPENBLAS_NUM_THREADS=1`).
- **SetSemantics** (`F:/MathConstructsWorkshop/SetSemanticsWorkspace/SetSemantics-st1-cartesian-product`):
  - Parent ST1 baseline: `codex/st1-cartesian-product-research` @ `483e890aa0483802d39a81964eceab7801c250fa` (`3bdc2602db91b7e30c55fd42cffac48a9f94a3e3` prior source candidate).
  - Isolated ST2 branch: `codex/st2-functional-relation-map-formation`.
- **Algebra.jl** (`F:/MathConstructsWorkshop/Algebra.jl`):
  - Parent ST1 baseline: `codex/jmc-st1-cartesian-product-integration` @ `d897019ad14720c97e5eb1d19681d03fe24180b8`.
  - Isolated ST2 branch: `codex/jmc-st2-compositional-morphisms`.
  - `Project.toml` `[sources]` points directly to `../SetSemanticsWorkspace/SetSemantics-st1-cartesian-product`.

---

## 2. Answers to the 23 Required Questions

1. **Actual candidate & dependency identity**: See Section 1 above. Both ST2 branches are isolated local research candidates; no production branch, tag, or remote was modified.
2. **True mathematical semantics of `MapDeclaration`**: In `SetSemantics/src/theory/mathematical_declarations.jl`, `MapDeclaration` represents a **setoid-extensional map** `f : domain → target` (`domain ⊆ source`) with required obligations `map.domain_inclusion` and `map.respectfulness` (`∀x,y∈dom, x =_dom y ⇒ f(x) =_target f(y)`).
3. **How strict uniqueness is expressed**: SetSemantics's Phase A–F Formal IR has `ElementEqualityFormula` (contextual setoid equality) and no separate primitive `=strict` formula node. Strict uniqueness is enforced via **carrier equality-interpretation governance** (`_is_strict_equality_interpretation`): automatic `MapDeclaration` formation requires the codomain `B` to carry a certified strict/extensional equality interpretation (`eq.foundation.extensional.v1` or `eq.strict.set.v1`) together with admitted/proven totality, functionality, and input-respectfulness evidence.
4. **Difference between setoid uniqueness and strict uniqueness**:
   - **Strict unique existence**: `B` has strict equality (`eq.foundation.extensional.v1` / `eq.strict.set.v1`); unique output modulo `=_B` determines a unique element, legally forming `Γ_f ⊆ A × B` and `MapDeclaration` `f : A → B`.
   - **Setoid functional relation**: `B` has a general setoid equality (`eq.setoid.declared.v1`, e.g., mod-2 equivalence on `{0,1,2,3}`); output is unique only up to equivalence class. ST2 **explicitly rejects** automatic `MapDeclaration` formation (preventing unauthorized Choice) and preserves the morphism as a qualified `RelationalOperation`.
5. **Whether function graphs are genuinely formed**: **Yes.** `_admit_functional_relation_map` reuses ST1 (`settheory.cartesian_product.v1`) to form `P = A × B` and ST0 (`settheory.bounded_separation.v1`) to form `Γ_f = {p ∈ P : R(π₁(p), π₂(p))}` with canonical inclusion `ι_Γ : Γ_f → P`.
6. **Whether `MapDeclaration` is automatically generated**: **Yes**, for strict-codomain functional relations, via `_admit_functional_relation_map` without pre-declaring the target map.
7. **Mathematical existence basis**: `settheory.functional_relation_map.v1` with `axiom_rules = (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality, :UniqueChoice)` and `contract_mode = :STRICT_UNIQUE_EXISTENCE`. Explicitly distinguishes **Unique Choice** from general Axiom of Choice and excludes LEM.
8. **Whether new foundation authority was added**: Added as an **isolated research candidate** capability (`settheory.functional_relation_map.v1`) in `_st2_set_theory_provider()` (not enabled in default production authority).
9. **Whether Owner approval is required**: **Yes.** Promoting `settheory.functional_relation_map.v1`, `map_interface.jl` public API, or Tag 11 persistence into default production authority / formal `TheoryBundle` v1 requires explicit Owner approval.
10. **Whether relational map composition is complete**: **Yes.** `compose_relational_operations(theory, S, R, key, name)` constructs `(S ∘ R)(a, c) := ∃b∈B, R(a, b) ∧ S(b, c)` and proves totality, functionality, and respectfulness as `KernelChecked` theorems, rejecting mismatched middle carriers.
11. **Composite map construction capability**: `construct_composite_map` builds `g ∘ f : A → C` via `R(a, c) := c =_C g(f(a))` (`KernelChecked` totality/functionality/respectfulness), forming a new `MapDeclaration` when `C` is strict or a `RelationalOperation` when `C` is a non-trivial setoid.
12. **Restriction map construction capability**: `construct_domain_restriction_map` constructs `f|_H : H → B` from `f : A → B` and `SubcarrierInclusion` `ι : H → A` by reusing `construct_composite_map(f, ι)`. Codomain restriction to `K ⊆ B` remains explicitly separate (requiring image-in-`K` evidence).
13. **Pairing map & universal property**: `construct_product_pairing_map` constructs `⟨f, g⟩ : X → A × B` over ST1-constructed `A × B` with `KernelChecked` totality, functionality, and respectfulness, and forms a `MapDeclaration` `h : X → A × B` satisfying `∀x∈X, π₁(h(x)) =_A f(x) ∧ π₂(h(x)) =_B g(x)`.
14. **Inverse map capability boundary**: `construct_relational_inverse` forms `R_{f⁻¹}(b, a) := f(a) =_B b` from injectivity + surjectivity evidence (`KernelChecked` totality/functionality/respectfulness); elevates to `MapDeclaration` `f⁻¹ : B → A` **only** when `A` has strict equality, and stays `RelationalOperation` when `A` is a non-trivial setoid.
15. **Whether induced operations can form formal maps**: **Yes**, for unary induced `RelationalOperation`s whose subcarrier has strict equality (via `form_map_from_functional_relation`); non-trivial setoid subcarriers remain qualified `RelationalOperation`s (GEN2B preserved intact).
16. **Quotient-valued map research progress**: **Complete (conditional on qualified `QuotientProjection`).** `construct_quotient_valued_map` composes `q : B → Q` with setoid-functional `R : A ↝ B` via ST2-D to form `R_Q(x, c) := ∃y∈B, R(x, y) ∧ q(y) =_Q c` (`KernelChecked` totality/functionality/respectfulness), elevating to a strict `MapDeclaration` `f_Q : A → Q` when `Q` has strict equality without choosing representatives in `B`.
17. **Whether users must write structure-specific algorithms**: **No.** All constructions (composition, restriction, pairing, inverse, quotient-valued descent) reuse the single generic `compose_relational_operations` + `settheory.functional_relation_map.v1` pipeline.
18. **Whether newly formed maps participate in further constructions**: **Yes.** Verified recursively in Case E (constructed composite `h = g ∘ f` immediately consumed to construct domain restriction `h|_H : H → C`) and in Case A / Case G (`KernelChecked` theorems proved over the newly constructed map).
19. **Actual scope of persistence**: Added isolated Tag 11 candidate `_TAG11_CONSTRUCTED_MAP_ENTRY` (`0x0B`) in `constructed_carrier_persistence.jl`. Formal `TheoryBundle` v1 (tags 1..9) is untouched and fails closed on Tag 11 bytes. Replay never deserializes a pre-qualified map; it re-executes `_admit_functional_relation_map` from scratch and verifies exact `semantic_id` and `digest` matches.
20. **Independent cross-process replay result**: **PASS** (exit code 0). Producer process constructed `st2.f_xproc` (`ss2:1bd44d7bea2742b8fb563a5eed7b431bf6e01dfaba6a7fb8e412a0c9c6ae9007`), wrote Tag 11 bytes to disk; fresh consumer process replayed from disk, verified exact `semantic_id` / `digest` / `:foundation_constructed` provenance, and proved a new `KernelChecked` theorem over the replayed map.
21. **Actual tests & exit codes** (all run sequentially with `JULIA_NUM_THREADS=1`, `JULIA_NUM_PRECOMPILE_TASKS=1`, `OPENBLAS_NUM_THREADS=1`):
    - SetSemantics ST2 (`test/test_st2_functional_relation_map.jl`): **25/25 PASS**, exit 0, 18.0s.
    - Algebra.jl ST2 (`test/test_st2_compositional_morphisms.jl`): **28/28 PASS**, exit 0, 30.9s.
    - Cross-process Tag 11 replay (`st2_xproc_replay.jl` produce + consume): **PASS**, exit 0.
    - SetSemantics ST0 regression (`test/test_st0_bounded_separation.jl`): **22/22 PASS**, exit 0, 12.4s.
    - SetSemantics ST1 regression (`test/test_st1_cartesian_product.jl`): **53/53 PASS**, exit 0, 20.7s.
22. **Current mathematical limitations**:
    - Strict equality is currently tracked at the carrier equality-interpretation level rather than as a dedicated binary `=strict` formula node in Phase A–F Formal IR.
    - Graph compatibility axiom in `_admit_functional_relation_map` is admitted as a foundation defining-extension step rather than compiled as a `KernelChecked` proof from `R`'s respectfulness + saturation.
    - Complete quotient-carrier construction (`Q = B / =_B`) is deferred to ST3.
    - Full `Algebra.jl` `Pkg.test()` (~9m) was not re-run in this turn to respect desktop resource budget; targeted ST0/ST1/ST2 suites and cross-process replay all passed.
23. **ST3 minimal R&D plan**:
    - Implement `settheory.quotient_carrier.v1` (equivalence-class carrier `Q = B / ~` with canonical projection `q : B → Q` and `eq.foundation.extensional.v1` strict equality on `Q`).
    - Connect ST3 quotient carriers directly to ST2-F (`construct_quotient_valued_map`) so every setoid-functional `RelationalOperation` `R : A ↝ B` automatically descends to a genuine `MapDeclaration` `f_Q : A → B/=_B`.
    - Add isolated Tag 12 (or unified constructed-object) replay for quotient carriers.
