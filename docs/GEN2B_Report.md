# JMC-GEN2B: Recursive Mathematical Construction & SetTheory Bridge

## 1. Candidate & Dependency Identity

- **Algebra.jl Branch**: `codex/jmc-gen2b-recursive-construction`
- **Parent Baseline (GEN2)**: `080ddc2a43a7318bb15ae3e4c3150d2813591b92` (`codex/jmc-gen2-definition-driven-construction`)
- **SetSemantics Baseline (Unchanged)**: `eacf16eaac1815120dfef853cd2db143fb8debf4` (`SetSemantics-campaign5-release-qualification`)
- **Julia Version**: `1.13.1`

## 2. Functional Relation Output Saturation (GEN2B-B)

### Mathematical Conclusion
A qualified `RelationalOperation` $M(x_1, \dots, x_n, y)$ verified for totality, functionality modulo target setoid equality, and input respectfulness is **not** automatically saturated with respect to target setoid equality $=_T$.

### Distinction: Raw $M$ vs Saturated $\bar{M}$
Define the output-saturated relation:
$$\bar{M}(x_1, \dots, x_n, y) \;\iff\; \exists v \in T,\; M(x_1, \dots, x_n, v) \wedge v =_T y.$$

In `prove_saturated_relation_properties` (`src/generative/relational_operations.jl`), we generate `KernelChecked` theorems for any arity $n \ge 0$ proving:
1. Totality of $\bar{M}$
2. Functionality of $\bar{M}$ modulo $=_T$
3. Respectfulness of $\bar{M}$
4. Output saturation: $\bar{M}(x, y_1) \wedge y_1 =_T y_2 \Rightarrow \bar{M}(x, y_2)$
5. Graph inclusion: $M(x, y) \Rightarrow \bar{M}(x, y)$
6. Same equivalence-class-valued operation: $\bar{M}(x, y) \wedge M(x, y') \Rightarrow y =_T y'$

Note: (6) does **not** claim pointwise logical equivalence $M \Leftrightarrow \bar{M}$; it establishes that $M$ and $\bar{M}$ determine the exact same setoid-valued operation.

### Finite Countermodel Verification (Case C)
On $S = \{0, 1\}$ with $0 \approx 1$, $M(x, y) \iff y = 0$, $H = \{h\}$, $\iota(h) = 1$:
- Raw $M$ is total, functional, respectful, and $H$ is closed modulo $\approx$.
- Direct restriction $M(\iota(h), \iota(k))$ **fails totality** ($M(1, 1) = \text{false}$).
- Saturated induced relation $\exists v \in S,\; M(\iota(h), v) \wedge v \approx \iota(k)$ **succeeds totality**.

### Fail-Closed Relation Schema Substitution
`_subst_schema_term` and `_subst_schema_formula` in `src/generative/relational_operations.jl` are now strictly **fail-closed**:
- Supported `FormalTerm` nodes: `BoundVariableTerm`, `MapApplicationTerm`, `DeclaredConstantTerm`, `FormalMapSymbol`, `FormalRelationSymbol`, `ParameterTerm`, `_SurfaceVariableTerm`.
- Supported `FormalFormula` nodes: `ElementEqualityFormula`, `MembershipFormula`, `AndFormula`, `OrFormula`, `ImpliesFormula`, `ExistsInFormula`, `ForAllInFormula`.
- Any unrecognized `FormalTerm` or `FormalFormula` node throws `ArgumentError` instead of being silently treated as a closed constant.

## 3. Recursive Substructure Construction & Identity Inheritance (GEN2B-A, C, D)

- **`substructure_closure_obligations`** (`src/generative/construction_contracts.jl`): Extended to `RelationalOperation` of arbitrary arity $n \ge 0$:
  $$\forall h_1 \in H_1, \dots, \forall h_n \in H_n, \forall v \in T,\; M_A(\iota_1(h_1), \dots, \iota_n(h_n), v) \Rightarrow \exists h \in H_T,\; v =_T \iota_T(h).$$
- **`induced_operation_schema`** (`src/generative/substructure_construction.jl`): Uses the saturated induced contract for `RelationalOperation`:
  $$M_H(h_1, \dots, h_n, h) \iff \exists v \in T,\; M_A(\iota_1(h_1), \dots, \iota_n(h_n), v) \wedge v =_T \iota_T(h).$$
- **`prove_induced_operation_totality` & `prove_induced_operation_respectfulness`**: Completed for `RelationalOperation` of arbitrary arity $n \ge 0$, producing `KernelChecked` theorems.
- **`prove_composed_injection_injectivity`**: Proves injectivity of composed inclusion expressions $\iota(j(c))$ without fabricating unauthorized `MapDeclaration`s.
- **`inherit_equational_identity`** (`src/generative/identity_inheritance.jl`):
  - Extended to `RelationalOperation` parent operations of arbitrary arity $n \ge 0$ (using parent `totality` and `respectfulness`/`functionality` to bridge subalgebra witnesses to parent evaluation witnesses).
  - Extended to **conditional equational identities** ($E_1 \wedge \dots \wedge E_k \Rightarrow E$).
- **`construct_relational_subalgebra(..., inherit_laws=true)`**: Automatically inherits parent laws, registers them as verified `EquationalLaw`s in `sub_spec`, and accurately distinguishes `:qualified_signature_only`, `:partial_theory_inherited`, and `:full_equational_theory_inherited`.
- **Two-Level Recursion & Re-Consumption (Cases A & D)**: Verified $A \to B \to C$ where $B$ and $C$ are constructed by the exact same generic mechanism, laws are inherited across both levels, and `sub_C.sub_spec` is directly consumed by `prove_equational_goal` to prove a new non-trivial theorem ($f_C^3(x) = f_C(x)$), followed by independent Julia process `TheoryBundle` replay.

## 4. Equalizer & Quotient Algebra Prototype (GEN2B-F, G)

Implemented in `src/generative/equalizer_and_quotient.jl`:
- **Equalizer Unified Construction**: `equalizer_predicate`, `equalizer_image_soundness_formula`, `equalizer_image_completeness_formula`, and `prove_equalizer_closure` (for unary and binary/het-binary operations of arbitrary homomorphisms $f, g : A \to B$). Fixed-point is the special case $g = \text{id}_A$; kernel is the special case $g = 0$ when a zero map exists.
- **Generic Quotient Prototype**: `QuotientProjection` (verifying totality, respectfulness, surjectivity, and kernel reflection $\pi(x) =_Q \pi(y) \iff x \sim y$), `quotient_operation_schema` (using local existential witnesses without Choice), `prove_quotient_operation_totality`, `prove_quotient_operation_respectfulness`, `prove_quotient_operation_functionality`, and `construct_quotient_relational_operation`.

## 5. SetTheory Bridge: Bounded Separation Gap Analysis & Minimal Extension Proposal (GEN2B-E)

### Current Baseline in `SetSemantics-campaign5-release-qualification`
Inspection of `src/theory/carrier_origin.jl`, `src/foundation/set_theory_provider.jl`, `src/foundation/parameterized_construction.jl`, and `src/foundation/mathematical_completion.jl` confirms:
1. SetSemantics already contains internal prototypes (`_ConstructedCarrierDeclaration`, `_FoundationCapabilitySpec`, `_ParameterizedSeparationFamily`) for Bounded Separation over an admitted support carrier $A$.
2. However, these mechanisms are **internal-only** (not exported in the public API) and `_ConstructedCarrierDeclaration` is **explicitly rejected by formal `TheoryBundle` export** to prevent provenance loss.
3. No public API currently exists to admit a separated carrier $B = \{x \in A : P(x)\}$ together with its canonical inclusion $\iota : B \to A$ and exact-image axioms ($\forall h \in B, P(\iota(h))$ and $\forall x \in A, P(x) \Rightarrow \exists h \in B, \iota(h) =_A x$) into a portable `TheorySnapshot`.

### Minimal Extension Proposal (Requires Owner Decision)
To enable automatic carrier formation (eliminating pre-declared sub-carriers $H$ in `Algebra.jl`) without bypassing SetSemantics authority:
1. **Axiomatic Basis**: Opt-in Constructive Bounded Separation capability (no Choice, no Excluded Middle) parameterized by an admitted support carrier $A$ and a portable formula $P(x)$ that is **saturated with respect to $=_A$** ($\forall x, y \in A, (P(x) \wedge x =_A y) \Rightarrow P(y)$) when forming a setoid sub-object.
2. **Conservative Extension**: Introducing a fresh carrier $B$, total respectful injective map $\iota : B \to A$, and exact-image axioms is conservative over any model of SetSemantics + Bounded Separation.
3. **Owner Decision Required**: Promoting `_ConstructedCarrierDeclaration` + Bounded Separation capability + canonical inclusion to the public SetSemantics API and defining `TheoryBundle` wire-schema provenance encoding. Until approved, `Algebra.jl` keeps its production SetSemantics baseline unchanged and marks carrier-forming constructions (equalizer/fixed-point/quotient) as conditional on admitted carriers.

## 6. Open / Future Directions

- Full Birkhoff HSP quotient identity inheritance (`inherit_equational_identity_to_quotient` for arbitrary nested relational terms) and quotient-then-substructure chaining.
- Automatic carrier generation once SetSemantics Bounded Separation public API & bundle persistence are approved by Owner.
- Compositional `GenerativeTheorySpec` descriptor reconstruction recipe on top of `TheoryBundle` replay.
