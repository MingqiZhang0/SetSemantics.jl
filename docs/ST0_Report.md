# JMC-ST0 Report: Bounded Separation & Constructed Carrier Integration

## 1. Baseline, Branches & Runtime

- **Workspace**: `F:\MathConstructsWorkshop` (note: drive letter `F:` in local environment; baseline commits verified verbatim).
- **Julia Runtime**: `julia version 1.13.1`.
- **SetSemantics Isolated Research Branch**: `codex/st0-bounded-separation-research` (worktree `SetSemantics-st0-bounded-separation`, branched from fixed baseline `eacf16eaac1815120dfef853cd2db143fb8debf4`).
- **Algebra.jl Isolated Research Branch**: `codex/jmc-st0-constructed-carrier-integration` (branched from GEN2B candidate `08880ef3cda79de5063e918a2c090767a42513b6`, parent `080ddc2a43a7318bb15ae3e4c3150d2813591b92`).
- **GEN2B Report Fix (Section 4.1)**: Corrected `docs/GEN2B_Report.md` line 53 from $f_C^4(x) = x$ to $f_C^3(x) = f_C(x)$ to match `test/gen2b_recursive_construction.jl:145–157`.
- **Research Candidate Status**: All new ST0 capabilities in SetSemantics and Algebra are isolated research candidates on dedicated branches. No approved baseline was modified, no formal `TheoryBundle` wire tag was enabled, and no proof kernel acceptance rule was changed.

---

## 2. ST0-A: SetSemantics Baseline Capability Analysis

Direct inspection of `SetSemantics` at `eacf16eaac1815120dfef853cd2db143fb8debf4` established:

1. **Reusable Mechanisms Already Present**:
   - `_ConstructedCarrierDeclaration <: AbstractDeclaration` (`src/theory/carrier_origin.jl:789`), with `_is_set_declaration(::_ConstructedCarrierDeclaration) = true`, `formal_symbol`, `element_kind`, `required_obligations`, `assume_obligation`, `prove_obligation`, `_admit_constructed_carrier`, `_replay_constructed_carrier`, and `_carrier_origin_provenance`.
   - `map_candidate` and `relation_candidate` (`src/theory/mathematical_declarations.jl:181-213`) **already accept `_ConstructedCarrierDeclaration` as endpoints** via `_require_admitted_set` without any change to the formal `map_candidate` contract.
   - `_FoundationCapabilitySpec`, `_FoundationCapabilityRegistry`, `_ClosedIssuerRegistry`, `_FoundationDerivedExistenceBasis`, `_FoundationConstructionCertificate`, and `:BoundedSeparation` in `_ALLOWED_FOUNDATION_AXIOM_RULES`.
2. **Gaps Identified for Standalone Bounded Separation**:
   - `_ParameterizedSeparationFamily` (`src/foundation/parameterized_construction.jl`) only supports two-level union `Union_{l in L} {x in A : phi(l, x)}` (`:FunctionalFamilySupport` / `:EXACT_UNION`).
   - `_ALLOWED_FOUNDATION_CONSTRUCTION_KINDS` lacked `:BoundedSeparation`, `_ALLOWED_FOUNDATION_CONTRACT_MODES` lacked `:EXACT_SEPARATION`, and `_validate_capability_contract_correspondence` had no `:BoundedSeparation` branch.
   - No standalone single-level `_BoundedSeparationSpec`, no setoid predicate compatibility check, and no canonical inclusion map `ι : B → A` admission.
   - Two minimal carrier-qualification gaps for `_ConstructedCarrierDeclaration`:
     1. `admission_assumption_refs(theory, decl)` was only defined for `_MathematicalDeclaration` (`SetDeclaration`, `MapDeclaration`, `RelationDeclaration`).
     2. `_resolve_proof_premise(theory, premise::AdmissionAssumptionPremise)` (`src/proof/artifacts.jl:192`) only inspected `Tuple` admission evidence, not `_ConstructedCarrierAdmissionEvidence.obligations`.

---

## 3. ST0-B & ST0-C: Bounded Separation Mathematical Contract & Conservative Model Extension

### 3.1 Setoid Subobject Contract
Given an admitted support carrier $A$ (`SetDeclaration` or `_ConstructedCarrierDeclaration`), a portable, closed-except-`BV0` predicate $P(x)$ (`BV0 : element_kind(A)`), and admitted equality-compatibility evidence in `theory`:
$$\forall x \in A,\; \forall y \in A,\; (P(x) \land x =_A y) \Rightarrow P(y)$$
the reviewed foundation capability `settheory.bounded_separation.v1` (`:BoundedSeparation`, `:EXACT_SEPARATION`, `axiom_rules=(:BoundedSeparation, :Extensionality)`, `equality_interpretation=_EQ_FOUNDATION_EXTENSIONAL`) produces:

1. **Constructed Carrier**: $B = \{x \in A : P(x)\}$ as `_ConstructedCarrierDeclaration` with `_FoundationDerivedExistenceBasis` (distinct from `SetDeclaration`, provenance `_FOUNDATION_CONSTRUCTED_CARRIER`).
2. **Canonical Inclusion Map**: $\iota : B \to A$ (`MapDeclaration`, total and setoid-respectful: $\forall b, c \in B,\; b =_B c \Rightarrow \iota(b) =_A \iota(c)$).
3. **Foundation-Certified Defining Extension Axioms** (explicitly tagged `:FOUNDATION_CERTIFIED_DEFINING_EXTENSION`, **not** conflated with `KernelChecked` theorems):
   - **Soundness**: $\forall b \in B,\; P(\iota(b))$
   - **Completeness**: $\forall a \in A,\; P(a) \Rightarrow \exists b \in B,\; \iota(b) =_A a$
   - **Equality Reflection**: $\forall b \in B,\; \forall c \in B,\; \iota(b) =_A \iota(c) \Rightarrow b =_B c$

### 3.2 Conservative Model Extension Argument
In any model $\mathcal{M}$ of constructive set theory (CZF / IZF / ZF) validating Bounded Separation and Extensionality, where the admitted support carrier $A$ is interpreted as a setoid $(|A|^{\mathcal{M}}, \sim_A)$ and $P(x)$ is interpreted as a $\sim_A$-extensional predicate $P^{\mathcal{M}} \subseteq |A|^{\mathcal{M}}$:
- Interpret $|B|^{\mathcal{M}} := \{ a \in |A|^{\mathcal{M}} : P^{\mathcal{M}}(a) \}$ (exists by Bounded Separation).
- Interpret $=_B$ as the restriction of $\sim_A$ to $|B|^{\mathcal{M}}$ (an equivalence relation because $\sim_A$ is one).
- Interpret $\iota^{\mathcal{M}} : |B|^{\mathcal{M}} \to |A|^{\mathcal{M}}$ as the set-theoretic inclusion $b \mapsto b$.
- Then Soundness ($\forall b \in |B|^{\mathcal{M}}, P^{\mathcal{M}}(b)$), Completeness ($\forall a \in |A|^{\mathcal{M}}, P^{\mathcal{M}}(a) \Rightarrow a \in |B|^{\mathcal{M}} \land \iota^{\mathcal{M}}(a) \sim_A a$), Equality Reflection ($\iota^{\mathcal{M}}(b) \sim_A \iota^{\mathcal{M}}(c) \Rightarrow b \sim_B c$), and Respectfulness ($b \sim_B c \Rightarrow \iota^{\mathcal{M}}(b) \sim_A \iota^{\mathcal{M}}(c)$) all hold in $\mathcal{M}$ without altering the interpretation of any previously admitted carrier, map, relation, or formula. Hence the extension is conservative.

### 3.3 Predicate Freezing & Canonicalization
Julia callbacks `predicate_fn(x, ctx)` are strictly syntax builders: they are immediately evaluated inside `forall_in(A_sym; name=:x, kind=el_kind)` to freeze into a canonical de Bruijn `FormalFormula` (`BV0 = x`), checked by `_check_research_symbols!`, `is_portable`, `_check_bound_kinds`, and `_check_only_bvs_free(pred, 0)`. No Julia `Function` ever receives mathematical authority.

---

## 4. ST0-E: Unified Carrier Qualification Interface

- **Algebra (`src/operations.jl`)**: Replaced `SetDeclaration` with `const QualifiedCarrierDeclaration = Union{SetDeclaration, SetSemantics._ConstructedCarrierDeclaration}` (strict union, NOT `Any`), preserving all admission and setoid obligation checks, and added `carrier_provenance_kind(::AlgebraicCarrier)` (`:assumed_set` vs `:foundation_constructed`).
- **SetSemantics (`src/theory/carrier_origin.jl`, `src/proof/artifacts.jl`)**: Added `admission_assumption_refs(theory, ::_ConstructedCarrierDeclaration)` and `_admission_obligations(::_ConstructedCarrierAdmissionEvidence)` so `AdmissionAssumptionPremise` resolves setoid obligations on constructed carriers uniformly.
- **No change to `map_candidate`**: Confirmed that `map_candidate` already accepts `_ConstructedCarrierDeclaration` endpoints.

---

## 5. ST0-F, ST0-G, ST0-H: Experimental Verification & Replay

### 5.1 Vertical Fixed-Point Subalgebra Experiment (`test/st0_bounded_separation_integration.jl`)
1. User defines $A = (S, \{\mathrm{op}\}, \{\mathrm{op}(\mathrm{op}(x)) =_S x\})$ and non-identity endomorphism $\varphi : S \to S$ preserving $\mathrm{op}$.
2. `prove_fixed_point_predicate_compatibility` produces a `KernelChecked` theorem for $\forall x,y \in S, (\varphi(x) =_S x \land x =_S y) \Rightarrow \varphi(y) =_S y$.
3. `construct_bounded_separation_subcarrier` constructs $B = \{x \in S : \varphi(x) =_S x\}$ via `settheory.bounded_separation.v1` (**no `algebraic_carrier` call for $B$**), returning `SubcarrierInclusion` $\iota : B \to S$ and exact image contracts.
4. `prove_fixed_point_closure` proves closure (`KernelChecked`).
5. `construct_relational_subalgebra(..., inherit_laws=true)` induces $\mathrm{op}_B$ and automatically inherits $\mathrm{op}_B(\mathrm{op}_B(b)) =_B b$ (`KernelChecked`).
6. `prove_equational_goal` consumes `sub_B.sub_spec` to prove a new `KernelChecked` theorem: $\mathrm{op}_B^3(b) =_B \mathrm{op}_B(b)$.
7. **Recursive Separation (Case D)**: Constructs $C = \{b \in B : \psi(b) =_B b\}$ directly on top of constructed carrier $B$.
8. **Equalizer (Case C)**: Constructs $E = \{x \in S : \varphi(x) =_S \mathrm{op}(x)\}$ with `prove_equalizer_predicate_compatibility`.

### 5.2 Persistence & Replay Scope
- **Isolated Replay**: `_encode_bounded_separation_replay_artifact` / `_replay_bounded_separation` replays `(B, ι, axioms)` into `parent_theory`, re-verifying the descriptor, payload, support carrier, compatibility evidence, and foundation capability, and recovering identical carrier digest and `AlgebraicCarrier`.
- **Formal `TheoryBundle`**: `encode_artifact(theory_bundle(t))` **explicitly rejects** theories containing `_ConstructedCarrierDeclaration` (no provenance loss, no silent downgrade to `SetDeclaration`).

---

## 6. Owner Decision List (Required Before Production Qualification)

1. **Foundation Capability Approval**: Approve `settheory.bounded_separation.v1` (`:BoundedSeparation` / `:EXACT_SEPARATION`) as a reviewed foundation capability in `SetSemantics` v0.3+/v0.4.
2. **Unified Carrier Admission Assumption Resolution**: Approve extending `admission_assumption_refs` and `_resolve_proof_premise` (`_admission_obligations`) to `_ConstructedCarrierDeclaration`.
3. **Public Export of Constructed Carrier Interface**: Decide whether to export a public `AbstractCarrierDeclaration` / `QualifiedCarrierDeclaration` adapter in `SetSemantics` so downstream libraries (Algebra, Topology, Analysis, Geometry) do not reference internal `_ConstructedCarrierDeclaration`.
4. **Formal `TheoryBundle` Wire Extension (Tag 10 Proposal)**: To persist constructed carriers in formal `TheoryBundle`, approve a new wire tag (e.g., Tag 10: `ConstructedCarrierEntry`) encoding `_CarrierOriginDescriptor` TLV + `_FoundationDerivedExistenceBasis` digest + setoid obligation evidence + capability registry digest, with strict replay re-verification against an explicit `_FoundationCapabilityRegistry`.
