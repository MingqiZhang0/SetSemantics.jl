# BIND-14 contextual reduction prototype results

Status: **design evidence only**. The prototype does not repair production or
qualify a repair candidate.

## Setup and result

- Source base: `8eb7d5866346aab8aaa180e6b6311e3c000a3ed0`.
- Runtime: Julia 1.13.0.
- Execution: the base `Project.toml` and `src/` were copied to a fresh temporary
  project; this driver was copied into that project and run with a private
  temporary Julia depot. The package source copy was not patched.
- Driver: [bind14_contextual_reduction_prototype.jl](../../scripts/design/bind14_contextual_reduction_prototype.jl).
- Result: **57 passed, 0 failed, 0 errors** in the single prototype test set.

The first run exposed that a free de Bruijn coordinate can be unresolved even
when nominal captures are empty. The prototype was amended so the public helper
retains open BV source for map application, full-target preimage, and EmptySet
membership. The final run passed with those controls included.

## Required case matrix

| Case | Expected disposition | Observed disposition | Result |
|---|---|---|---|
| P1 ground `id_D(p)` with `p ∈ D` | Immediate reduction to `p` | Returned `p`; digest and encoded bytes matched `p` | Pass |
| P2 live nominal identity carrier | Defer at helper; lower under exact live frame | Deferred recipe lowered to `p` with exact frame and current `p ∈ X` fact | Pass |
| P3 expired nominal identity carrier | Retain; reject lowering with empty actual frame | Session-local wrapper; lowering rejected | Pass |
| P4 saved `FormationContext` | Must not restore liveness | Same expired wrapper rejected with saved context | Pass |
| P5 same-name foreign frame | Reject exact-token mismatch | Rejected | Pass |
| P6 different-name foreign frame | Reject exact-token mismatch | Rejected | Pass |
| P7 explicit BV | Defer without kind frame; lower with owned coordinate | Open `BV₀` deferred; exact `ObjectKind` frame lowered it | Pass |
| P8 copy/deepcopy | Preserve source and nominal identity | Immutable wrappers retained identity under both operations | Pass |
| P9 ground full-target preimage | Preserve canonical output bytes/digest | Prototype output equaled existing preimage output, bytes, and digest | Pass |
| P10 live nominal full-target preimage | Retain complete map until exact frame | Deferred recipe lowered to the existing portable comprehension form | Pass |
| P11 expired nominal full-target preimage | No portable publication | Lowering rejected, including when passed saved context | Pass |
| P12 non-full preimage | Keep existing source-retaining route | Existing `_ScopedComprehension` remained session-local and rejected root canonicalization | Pass |
| P13 composite hidden intermediate | Keep all producer components; reject expired source | Composite full-target recipe retained the map and rejected without its frame | Pass |
| P14 partial declared source | Preserve declared source separately from actual domain | Partial map recipe retained the source endpoint and rejected after expiry | Pass |
| P15 ground EmptySet membership | Reduce to `Bottom` after qualification | Returned `BottomFormula` with current `p ∈ D` | Pass |
| P16 live nominal EmptySet ambient | Defer; lower under exact live frame | Deferred formula lowered to `BottomFormula` | Pass |
| P17 expired ambient plus saved membership fact | Do not erase the ambient | Rejected under the saved `p ∈ X` context after its frame expired | Pass |
| P18 foreign identity use | Reject foreign frame; preserve nested dependencies | Foreign frame rejected; `id_X(id_X(p))` lowered only under exact owner | Pass |
| P19 structural child `f(p)` | Validate child before identity erasure | Missing child formation fact rejected before reduction | Pass |
| P20 BIND-13 current leaf context | Re-derive valid structural result in current context | Same child passed when its exact current fact was supplied | Pass |
| P21 BIND-12 stored requirement | Requirement alone is not authority | Zero-capture recipe with missing current fact rejected | Pass |
| P22 BIND-11 capture removal by substitution | Recompute source; do not infer readiness | Substituting a surface argument removed its capture, but absent `p ∈ D` still rejected lowering | Pass |
| P23 source-child erasure mutation target | Ordinary owning assertion must fail when validation is bypassed | Prototype source guard rejected malformed child; production mutation remains future work | Pass |
| P24 shared source-erasure lifecycle | Same exact-frame rule on all three surfaces | Identity, full-target preimage, and EmptySet wrappers all used the same modeled exact-frame gate | Pass |

## Additional runtime controls

- A composite map with an identity component deferred as one complete producer
  and lowered to the existing formal-map application under its live frame.
- Boolean membership over a union of EmptySets retained its nominal ambient and
  lowered to the existing `OrFormula` only under the exact frame.
- Identity-relation dispatch remained a control: the resulting equality formula
  retained the relation carrier as its equality context and stayed session-local.
- A formal-map application stayed on the existing canonical `MapApplicationTerm`
  path. A ground composite application with an identity component also used the
  existing canonical output.
- Open BV coordinates caused deferral on all three source-erasing surfaces; the
  corresponding owned `SetKind` frames allowed preimage and membership lowering.

## Interpretation and limits

The model uses actual SetSemantics base terms, map signatures, current formation
facts, structural validation helpers, canonical constructors, byte encoding,
and semantic digests. It exercises the proposed wrapper shapes and the critical
`Δ`/`Γ` decisions in an executable harness.

It does **not** install the wrappers into `canonicalize`, substitution dispatch,
proof entry points, or production helper methods. The 57 assertions establish
that the selected representation and lifecycle are coherent with the current
IR; they are not BIND-14 repair qualification, a full test-suite result, or
independent verification. Production integration must add the owning regression
tests and mutation described in the design report.
