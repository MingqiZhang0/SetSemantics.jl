# PC-003 — injective composition

Provenance: [Grimm, published PDF](https://jfr.unibo.it/article/download/1899/1396), §3.3, printed p.105. Exact boundary: the injectivity clause in the unnumbered composition sentence. Surjectivity, bijectivity and converse claims are excluded. The paper gives the assertion without a local derivation; every proof step here is SOURCE_IMPLICIT_RECONSTRUCTION. This narrower fragment is explicit, not an invented numbered lemma.

| Source notation | Formal representation | Translation note | Fidelity |
|---|---|---|---|
| f:A→B, g:B→C | admitted total maps | actual domain equals source | exact |
| injections | `map_injective_formula` | conditional hypotheses, not axioms proved here | exact |
| g composed f | `compose_maps(g,f)` | values expand to nested applications | exact |
| injective composite | bounded x,y implication | preserves universal scope | exact |

| Step | Source role | Operation | Authority/status | Gap |
|---|---|---|---|---|
| S01 | SOURCE_IMPLICIT_RECONSTRUCTION | introduce x,y and equal composite values | KERNEL_CHECKED | — |
| S02 | SOURCE_IMPLICIT_RECONSTRUCTION | use g injectivity | KERNEL_CHECKED | — |
| S03 | SOURCE_IMPLICIT_RECONSTRUCTION | use f injectivity | KERNEL_CHECKED | — |
| S04 | SOURCE_IMPLICIT_RECONSTRUCTION | discharge, generalize, admit, replay | KERNEL_CHECKED | — |

Assumptions: arbitrary domains may be empty; maps are total and composable. The two injection hypotheses are discharged in the conditional theorem. Set/map declaration obligations are explicitly assumed, recorded in `explain` provenance and counted separately by the runner. No imported mathematical theorem, equality rewrite axiom or strengthened injection hypothesis. Independent atomic IR expectations check compound application and indices 1/0. Same display names do not merge binders. Foreign-theory admission and wrong-target kernel checks reject. This uses direct certificates, so structured session identity/failure atomicity are NOT_APPLICABLE. One exact target is kernel checked, admitted, encoded through the existing bundle format, replayed in a fresh process and canonically re-encoded. No open gap.
