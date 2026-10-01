# PC-002 — relation equation

Provenance: [Chajda–Länger, arXiv v1](https://arxiv.org/pdf/2111.06282v1), Proposition 10, printed/PDF p.7. Boundary: this proposition only; incidence matrices and subsequent theorems are excluded. Full local source proof inspected. Composition in this paper runs R first; SetSemantics `compose_relations(after,before)` reverses the written argument order. Our target expands composition directly, avoiding that notation ambiguity.

| Source notation | Formal representation | Translation note | Fidelity |
|---|---|---|---|
| I; R,S | core domain; typed endorelations | arbitrary carrier, not finite | exact |
| R subset S | bounded pointwise implication | source premise | exact |
| reflexive R, transitive S | public property formulas | source premises | exact |
| diagonal union (S minus R) | equality OR (S AND NOT R) | predicate inlined, no atomic placeholder | exact |
| relation equality | two bounded quantifiers and iff | extensional reading | exact |

| Step | Source role | Operation | Authority/status | Gap |
|---|---|---|---|---|
| S01 | SOURCE_EXPLICIT | expand predicate and composition | STATEMENT_ONLY | — |
| S02 | SOURCE_EXPLICIT | equality transport | UNSUPPORTED in attempted proof | GAP-PC002-001 |
| S03 | SOURCE_EXPLICIT | transitivity branch | DEFERRED | — |
| S04 | SOURCE_EXPLICIT | classical split and diagonal witness | UNSUPPORTED in attempted proof | GAP-PC002-002 |

Hidden-assumption audit: usual set equality and classical membership case splitting; no nonemptiness used locally. Relations share exactly I. Equality in SetSemantics is contextual equivalence, so this translation reads the source in an equality-compatible setoid foundation. Such compatibility must be supplied explicitly to complete the proof; it is not silently asserted. The mathematical formula preserves variables, hypotheses, witnesses and target. Tier 0 PASS is representational, not proof success. Three source premises appear inside the conditional target; no admitted theorem or external axiom is used. Rejected copy certificates expose missing *supplied* evidence, not a proof of universal impossibility. Review equality laws available from admission and the classical foundation before considering kernel work. No defect or kernel-gap claim.
