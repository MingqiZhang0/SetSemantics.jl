# PC-001 — indexed union

Provenance: [Grimm, published PDF](https://jfr.unibo.it/article/download/1899/1396), §3.4, printed p.108, `union_assoc`; surrounding family definitions pp.106–108. See the selection report for bibliographic metadata. Boundary: only union associativity, not intersection associativity or covering extension. The source supplies a named statement rather than a local proof script. Proof reassociation below is an implicit reconstruction.

| Source notation | Formal representation | Translation note | Fidelity |
|---|---|---|---|
| L | core SetKind parameter | outer index carrier | exact probe |
| J_l | SetKind map application | term is representable | exact probe |
| union over J_l | inner `set_family` index | map-result index rejected; guarded semantic union indices have a positive control | incomplete |
| equality of indexed unions | no full target | do not substitute an ambient-restricted theorem | incomplete |

| Step | Source role | Operation | Authority/status | Gap |
|---|---|---|---|---|
| S01 | SOURCE_EXPLICIT | outer binder and compound substitution | STATEMENT_ONLY | — |
| S02 | SOURCE_EXPLICIT | index by family value | UNSUPPORTED | GAP-PC001-001 |
| S03 | SOURCE_IMPLICIT_RECONSTRUCTION | existential witness reassociation | DEFERRED | — |

Hidden-assumption audit: family values are sets; indices need not be nonempty; source index identity is union equality. No declared universal ambient is supplied by the source. The probe does not encode that entire hypothesis or conclude the theorem. No imported theorem, finite diagnostic or kernel authority. Binder renaming and explicit de Bruijn substitution are checked for the supported outer portion. Partial Tier 0, blocked Tier 1, replay inapplicable. No fidelity deviation is accepted as a replacement target. The formation rejection is intentional, not a defect. Alternative guarded-domain translations remain a Campaign 2 investigation.
