# PC-002 — Campaign 2 completed relation equation

Source: [Chajda–Länger arXiv v1](https://arxiv.org/pdf/2111.06282v1), Proposition 10 p.7. Formal target keeps the three mathematical hypotheses, existential composition witness, candidate diagonal/difference predicate and both implication directions. Composition written in the paper runs R first; target expands it to avoid notation ambiguity. Admitted setoid equality and respectful relations supply the equality-compatible reading.

| Step | Source operation | Previous status | Campaign 2 | Dependencies / gap |
|---|---|---|---|---|
| S01 | expand candidate and composition | STATEMENT_ONLY | KERNEL_CHECKED in full certificate | admitted carrier and relations |
| S02 | R(a,c), c=b gives R(a,b) | UNSUPPORTED | KERNEL_CHECKED | setoid reflexivity plus R respectfulness; GAP-PC002-001 resolved missing supplied evidence |
| S03 | difference branch and transitivity | DEFERRED | KERNEL_CHECKED | R subset S and S transitive |
| S04 | reverse classical branches, witnesses b/a | UNSUPPORTED | KERNEL_CHECKED | explicit R-membership split, reflexive R, setoid reflexivity; GAP-PC002-002 foundation requirement |

Actual respectfulness formula: four bounded variables, equal first coordinates AND equal second coordinates imply iff of relation memberships. Instantiate at a,a,c,b, use a=a and c=b, extract the forward implication and apply R(a,c). The independent regression uses unrelated carrier/relation names and proves the generic mechanism; no new primitive or opaque shortcut.

The local diagnostic supplies exactly R(a,b) OR not R(a,b) and checks the reverse source implication with existing Or elimination. The full universally quantified source theorem requires the bounded closure for this R across arbitrary a,b, admitted as a single explicit Assumed axiom. This is source classical provenance, not a computational decidability assertion or global forall-propositions axiom. The default intuitionistic kernel remains unchanged.

Assumptions: three mathematical hypotheses discharged in the conditional theorem; five separate declaration obligations (I's three setoid laws and one respectfulness contract each for R,S); one external logical premise retained as an axiom dependency. Fresh replay preserves the exact assumed axiom, theorem dependency, canonical bytes, theory identity and target identity. Missing declaration/premise evidence rejects. Tier 0 PASS, Tier 1 PASS in this explicitly supplied theory; exact kernel artifact, theorem admission, fresh/canonical replay PASS. Direct certificates do not exercise structured-session transactional lenses. No defect or core-change requirement.
