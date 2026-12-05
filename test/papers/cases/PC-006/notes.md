# PC-006 — Nonemptiness-Guarded Indexed Family Intersection (Paulson 1993)

## Source
- **Author**: Lawrence C. Paulson
- **Title**: *Set Theory for Verification: I. From Foundations to Functions*
- **Venue**: *Journal of Automated Reasoning* 11(3), 353–389 (1993)
- **Identifiers**: DOI `10.1007/BF00881873`, `arXiv:cs/9311103`
- **Section**: Section 3 (General Intersection $\bigcap$ and Nonemptiness Guard)

## Mathematical Goal
Contrasting directly with `PC-001` (indexed union, which is well-defined even for $I = \emptyset$), indexed intersection $\bigcap_{i \in I} P_i$ requires $I \neq \emptyset$ to avoid introducing a universal set:
1. **Indexed Intersection Monotonicity**: If $\forall i \in I, \forall x \in U,\, M_P(i, x) \to M_Q(i, x)$, then
   $$\forall x \in U,\; (\forall i \in I,\, M_P(i, x)) \to (\forall i \in I,\, M_Q(i, x)).$$
2. **Nonemptiness-Guarded Witness Elimination**: Under $\exists i_0 \in I,\, i_0 =_I i_0$,
   $$\forall x \in U,\; (\forall i \in I,\, M_P(i, x)) \to (\exists i \in I,\, M_P(i, x)).$$
   This is the exact logical bridge allowing Separation from a witness member $P_{i_0}$ without any universal set.

## Honest Architectural Boundary
- Both theorems are **KernelChecked** and **fresh-process replayed** with zero production code modifications.
- Constructing the exact indexed intersection carrier $\bigcap_{i \in I} P_i$ without a pre-declared ambient $U$ (via Separation from $P_{i_0}$ given a nonemptiness witness $i_0 \in I$) is recorded as a SetTheory foundation capability (`GAP-PC006-001`).
