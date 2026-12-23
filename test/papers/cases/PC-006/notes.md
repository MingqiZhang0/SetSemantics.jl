# PC-006 — Nonemptiness-Guarded Indexed Family Intersection (Paulson 1993)

## Source
- **Author**: Lawrence C. Paulson
- **Title**: *Set Theory for Verification: I. From Foundations to Functions*
- **Venue**: *Journal of Automated Reasoning* 11(3), 353–389 (1993)
- **Identifiers**: DOI `10.1007/BF00881873`, `arXiv:cs/9311103`
- **Section**: Section 6.3 in `arXiv:cs/9311103` (General Intersection $\bigcap$ via Union–Separation; corrected from Campaign 4's "Section 3")

## Mathematical Goal (C5-0 Source-Fidelity Clarification)
Four distinct mathematical contracts for indexed/general intersection must not be conflated:
1. **Relative intersection over a pre-declared ambient $U$** (proved here as `SOURCE_IMPLICIT_RECONSTRUCTION`).
2. **Usual intersection of a nonempty family** ($I \neq \emptyset$).
3. **Paulson's Section 6.3 totalized Union–Separation intersection**: $\bigcap C = \{x \in \bigcup C : \forall Y \in C,\, x \in Y\}$, which explicitly sets $\bigcap \emptyset = \emptyset$.
4. **Unspecified-ambient global intersection of an empty family**: rejected (no universal set).

This case proves:
1. **Relative Indexed Intersection Monotonicity** over pre-declared $U$: if $\forall i \in I, \forall x \in U,\, M_P(i, x) \to M_Q(i, x)$, then $\forall x \in U,\; (\forall i \in I,\, M_P(i, x)) \to (\forall i \in I,\, M_Q(i, x))$.
2. **Nonemptiness-Guarded Witness Elimination**: under $\exists i_0 \in I,\, i_0 =_I i_0$, $\forall x \in U,\; (\forall i \in I,\, M_P(i, x)) \to (\exists i \in I,\, M_P(i, x))$.

## Honest Architectural Boundary & SetTheory Construction Route
- Both theorems are **KernelChecked** and **fresh-process replayed** with zero production code modifications.
- **Recommended SetTheory construction route (`GAP-PC006-001`)**:
  $$U_P := \bigcup_{i \in I} P_i, \qquad C_P := \{x \in U_P : \forall i \in I,\, x \in P_i\}.$$
  This reuses the F-axis exact union and Separation without introducing a universal set and without globally naming an arbitrary existential witness $i_0$. For nonempty $I$, $C_P$ agrees with the usual intersection; for $I = \emptyset$, $C_P = \emptyset$ matching Paulson Section 6.3.
