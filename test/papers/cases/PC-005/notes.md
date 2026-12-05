# PC-005 — Equivalence-Class Representative Independence & Uniqueness of Quotient Descent (Paulson 2006)

## Source
- **Author**: Lawrence C. Paulson
- **Title**: *Defining Functions on Equivalence Classes*
- **Venue**: *ACM Transactions on Computational Logic* (TOCL) 7(4), 658–675 (2006)
- **Identifiers**: DOI `10.1145/1183278.1183280`, `arXiv:1907.07591`
- **Section**: Sections 2–3 (Equivalence Relations, Congruent Functions, and Quotient Descent)

## Mathematical Goal
1. **Representative Independence**: For an equivalence relation $R$ on $A$,
   $$\forall x, y \in A,\; R(x,y) \to (\forall z \in A,\; R(z,x) \leftrightarrow R(z,y)).$$
2. **Uniqueness of Quotient Descent**: Given a surjective projection $\pi : A \to Q$ and two maps $g_1, g_2 : Q \to B$ both factoring $f : A \to B$ ($\forall x \in A,\; g_1(\pi(x)) =_B f(x)$ and $g_2(\pi(x)) =_B f(x)$),
   $$\forall q \in Q,\; g_1(q) =_B g_2(q).$$

## Honest Architectural Boundary
- Both theorems are **KernelChecked** and **fresh-process replayed** using existing SetSemantics production code (zero core modifications).
- Constructing the quotient carrier $Q = A/R$ and canonical projection $\pi : A \to A/R$ from $(A, R)$ alone requires a foundation-level quotient construction capability (SetTheory responsibility, recorded as `GAP-PC005-001`), not a SetSemantics kernel change.
