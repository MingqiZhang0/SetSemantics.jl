# ADR-0012 — Conservative definitions and research propositions

## Status

Accepted for Phase D4-B.

## Decision

Generic transparent definitions introduce only `ObjectKind` symbols. Their
right hand sides must be portable, closed, and free of parameters. They may
refer only to previously admitted ordinary objects or definitions. No kernel
unfolding rule is added. The canonical body is stored for inspection.

An axiom is a closed portable proposition admitted as `Assumed`. A conjecture
has the same statement requirements but is `Unverified`. These classifications
are recorded in their admission artifacts. Neither declaration is proof
evidence merely because it appears in a theory.

The package collects every symbol ID from canonical IR, checks its kind and
category, resolves it in the exact parent ancestry, and stores the resulting
intrinsic `DeclarationRef` values. Declaration identity includes these refs
and the canonical content digest. Display names and parent history do not
enter intrinsic identity. Admission artifacts bind the declaration reference
to the exact parent theory.

Set, map, and relation definitions are rejected here because their mathematical
obligations require specialized admission. This avoids a generic definition
path that could create an unverified set context or map.
