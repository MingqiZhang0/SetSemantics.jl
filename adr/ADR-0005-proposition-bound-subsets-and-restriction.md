# ADR-0005 — Proposition-bound subset inclusion and restriction

## Context

The foundation records evidence per proposition. A bare positive `Judgment`
does not identify which subset claim it supports, so accepting it directly as
the domain evidence of arbitrary partial maps would permit accidental reuse.

## Decision

`subseteq(A, B)` is a judgment-returning protocol. Its generic implementation
establishes only reflexivity when `same_context(A, B)` is accepted; third-party
providers may add mathematically justified rules through ordinary multiple
dispatch. Context similarity and failed context identity do not refute
subsethood.

`SubsetInclusion` stores both endpoint contexts and accepted positive
evidence. Consumers check both endpoints with `same_context`. `subset_inclusion`
uses the provider result, while `assume_subset` makes assumption dependence
explicit. Inclusion transitivity requires accepted identity of its intermediate
contexts and preserves assumption dependence.

`PartialMap` stores a `SubsetInclusion` for its actual domain in its ambient
source. `domain_inclusion` exposes that contract for total, partial, and
composite maps. `restrict(f, D, inclusion)` requires `D ⊆ domain(f)`, derives
`D ⊆ source(f)` by transitivity, preserves source and target, and replaces only
the actual domain.

## Consequences

The inclusion witness is not a set-equality claim or an enumerable embedding.
The generic subset query is intentionally incomplete. Restriction preserves
the foundation distinction between ambient source and actual applicability.
Foreign map types may opt into operations needing domain inclusion by
implementing `domain_inclusion`.

## Rejected alternatives

Reusing unbound judgments across unrelated endpoint pairs; inferring subsethood
from Julia type, descriptor, or equality; treating unknown subsethood as an
assumption; or changing a restricted map's ambient source to `D`.

When a consumer accepts an inclusion over same-context aliases of its actual
endpoints, it rebinds the stored witness to the consumer endpoints. Any
assumption needed to identify the supplied endpoints propagates to the rebound
inclusion evidence.
