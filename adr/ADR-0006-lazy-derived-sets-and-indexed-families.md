# ADR-0006 — Lazy derived sets and indexed families

## Context

Images, preimages, and indexed families are mathematical constructions that
need not have finite storage or Julia collection interfaces. A generic image
membership query is existential and cannot be decided from target membership
alone. A preimage, by contrast, can often test actual-domain membership and
then evaluate its defining map.

## Decision

`ImageSet` and `PreimageSet` are nominal set descriptors. Construction requires
proposition-bound inclusion evidence for the input subset of the map domain or
target. Image membership is `Unknown` unless a future provider supplies sound
existential information. Preimage membership checks the actual domain, applies
the public map protocol, and checks membership in the requested target subset;
construction assumptions flow to definite membership results. A preimage is
included in the map's actual domain by its definition.

`IndexedFamily` stores an index context and a callable rule. `family_value`
checks index membership before evaluating that rule. Index contexts need not
be enumerable or integer-valued, and family values need not share a concrete
Julia type. Missing membership methods and internal provider errors propagate
as software errors rather than being converted to mathematical judgments.

None of these descriptors implement iteration, length, indexing, or
materialization. Independent constructions receive distinct nominal contexts.

## Consequences

The API represents images and preimages without promising enumeration,
decidable image membership, invertibility, or surjectivity. Indexed families
remain rule-valued mathematical objects rather than arrays or dictionaries.
No universal set of all mathematical objects is introduced.

## Rejected alternatives

Enumerating an image or index context by default; inferring image membership
from target membership; treating missing providers as `Unknown`; or imposing a
global codomain on heterogeneous families.
