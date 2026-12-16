---
name: thinker-check-universal
description: Inspect a model/property binding and checker applicability, then decide supported exact affine upper bounds on nonempty boxes. Preserve missing-method obligations for other models.
---

# Check universal property

Use `bind` after nonemptiness is established. Require a fixed model,
postcondition, arithmetic, coordinate list and hash of the exact region.
This binds declared structured objects; correspondence to external code or
natural-language intent remains a separate obligation.

Use `applicability` to inspect the available method. The current executable
checker supports affine functions over reals with rational coefficients and
an output upper bound on a closed rational box. Unsupported arithmetic,
model or property leaves a missing-method obligation; no generic certificate
file or successful sample score substitutes for a verifier.

Use `affine_bound` only with a supported binding. Compute the maximum at each
coefficient's sign-selected endpoint. If it exceeds the bound, return that
admissible violating point. Otherwise retain the maximum and the extremum
argument. This is an exact mathematical calculation, not a Lean proof or a
float32 execution guarantee. It does not verify neural networks from a paper.

The implemented binding, applicability and bound procedures are in
`thinker/goal_analysis.py`, checked by the shared Four Riders admission gate.
