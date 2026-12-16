---
name: thinker-compare-options
description: Compute a Pareto frontier of exact reported metrics and apply an explicit selection policy while preserving unresolved ties.
---

# Compare options

Use `pareto` on complete numeric rows with declared minimize/maximize directions.
A row dominates another only if it is no worse in every metric and better in
at least one. Preserve equal and incomparable options. Missing rows or metrics
leave the comparison unresolved.

Use `select` with the computed frontier. A supplied policy may impose monotone
acceptance thresholds and a lexicographic priority over the declared metrics.
Retain the policy as an assumption. Without a policy, a unique frontier member
can be selected; multiple members require a decision criterion. Identifiers,
row order or rounded display names must never break a metric tie.

A selection is conditional on the reported values and policy. It is not a
universal model guarantee, significance test or learned interest score.
Executable procedures: `metric_frontier` and `choose_options`, used by
`thinker/goal_analysis.py` through the Four Riders engine.
