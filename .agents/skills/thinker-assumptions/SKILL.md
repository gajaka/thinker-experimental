---
name: thinker-assumptions
description: "Apply Thinker's Assumption Rider to check research contexts, conditional premises, scope changes, invariants and the applicability of dependent results."
---

# Thinker Assumptions

For a selected action, use `inspect_context` to make the model and missing premises explicit; `check_dependencies` to trace which results depend on a contested premise; or `inspect_preservation` to specify what must survive which operations. Return the corresponding graph delta and execution summary with the selected skill receipt. These procedures also inform the Assumption Rider's review of actions led by other skills; a review alone is not a separate execution.

Read the action's inputs and proposed conclusion. List the model, domain, assumptions, arithmetic and artifact versions that matter. Distinguish adopted assumptions, candidate hypotheses and supported claims.

Check whether premises belong to compatible contexts. A cross-context inference requires an explicit bridge and its justification. Identify consistency or nonvacuity obligations when they affect the conclusion; an unknown consistency result stays unknown.

For a changed assumption, preserve the original context and conditional results, then identify which questions or conclusions need reassessment. Refine by adding a new context or question rather than editing old semantic content.

Name each preservation obligation and its permitted transitions. Keep invariants of the studied system distinct from requirements on research records. Treat `contra-invariant` as a working role requiring an explicit target and witness, not as a general-purpose logical negation.

Return the `assumptions` assessment before and after the action: `decision` (`admit` or `revise`) and a substantive `note`, plus contexts, assumptions and dependency changes. Use the shared graph format. An admitted conditional result must retain its conditions.
