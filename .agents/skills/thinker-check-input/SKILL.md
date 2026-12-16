---
name: thinker-check-input
description: Bind structured research inputs to their captured sources before executing dependent checks. Use for source identity and transcription checks, not automatic interpretation of prose.
---

# Check input

Use `bind` to verify input identity with the registered source validator. Retain
the exact request, provenance and the boundary of the host's interpretation.
For reported data, check source spans and numeric transcription where supported.
For authored controls, identify their assumptions explicitly; do not attribute
them to a paper. A source receipt is a control record, not proof of the study's
scientific conclusion. A mismatch stops dependent checks without repairing the
source silently.

The executable handler is `GoalAnalysisAdapter` in `thinker/goal_analysis.py`.
It rechecks provenance at each operation and uses the existing Four Riders gate.
