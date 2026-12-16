---
name: thinker-record-observation
description: Record a sourced observation under an explicit finite deterministic model and recompute the surviving possibilities. Use when an external reading is supplied; do not treat its admission as proof that a physical measurement is true.
---

# Record an observation

Use `record` on the question whose model, context and assumptions authorize the
probe. Keep the source and observation identity with the reported value.

1. Bind the exact model, available probe, question and current revision. A
   fabricated reading, unavailable probe or silently changed model is not an
   observation of the declared experiment.
2. Retain exactly the worlds consistent with **all** accepted readings. Reject
   a reading that leaves none; report a conflict with this model and history.
   Never repair that conflict by silently removing an earlier reading.
3. Invalidate cached analyses of the old surviving domain. Preserve their
   historical scope and evidence. Accepting a report does not prove its source
   reliable, its value truthful, or the model exhaustive of the real system.
4. Apply both Four Riders reviews. Their notes are supplied assessments; a
   passing flag is not a semantic proof. A new answer requires the separate
   `thinker-establish-answer / establish` operation and its answer contract.

The native finite handler is `NativeObservation.recordObservation` in
`thinker-lean/ThinkerLean/NativeObservation.lean`. It requires nonempty source,
value and ID, a declared available probe, no repeated ID/probe and nonempty
survivors. It does not operate measurement hardware, handle noise, revise
assumptions or parse arbitrary scientific claims. Repeated/noisy measurements
need a different model and handler; do not route them through this one.

See `thinker-lean/native_research/README.md` for the native protocol and commands.
