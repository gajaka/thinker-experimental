---
name: thinker-evaluate-step
description: Evaluate observations or bounded research sequences from an explicit finite loss model, costs and alternative probabilistic models. Use to judge which inquiry could improve an answer or open a useful next investigation; retain missing assumptions and research purpose.
---

# Evaluate a research step

Use the registered `evaluate` operation on a question. Read
the model contract before preparing an input.

Use `plan_sequence` for a version 2 problem with at most two observations.
Read the sequence contract. Preserve the goal and
each observation's research purpose: numerical loss is only one operational
measure of value, not the whole meaning of interestingness.

1. State the decision to be improved, possible worlds, available answers and
   the loss of each answer. Explain the source of the probabilities and why
   observation cost and decision loss use the same units. These are assumptions,
   not facts inferred from the presence of a numerical table.
2. Record alternative probabilistic models explicitly. Preserve missing model
   knowledge; an empty model list produces an inconclusive result. Do not invent
   a uniform prior or silently narrow the candidate experiments.
3. Run `scripts/evaluate.py --input INPUT.json --output OUTPUT.json` for the exact
   calculation. In an engine investigation use `thinker.step_value_research` so
   the shared planner, captured skill receipt and Four Riders review govern the
   graph update. The script alone does not update the graph.
4. Inspect all tied response policies and recommended experiments. The response
   policy is shared across models: the agent cannot know which model generated
   an observation. Randomized policies are outside this version's contract.
5. Retain inputs, output, runtime identity and scope. A computed recommendation
   is conditional evidence for a later action; it neither executes that action
   nor proves its scientific conclusion. Nonpositive one-step value does not
   justify stopping an investigation with useful multistep possibilities.

Use qualitative question-interest review when a decision loss or outcome model
cannot be justified. This skill supplies a scoped calculation to that review;
it does not replace the Four Riders or define universal interestingness.

Sequence execution uses `thinker.sequence_research` and the existing
`thinker-insight / experiment` operation, followed by
decide-under-uncertainty / `recommend`.
A registered observation
service supplies actual outcomes; only its accepted receipt may select a policy
branch. Preserve the entire common policy and its ex-ante scope. Do not silently
replace a continuation with a fresh conditional minimax optimum.
