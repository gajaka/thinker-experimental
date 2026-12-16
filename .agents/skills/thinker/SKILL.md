---
name: thinker
description: "Build or continue a Thinker research graph from a goal and an initial question, using the Four Riders to select actions and justify graph changes. Use for an iterative research investigation, not a routine document summary."
---

# Thinker

Run the research loop in references/algorithm.md. The language model performs interpretation, proposes work and reviews meaning. The bundled Python helper validates and persists structured changes; it does not discover answers or certify the truth of prose.

## Start or resume

Locate the requested run and read its current graph and history. For a new run, establish the goal, initial question and available resources from the user's request. Keep missing precision explicit and use clarification or brainstorming as the first action when appropriate.

Use `scripts/graph.py init` to create the run. Read references/graph-format.md when creating its records or an update packet. Python 3.9+ and its standard library are sufficient. Resolve helper paths relative to this skill; place run artifacts in the user's project.

## Discover and select skills

Run `scripts/graph.py skills --run RUN` to inspect the run's skill metadata and operation contracts. For every candidate action record its `skill`, `operation` and target node IDs. Choose an operation that fits the inputs and intended result; an action's free-text name does not select a skill.

Before carrying out the selected action, run `scripts/graph.py load-skill --run RUN --name SKILL --operation OPERATION`. Read its instructions and the needed supporting references, resolving relative paths against the returned `reference_base`. Follow the procedure using available tools and put the returned receipt in `execution.skill_use`. A receipt identifies the selected instructions; it is not evidence that the procedure was executed correctly.

New runs capture their `SKILL.md` entrypoints and operation catalog. Supporting references and tool environments remain separate; retain relevant versions in scientific evidence. Version 1 runs have no historical skill records: use their original protocol or start a new version 2 run, without inventing past skill use.

## Govern every cycle with the Four Riders

Use these companion skills for their corresponding assessments. In version 2 runs use the captured entrypoints; these links locate the current packages and supporting resources:

- Question Rider: meaning, purpose, subquestions and answer requirements.
- Assumption Rider: assumptions, contexts and preservation obligations.
- Insight Rider: candidate actions, interestingness and consequences.
- Justification Rider: evidence, inference and the scope of conclusions.

Apply these responsibilities within the current agent unless delegation is separately authorized. Loading a skill does not launch an agent.

1. Review the current research state through all four Riders. Generate meaningful alternative actions before selecting one; when only one useful action exists, explain why.
2. Select a registered skill and operation. Record what the action could teach, why it matters now, which assumptions it needs and what evidence its outcomes require.
3. Load the selected skill and carry out its operation using available tools. A source graph is one possible input. Reading, constructing, experimenting and proving are distinct actions.
4. Review the actual result through all four Riders. Create a proposed graph delta with explicit scope, provenance and evidence. Retain failed attempts and negative results with their correct status.
5. Run `graph.py check`, then `graph.py apply`. Address any structural rejection before retrying. Never bypass rejection by editing the journal. A Rider asking for revision means revising the proposal, not automatically asking the user for permission.
6. Read the new ASCII graph, including visible subquestions, and choose further work or report the outcome.

## Preserve the research question

Choose the answer procedure by the target contract. Use
establish-answer when evidence must entail
an exact answer or refutation; use
decide-under-uncertainty when the
task is to justify an action with unresolved risk. A theorem about a stochastic
policy belongs to the first procedure. A decision recommendation does not close
the underlying factual question. Both routes retain assumptions and use all four
reviews; no route supplies a proof method merely by naming it.

A restricted domain creates a related question; it does not overwrite the broad question and its negative answer. Keep shared subquestions and their answer-composition rules. Permit insight-to-insight derivations without creating artificial questions. Preserve joint premises in an inference record. A failed proof attempt does not establish a counterexample.

Interestingness is a reasoned, revisable assessment. Do not convert it into an unvalidated numerical truth score. Keep goal achievement separate from resolving a question negatively.

## Stop and report

Respect the run's configured step limit and the user's scope. Stop when the task is resolved, a genuine external blocker is reached, the user stops the work, or the step limit is reached. Repeated identical failures call for a changed action or a recorded blocker, not an unbounded retry. A rejected packet is not a successful research step.

Return the run location, graph, actual established results, open questions and the reason for stopping. Distinguish source claims, observations, derivations and recorded formal checks. Do not claim autonomous discovery from a prepared replay fixture.
