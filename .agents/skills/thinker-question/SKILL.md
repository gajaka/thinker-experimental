---
name: thinker-question
description: "Route research-question work to the appropriate Thinker question skill and review its meaning, purpose and answer requirements throughout a research cycle."
---

# Thinker Question

Read the active goal, context and relevant questions. Establish what is being asked and why its answer could matter. Keep unknown definitions visible. Brainstorming may produce candidates before their meaning is fully specified.

## Choose a specialist

Use the current question state to select the needed procedure. Read only that specialist and the references relevant to the action; the family is not a fixed sequential pipeline.

| Need | Skill |
|---|---|
| Understand functions, generate candidates or open a question from an insight | Explore |
| Check whether the inquiry is well formed, clarify meaning or compare identities | Frame |
| Build shared subquestions, compose answers or specify directed answer transfer | Structure |
| Assess interestingness or revisit relevance | Interest |
| Change work state, identify a challenge or examine preservation obligations | Lifecycle |
| Define operations on questions or examine a proposed graph reduction | Algebra |

The concept map preserves all 21 areas from the project discussion, including provisional terms. Use question records for concrete inputs, outputs and graph encoding. Skills are procedures for the current agent; choosing one does not authorize or launch a subagent.

New runs include these specialists in the operation catalog. Record the skill actually leading the action. Existing runs keep their captured catalogs; their original operations remain usable. Do not append invented specialist calls to past events.

## Original operations

These remain available for compatibility and compact actions. Use the specialist for substantial work on the corresponding topic.

| Operation | Procedure and expected result |
|---|---|
| `brainstorm` | Inspect goals and known system functions. Generate distinct question candidates, each with a purpose and possible insight. Keep uncertain meaning explicit; do not force immediate selection. |
| `clarify` | Identify missing objects, domains, quantifiers and answer criteria. Propose a precise related question, explaining which interpretation was chosen and what remains unresolved. |
| `decompose` | Identify separate obligations and reusable subquestions. State how their answers combine; record shared children once. |
| `compare` | Compare contexts and answer requirements. Distinguish paraphrase, restriction and a proposed implication between answers. Treat answer transfer as an obligation until justified. |
| `reassess` | Revisit a question after new evidence or changed goals. Explain whether its priority, work status or answer assessment changes, and when it should be revisited. |

When executing one of these operations, return the proposed graph changes and a factual execution summary using the selected skill receipt. When reviewing another skill's result, supply the Question Rider assessment without claiming to have executed a second operation. Resolve missing information from context or available sources; ask the user only when needed.

Check the target, domain, assumptions, quantifiers, answer form and acceptance criterion. Distinguish a paraphrase from a change of scope. Create a new question linked by `refines` or `restricts` when the substantive problem changes.

Keep the actual answer form in `answer_contract`; a request for a construction or explanation is not inherently a yes/no question. Version 2 permits `answered` for a fulfilled nonbinary contract, with supported answer references. Review the contract itself before closing the inquiry; a status label is not proof that its requirements were met.

Make subquestions explicit. Retain shared children and specify whether the parent requires all children, an alternative route, or a custom composition argument. A child answered negatively can be useful; its effect on the parent depends on that argument.

Inspect dependencies, possible duplicate questions and lifecycle. Similar wording is a duplicate candidate, not a proof of equivalence. Relevance can change without changing meaning. An insight-derived action may serve the goal directly without introducing a question.

Return the `question` assessment before and after the action: `decision` (`admit` or `revise`) and a substantive `note`, plus any proposed question records and relationships. For packet fields use the shared graph format. State explicitly which question changed, what counts as an answer and how subquestions contribute. Request revision if the proposed result silently answers a different question.
