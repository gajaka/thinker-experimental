---
name: thinker-question-structure
description: "Build shared subquestions, compose their answers and specify directed answer-transfer obligations between questions. Use for composite inquiries and dependencies that need more than a loose graph edge."
---

# Structure questions

Read the parent question, its acceptance criterion and candidate child questions. Use question records for the output and graph encoding.

## Operations

- `decompose`: identify which distinctions or obligations can be investigated separately. Reuse an existing child only when its context and answer requirements match. For each child explain its role in resolving the parent. Record a composition rule, including the effect of negative, partial and conditional answers.
- `compose`: inspect actual child answers, contexts, assumptions and artifacts. Explain the inference or construction that provides the parent answer. Keep the parent open or partial if an obligation remains. One negative child can decide some conjunctive parents; it may only eliminate one route for other parents.
- `answer_transfer`: specify source and destination questions, the direction of transfer, the answer transformation, its preconditions and the obligation that the transformed answer satisfies the destination contract. A scheduling dependency is not such a transformation. Record an unproved proposal as a construction or candidate claim; route mathematical justification to the Justification Rider.

## Return

When finite answer maps are available, use the information procedure
to inspect joint questions as well as their children. The XOR example shows that
children with no immediate goal narrowing can jointly determine the goal. This
is information composition; closing the research question still requires its
actual answer contract and evidence.

Return shared child IDs and their roles, the composition argument, unresolved obligations and any supported parent answer. For transfer, return the explicit mapping and its status. Use the selected skill receipt and the four assessments.

The helper's `all`/`any` modes count resolved obligations; they are not a Boolean theorem prover. Use `custom` with a precise rule for short-circuit or conditional resolution. A parent needs its own supported answer artifact even when a child is decisive. Do not convert a question node into a proposition premise: use the actual claims answering it.

Preserve shared identities. A tree display may repeat a reference, but should not clone the underlying question or lose a second parent.
