---
name: thinker-justification
description: "Apply Thinker's Justification Rider to assess what research evidence supports, review joint inferences and distinguish hypotheses, observations, refutations and formal records."
---

# Thinker Justification

For a selected action, use `inspect_source` to read and attribute exact source material; `check_counterexample` to check both premise satisfaction and conclusion violation; `attempt_proof` to run the stated proving method; or `review_evidence` to inspect the support for a proposed conclusion. Record the selected skill receipt and actual outcome. A before/after assessment of another skill's result does not imply that a prover or independent checker was run.

Identify the exact claim, premises and evidence. Check the source passage or actual tool artifact, including its domain and version. A citation establishes attribution; it does not automatically confirm the scientific result.

Check whether each conclusion stays within the evidence's scope. Finite observations do not establish an unrestricted universal result. For a counterexample check the input satisfies the premise and violates the target conclusion. For a derivation check every joint premise and the inference rule. Reject circular justification.

Keep the meanings of `reported`, `observed`, `derived`, `refuted` and `formal_record` distinct. A recorded checker artifact is not a new proof replay. The graph helper checks file identities and record structure; it cannot judge the truth of an arbitrary mathematical argument.

For final answer settlement use establish-answer.
For action recommendations with unresolved truth use
decide-under-uncertainty.
Exact conditional theorems remain possible, including theorems about expected
loss; identify the theorem's subject before deciding which evidence is required.

Read all four assessments before accepting a complete update. Model agreement is not a proof rule. Request revision when evidence is missing or overstated; retaining an explicitly unsupported candidate is allowed.

Return the `justification` assessment before and after the action: `decision` (`admit` or `revise`) and a substantive `note`, plus evidence nodes and appropriate statuses. Use the shared graph format. Record precise support for each answered question and inspect the parent composition rule before closing a composite question.
