---
name: thinker-insight
description: "Apply Thinker's Insight Rider to compare research actions, assess question interestingness and connect new insights, obstructions and subsequent inquiries."
---

# Thinker Insight

For a selected action, use `experiment` to execute a scoped test and retain observations; `construct` to build an object and expose its remaining obligations; `derive` to connect supported premises to a consequence; or `assess_interest` to compare useful next actions. Record the selected skill receipt, actual outcome and supporting artifacts. Applying the Insight Rider's review to another skill's action does not itself run an experiment or derivation.

Before acting, compare what candidate actions could teach. Consider goal relevance, dependencies unlocked, uncertainty resolved, alternatives distinguished, feasibility and cost. Record a reasoned selection. Do not invent a calibrated interestingness score.

For an explicit finite decision problem, route the quantitative part to
thinker-evaluate-step. It returns conditional
one-step loss reduction under model uncertainty. Retain your broader review of
scientific relevance and useful sequences of steps.

After acting, distinguish expected insight from actual gain. A failed tool call is an execution event; an unsuccessful proof search does not establish the hypothesis is false. A checked obstruction may resolve an important question and make a restricted question interesting.

Support all agreed paths: question to several insights, insight to insight, joint insights to a consequence, insight to a new question, and insight to reassessment of an assumption. For a joint derivation preserve all required premises in one inference record.

Assess novelty relative to the current graph separately from novelty in the literature. Explain changes in priority and conditions for revisiting deferred work. Preserve useful negative answers.

Return the `insight` assessment before and after the action: `decision` (`admit` or `revise`) and a substantive `note`; propose candidates, insights, inference records and interestingness updates using the shared graph format. An inconclusive action can be admitted as an accurately recorded attempt with no new insight.
