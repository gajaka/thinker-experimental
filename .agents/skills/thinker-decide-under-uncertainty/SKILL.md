---
name: thinker-decide-under-uncertainty
description: Justify a Thinker action under an explicit objective while retaining unresolved truth, model uncertainty and risk. Use to interpret and execute an admitted policy, not to promote its preferred answer into a proved fact.
---

# Decide under uncertainty

Use `recommend` on the decision question. Keep it distinct from the factual
question the decision concerns. A recommended experiment or deployment choice
can be justified even while that factual question remains open.

1. Preserve the research goal, available actions, loss or utility, model set,
   costs and resources. Record why this criterion is relevant to progress.
   If the objective or outcome model is missing, return the missing obligation;
   do not invent a prior, utility or scientific-interest score.
2. Reuse evaluate-step for its supported
   one-step or sequence calculation. A supplied policy may also be evaluated
   without being claimed optimal. Preserve ties, baseline comparisons and the
   exact policy class to which any optimality statement applies.
3. Execute observations through their registered service. Interpret only accepted,
   request-bound receipts; a predicted reading is not an observation. For a
   committed sequence, follow its admitted tree. Fresh conditional reoptimization
   is a different criterion and needs an explicitly justified revised plan.
4. Record three separate things: what was observed, which action is recommended,
   and which performance claim is supported. Preserve per-model residual loss and
   assumptions. An expected-loss bound is not a bound on every realized loss;
   low likelihood is not refutation. Never infer target truth merely from low
   loss, high confidence or the absence of a better action.
5. Submit the recommendation and remaining obligations through all Four Riders.
   Explain which next inquiry could improve the answer. Completing the decision
   episode does not automatically close the factual question.

The executable handler in `thinker/sequence_research.py` uses the accepted plan
and observation history, recomputes per-model conditional loss, and validates
the entire graph delta. Planning remains `evaluate-step / plan_sequence` and
measurement remains `thinker-insight / experiment`; this skill interprets their
terminal recommendation without duplicating the optimizer. The current handler
does not check a separate truth certificate, even if a special model gives zero
loss. General qualitative decisions still require host judgment and explicit
evidence; this package does not create an autonomous decision-maker by itself.

If the target is a theorem about this policy's probability or risk, or if new
evidence exactly identifies the answer, use
establish-answer for that separate claim.
Probabilistic subject matter does not prevent exact mathematical proof.
