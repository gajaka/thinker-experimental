# Two observation research contract

The product goal is to find research directions and answers whose consequences
justify further investigation. A sequence calculation supports that goal by
showing how one observation can make another inquiry useful. It does not invent
the candidate directions or reduce scientific relevance to a single loss table.

## Input and policy

Version 2 extends the fields in `model.md` with:

- `horizon`: 1 or 2 observations; answering can occur earlier.
- `budget`: nonnegative exact rational, enforced on every branch.
- `observation_semantics`: `independent_given_world_and_fixed_model`.
- `research`: `goal`, `target_question`, and `purposes` mapping every experiment
  ID to its research purpose.

Other fields retain version 1 meanings, except `version: 2`. Every experiment
can be used at most once on a path. Outcomes are conditionally independent
given the fixed world and fixed model. Correlated, drifting or history-dependent
devices require a different model contract. The exact reference refuses problems
with more than 20,000 policy trees, before materializing them.

A common deterministic tree maps observed histories to observations or answers.
For every possible model, evaluate the WHOLE tree's expected terminal loss plus
all executed observation costs. Minimize the maximum of those model totals.
Never minimize each branch separately or switch worst-case models between branches.
Retain every optimal policy and root alternative. A canonical representative
is used for execution when tied; that choice has no scientific superiority.

## Execution and learning

`plan_sequence` produces a policy. `thinker-insight / experiment` invokes a
registered observation callback. Review checks the request-bound receipt, updates
the accepted history and follows the committed tree.
`thinker-decide-under-uncertainty / recommend` records the final
conditional decision and remaining uncertainty. The graph also records what the
observation changed and which next inquiry it motivates. Completing this episode
does not prove the answer to the underlying research question.

For each model m and history h:

```text
mass_m(w,h) = prior_m(w) * product of likelihoods of the observations
P_m(h)     = sum_w mass_m(w,h)
posterior_m(w|h) = mass_m(w,h) / P_m(h), when P_m(h) > 0.
```

Only a model with P_m(h)=0 is excluded. A rare outcome is not a refutation.
No prior over models is supplied or invented. History likelihoods are not
posterior probabilities that the models themselves are true. If every model
assigns zero probability, retain the failure and a model-mismatch obligation.

Optimality is EX ANTE, for the original complete policy. With this model-set
criterion, conditionally reoptimizing after every observation can change the
objective and lose the original guarantee. The current workflow follows the
admitted tree, displaying all model-specific posteriors. A revised objective
or model requires a separately justified plan and new version.

## Testing and interpretation

The authored controls in `examples/sequence_value` ask which of two inexpensive
methods is reliable. Calibration observations on a known control can select the
next method. Compare against repeated one-step choice with the same loss, costs,
budget and available experiments. Include uninformative, expensive, known-method,
tight-budget and perfect-calibration cases; preserve ties and negative results.
The independent verifier enumerates complete outcome tapes, rather than reusing
the production risk-vector recursion. Finite simulated observations are real
executions of the callback workflow, not real-world instrument measurements.

An uninformative random observation can sometimes help a deterministic minimax
policy by supplying randomness. Do not assert that lack of information always
means zero value; inspect the actual policy class and costs.
