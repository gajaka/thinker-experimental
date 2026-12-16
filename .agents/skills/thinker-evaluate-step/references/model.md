# Finite one-step decision model

The model has worlds `w`, terminal answers `a`, observations `z`, experiments
`q` and a nonempty finite collection of possible probabilistic models `m`.
Each model supplies a prior and an observation likelihood. The loss is
nonnegative; costs use the same declared units. Inputs are explicit assumptions.

The current deterministic decision's worst-case expected loss is

```text
B = min_a max_m sum_w prior_m(w) * loss(a,w).
```

For experiment q, enumerate every deterministic policy d from its outcomes to
answers, then compute

```text
R(q) = min_d max_m [cost(q) +
                   sum_w,z prior_m(w) * likelihood_m(z|w,q) * loss(d(z),w)].
V(q) = B - R(q).
```

The same d applies to every model. The maximum is outside the whole expectation:
do not switch adversarial model between observation branches. All minimizers
are retained, including policies that differ only at impossible outcomes.
Only experiments attaining the largest strictly positive V are recommended.
If none have positive V, report that limited fact, not global research completion.

A constant policy can ignore the observation. Hence R(q) <= B + cost(q),
so V(q) >= -cost(q). With zero cost, V(q) >= 0. This argument is mathematical
background; the Lean file proves conditional value-bound rules, not this entire
probabilistic evaluator. Improving expected risk need not improve risk after
every particular observation. Randomized policies may improve a minimax result;
this version explicitly compares only deterministic policies.

## JSON version 1

Required top-level fields (no extras):

- `version: 1`, `horizon: 1`, `question: string`, `loss_unit: string`.
- `assumptions: [string, ...]`: source/coverage of models, meanings and cost units.
- `worlds: [id, ...]`, `answers: [id, ...]`: unique nonempty names.
- `loss: {answer: {world: rational}}`: complete nonnegative table.
- `experiments: [{id, cost, outcomes: [id, ...]}, ...]`.
- `models: [{id, prior: {world: rational}, likelihood:
  {experiment: {world: {outcome: rational}}}}, ...]`.

Rationals are integers or strings such as `"3/5"` or `"0.1"`, never JSON floats
or booleans. Every prior and likelihood row sums exactly to one. Zero-probability
worlds still require a complete likelihood row. Empty models yield `incomplete`;
malformed models are errors. Unknown fields and horizons are rejected.

Bounds: at most 8 worlds, 4 answers, 8 experiments, 4 outcomes per experiment and
8 models; at most 4096 model/policy evaluations. Numerators and denominators
have at most 128 bits. Bounds limit the exact reference calculation; they do
not define the domain of Thinker as a whole.

Worked inputs: `examples/step_value/cases.py` at the project root. The reusable
implementation lives in `thinker/step_value.py`; the skill script is only a CLI.
`thinker/step_value_research.py` registers the computation with the existing
research engine. Input source semantics and model coverage remain review duties.

## Prior work and research boundary

Value of computation and decision-theoretic metareasoning are established ideas:
[Hay et al., Selecting Computations: Theory and Applications (2012)](https://proceedings.mlr.press/r10/hay12a.html).
Model uncertainty is studied in robust decision-making; multistep extensions
require care about which uncertainty assumptions justify dynamic programming.
This implementation is a one-step finite minimax reference, not a new theorem
about universal interestingness or a robust Bellman algorithm.
