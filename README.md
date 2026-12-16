# Thinker | Experimental interface repair

> **Can we build a research engine that systematically distinguishes assumptions, conjectures, counterexamples and formally verified knowledge?**

## The Four Riders

1. **What exactly is the question?**
2. **What is assumed?**
3. **Which step brings a new insight?**
4. **What has actually been proved?**

Thinker began with these four questions. We return to them whenever a
result changes the direction of an investigation. A counterexample can
settle one question and open the next.

[**Open the interactive graph**](https://gajaka.github.io/thinker-experimental/) · [How it works](#how-the-engine-applies-the-questions) · [Run the examples](#run-the-two-examples)

Can you reconstruct the sum of two unsigned bytes if an interface returns only
the low byte? Try `0 + 0` and `255 + 1`. Both return `0`, although their exact
sums differ. A decoder with only that observation must give a wrong answer
for at least one of them.

This small research program keeps the original question fixed, records the
counterexample and looks for a sufficient extension of the interface.
Python coordinates the study. A compiled Lean 4 program checks candidate views.
The example runs locally and needs no model, API key, paper or external dataset.

## How the engine applies the questions

**Every engine action needs four reviews before execution and four more
before its result can enter the journal.** The same four roles review the final claim
of completion.

| Rider | Rule | What happens in the byte example |
| --- | --- | --- |
| **1 · Question** | State the exact question and what counts as an answer. | Recover the full sum for every pair of unsigned bytes. Returning the low byte changes the question. |
| **2 · Assumptions** | Check the domain and the premises an action relies on. | Both inputs range from 0 to 255. The 511-row check works because every observed feature depends only on the sum. |
| **3 · Insight** | Explain what a step can teach and what its result changes. | The collision between 0 and 256 rules out the low byte alone. The independent range check survives. |
| **4 · Justification** | Match each claim to evidence strong enough to support it. | One collision refutes a view. Separating that pair only earns a new check. The repaired view must work on all 511 sums. |

```text
       Proposed action
              |
       Four Riders review  ------ revise ----> Return feedback
              | all admit
              v
        Execute the action
              |
       Four Riders review  ------ revise ----> Keep result out of journal
              | all admit
              v
       Validate the update ------ invalid ---> Keep the old revision
              |
              v
       Append the evidence -----> Reassess the original question
```

**Why can all four reviews say `admit` when a claim is refuted?**
Try `0 + 0` and `255 + 1`. Both have low byte 0. The counterexample is
valid evidence, so Thinker records it and keeps the original goal open.
Adding the carry bit gives a candidate. After checking the full domain,
the planner can combine the verified decoder with the retained bound.

Select **Replay** to start at the authored setup, or choose a node and
open any Rider to see the recorded decisions. Arrows show how evidence
supports or motivates later work. Numbers follow journal order. In **Two
bits**, compare steps 4 and 5 to see why a promising repair can fail.

The graph replays two recorded runs. For offline use, open `GRAPH.html` in a browser after extracting the package. Its captions explain the
recorded evidence. One Python reviewer applies all four rules to each engine action. The browser reads the saved trace without executing Lean.

## Run the two examples

Use Python 3.10 or newer and Lean 4.37.0 with Lake on macOS or Linux. The
engine uses POSIX file locks. Install the pinned toolchain with `elan` if it
is missing. The Lean code uses only the bundled libraries. Run these commands
from the extracted directory, including its hidden `.agents` folder.

```sh
(cd thinker-lean && lake build thinker_repair)
python3 -B examples/interface_repair/study.py --out runs/bytes
python3 -B examples/interface_repair/study.py --case second-obstruction --out runs/bits
python3 -B .agents/skills/thinker/scripts/graph.py validate --run runs/bytes
python3 -B .agents/skills/thinker/scripts/graph.py show --run runs/bytes
```

Use a new output directory for each new study. The first run should return
`complete` and `answered_yes` for the goal. In `runs/bytes/coordination.json`,
look for the witness `["0", "256"]`, the rejected columns `[0]` and the
successful columns `[0, 3]`. The column numbers refer to low byte, parity,
a duplicate low byte and carry, in that order. The second study needs two
distinct counterexamples. Passing the first witness check still leaves a
candidate open until every row has been checked.

## Follow the reasoning

The [engine](thinker/engine.py) records the four assessments.
[ResearchReviewer](thinker/research.py) checks the selected plan and the
effects of its result. A failed tool call leaves the claim unresolved.

- `journal.json` records accepted changes to the questions and evidence.
- `engine.json` records the planner's choices and execution events.
- `artifacts/engine/` contains the checker inputs, responses and support.
- `coordination.json` summarizes the original and revised interfaces.

## Check the result

```sh
python3 -B -m unittest discover -s tests
python3 -B scripts/build_repair_graph.py --check
python3 -B thinker-lean/scripts/check_repair.py --out runs/check-repair.json
```

The graph check reruns both authored studies in temporary directories.
It compares the accepted actions and reviews against the embedded trace.
Run `python3 -B scripts/build_repair_graph.py` to refresh that trace after
reviewing any changes to the examples.

The [integration tests](tests/test_interface_repair.py) independently enumerate
all 65,536 byte pairs. The separate [support tests](tests/test_atms.py)
exercise assumption withdrawal and conditional support. The native checker
also has an independent Python comparison over generated inputs.

In [InterfaceRepair.lean](thinker-lean/ThinkerLean/InterfaceRepair.lean),
`no_decoder` explains the obstruction and `sufficient_correct` connects the
executable check to equal views implying equal targets. `byte_sum_reachable`
and `byte_recombine` justify the compressed domain and reconstruction formula.
The proof scope covers the stated Lean model. The Python planner, JSON
translation and file system remain outside that proof.

This is a source-only selection from Thinker. It includes the seven skill
descriptions used in this study, with handbook links rendered as text. The
full research archive, original runs, model experiments and optional
PPGraph dependencies are excluded. The example demonstrates bounded repair.
It establishes no comparative advantage over other approaches.

## License

The experimental program is distributed under the [MIT License](LICENSE).
