# Thinker examples

Start at the repository root with Python 3.12 on macOS or Linux. Run the first two commands to compare two ways of spending the same budget. The third lists every example.

```sh
python3 -B examples/run.py planned
python3 -B examples/run.py myopic
python3 -B examples/run.py
```

Each invocation prints a fresh directory under `runs/`. Open its `README.md` for links to results and logs. To choose a directory, pass `--out runs/my-first-study` with an unused path. Run an entire group by substituting its name for an example ID.

A command can finish successfully while a question stays open. **Partial** means that some work remains. **Blocked** in the review example means that the proposed interpretation failed the admission rules. An exception or nonzero process exit indicates an execution failure.

## Python

The 17 examples in this group use the standard library. The two language-model examples replay selected outputs from local Qwen runs on short notes written for this project. No network request or model load occurs in this group.

```sh
python3 -B examples/run.py python
```

| ID | Question or experiment | What to inspect |
|---|---|---|
| [planned](decision_mdp/study.py) | Which of eight integers is hidden? | Calibration followed by a read leaves one candidate, 5. |
| [myopic](decision_mdp/study.py) | What if we choose each action for its immediate benefit? | Reading two bits leaves 1 and 5 possible. Both strategies spent two actions. |
| [mdp](decision_mdp/verify.py) | Does the finite Markov decision process agree with independent enumeration? | Check the eight hidden values and the observed-failure run. |
| [evidence](paper_reading/evidence.py) | Does the reported result match the experiment? | Check Qwen's quoted paragraph against the note, then run both policies again. |
| [review](paper_reading/rejection.py) | Can one simulation support a claim covering every input? | Replay the original proposal, its review, a revision and a second review. The graph stays at revision zero. Inspect the log for the reasons. |
| [questions](question_information/replay.py) | What do power and clock tests reveal together? | Compare a renamed observation with an informative one. Look at the XOR cases. |
| [sum](sum_view/replay.py) | What information must survive an update? | Follow the accepted changes in the graph. |
| [atms](../scripts/run_atms_support.py) | Can real arithmetic support a float32 claim? | An explicit transfer rule and its assumptions determine support in an assumption-based truth maintenance system. |
| [alsomitra](alsomitra_support/study.py) | Which claims lose support when an assumption is withdrawn? | Check six cases, minimal supports and all single withdrawals. C1 stays unsupported. The mapping is authored. |
| [goals](goal_selection/study.py) | Do the supplied metrics identify a unique choice for phi4? | The planner finds a trade-off. The input is a numerical transcription from [Alsomitra](https://arxiv.org/abs/2505.00466v2). |
| [mobile](mobile_choice/study.py) | Which MobileNet fits a given budget? | Compare five policies over [Tables 6 and 7](https://arxiv.org/abs/1704.04861v1). Device latency remains unknown. |
| [circuit](circuit_diagnosis/study.py) | Which c17 fault explains the observed outputs? | Follow the surviving hypotheses after each simulated test. |
| [sensors](circuit_diagnosis/extension.py) | Would observing an internal wire help? | Inspect the candidate sensors and remaining hypotheses. |
| [joint](circuit_diagnosis/joint.py) | How should installation and probing share a budget? | Inspect the decisions and compare the direct module's joint and staged options. |
| [obligations](obligations/study.py) | What evidence is required to transfer a nonnegativity result? | Inspect satisfied and open prerequisites. |
| [growth](question_growth/study.py) | When should a missing prerequisite become a subquestion? | Follow the new question and its effect on the parent goal. |
| [cadence](eeg_review/cadence.py) | How do two declared cadence rates compare with 15 Hz? | Exact unit conversion alone cannot establish that EEG artifacts have been removed. |

The c17 simulations use the small public benchmark descriptions listed with [source URLs and checksums](circuit_diagnosis/sources/provenance.json). These are simulated circuit measurements. The article examples use declared numerical inputs or authored notes. The original publication texts and private research journals are excluded.

## Lean

Install Lean through elan and use the pinned Lean 4.37.0 toolchain. The core verification command builds the executables, checks the native examples and audits theorem dependencies. Run it once before this group and repeat it after changing a proof input.

```sh
python3 -B thinker-lean/scripts/verify.py
python3 -B examples/run.py lean
```

| ID | What to inspect |
|---|---|
| [bytes](interface_repair/study.py) | The collision at sums 0 and 256 rules out one observation. The carry bit restores the exact sum. |
| [bits](interface_repair/study.py) | A second collision defeats the first proposed repair. |
| [selection](obstruction_selection/study.py) | A sensor must meet tracking, noise and delay requirements simultaneously. |
| [shared](shared_research/study.py) | A shared planner searches a declared catalogue of operations for the same sensor problem. |
| [methods](method_contracts/study.py) | Check scheduling feasibility with a declared method contract and a Lean catalogue checker. |
| [step](step_value/study.py) | Compare the cost of observing with the loss from answering immediately. When models are missing, the question stays open. |
| [sequence](sequence_value/study.py) | Inspect how calibration can change the best second action. The independent scorer enumerates policies on finite cases. |
| [answers](answer_contracts/study.py) | Compare an exact answer, an unresolved diagnosis and a decision under uncertainty. |

Inspect [the formal definitions](../thinker-lean/ThinkerLean) and the generated audit in `thinker-lean/.build/verified/`. The proofs apply to the stated mathematical models. They do not certify Python, external files, model judgments or physical measurements.

## PPGraph

Run the Lean setup above first. This optional project uses [PPGraph and Mathlib at pinned revisions](../thinker-lean/probability/lakefile.lean). Allow network access and several GB of disk for a first dependency build.

```sh
python3 -B thinker-lean/probability/verify.py
python3 -B examples/run.py ppgraph
```

| ID | What to inspect |
|---|---|
| [probability](probability_bridge/study.py) | Compare expected time to finish with expected time to resolve the original question. The noisy example can finish while exact identification remains impossible. |
| [transfer](probability_transfer/study.py) | Compare the generated transition probabilities with independent path enumeration. Four deliberately incorrect models must be rejected by both the oracle and Lean. |

## Scientific computing

Use a separate Python 3.12 environment. The flow example runs offline. The neuron example reads a [public MAT recording](https://github.com/Herseninstituut/zetapy/tree/4c2a68bc15b01b8799173560f6c73dc081ddfc40) from Montijn and colleagues. The first download is explicit and checked against a pinned SHA-256 digest. You may supply your own copy with `--data /path/to/ExampleDataZetaTest.mat`.

```sh
python3.12 -m venv .build/science
.build/science/bin/python -m pip install numpy==2.0.2 scipy==1.13.1
.build/science/bin/python -B examples/run.py flow
python3 -B thinker-lean/scripts/verify.py
.build/science/bin/python -B examples/run.py neurons --fetch
```

After the PPGraph setup, run both cases with the optional policy proof.

```sh
.build/science/bin/python -B examples/run.py science --fetch --proof
```

| ID | What to inspect |
|---|---|
| [flow](markov_gradient_flow/study.py) | Exact identities for a finite Markov chain alongside numerical matrix exponential diagnostics. An absent historical workspace has no preservation baseline to check. |
| [neurons](neuroscience/study.py) | Compare spike counts and timing features for two neurons in the same recording. Inspect all tied policies, controls, later-trial errors and the optional Lean check. |

The neural study fits timing decoders on trials 1–384, selects using 385–576 and scores on 577–960. The original count-only reference uses the first 576 trials. The task is baseline versus stimulus epoch classification. This is a retrospective example on previously examined data. Neither a ZETA significance test nor a claim about other animals follows. The Lean check concerns the policy under its fitted probability model.

## Optional live Qwen inference

On an Apple Silicon Mac with Metal, install the pinned MLX environment. The following command downloads about 2.3 GB locally. Later runs can omit `--fetch`.

```sh
python3.12 -m venv .build/model-env
.build/model-env/bin/python -m pip install -r models/requirements.lock.txt
.build/model-env/bin/python -B -m examples.paper_reading.evidence --live --fetch --out runs/live-evidence
```

For an open-ended reading with the same local model, use the paper workflow below. It records model proposals and checks source references before updating the graph. Read `paper_result.json` and `PAPER_REPORT.md`. A successful process exit alone says nothing about admission. The model may reject its own interpretation. A review from the same model is not independent corroboration.

```sh
.build/model-env/bin/python -B -m thinker paper examples/paper_reading/note.txt \
  --backend mlx --local-model .build/models/qwen3-4b-instruct-2507-4bit \
  --citations spans --local-max-context 16384 --local-max-tokens 3072 \
  --out runs/live-reading
```

Use fresh output paths when repeating either command. The live mode uses the pinned base model. No private training data, adapters or weights are distributed.
