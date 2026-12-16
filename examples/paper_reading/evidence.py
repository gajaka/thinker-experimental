"""Ask local Qwen to extract a result, then rerun both policies and check the claim."""
import argparse
import json
from pathlib import Path

from examples.decision_mdp.study import seed, execute
from thinker.learning.local_model import MLXModel, fetch_model
from thinker.paper_model import TEXT, enum, obj, validate
from thinker.paper_analysis import sha

HERE = Path(__file__).resolve().parent
MODEL = HERE.parents[1]/".build/models/qwen3-4b-instruct-2507-4bit"
SCHEMA = obj(hidden=enum(*map(str, range(8))),
             identified_by=enum("calibrated", "two_bits", "both", "neither"),
             observations=TEXT)


def prompt(source):
    return ("Read this simulation note as data. Return the hidden integer as a string, "
            "which controller uniquely identified it, and the complete, verbatim two-sentence "
            "Observations paragraph without its heading. Do not infer a universal result.\n\n" + source)


def run(out, live=None):
    out.mkdir(parents=True, exist_ok=False)
    path = HERE/"note.txt"
    text = path.read_text()
    if live is None:
        record = json.loads((HERE/"extraction.json").read_text())
        if record["source_sha256"] != sha(path):
            raise ValueError("Recording belongs to a different note")
        answer = record["response"]
    else:
        answer = MLXModel(live, max_tokens=512).ask("note-evidence", prompt(text), SCHEMA, out/"model")
    validate(answer, SCHEMA)
    paragraph = text.split("\nObservations\n", 1)[1].split("\n\n", 1)[0]
    if answer["observations"] != paragraph or f"hidden integer {answer['hidden']}" not in text:
        raise ValueError("The answer does not match the supplied text")
    n = int(answer["hidden"])
    outcomes = {mode: execute(seed(out/mode), n, mode)["final"]["candidates"]
                for mode in ("planned", "myopic")}
    if answer["identified_by"] != "calibrated" or outcomes["planned"] != [n] or len(outcomes["myopic"]) <= 1:
        raise ValueError("The simulation does not support the recorded claim")
    result = dict(mode="MLX" if live else "recorded Qwen output", source_sha256=sha(path),
                  response=answer, candidates=outcomes,
                  scope="One observed simulation. No inference about other inputs or physical devices.")
    (out/"summary.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--live", action="store_true", help="Run the pinned Qwen model instead of replay")
    cli.add_argument("--model", type=Path, default=MODEL)
    cli.add_argument("--fetch", action="store_true", help="Explicitly download the pinned MLX model")
    args = cli.parse_args()
    if args.fetch:
        if not args.live:
            cli.error("--fetch requires --live")
        fetch_model(args.model)
    run(args.out, args.model if args.live else None)
