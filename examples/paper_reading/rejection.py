"""Replay a real rejected interpretation through the current paper workflow."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from thinker.paper_entry import run_paper
from thinker.paper_analysis import sha
from thinker.store import read_graph

HERE = Path(__file__).resolve().parent/"overclaim"


class Replay:
    def __init__(self, calls):
        self.remaining = list(calls)
        self.mismatch = False

    def ask(self, purpose, prompt, schema, folder):
        call = self.remaining.pop(0)
        # Public skill guides retain the link labels. The full workspace also
        # has handbook links. Only the two byte-exact reviewed variants qualify.
        digest = sha256(prompt.encode()).hexdigest()
        if call["purpose"] != purpose or digest not in (call["request_sha256"], call["linked_guide_sha256"]):
            self.mismatch = True
            raise ValueError("The recorded prompt does not match this step")
        folder.mkdir(parents=True, exist_ok=False)
        (folder/"request.txt").write_text(prompt)
        (folder/"receipt.json").write_text(json.dumps(
            dict(backend="recorded", purpose=purpose, model=call["model"], revision=call["revision"],
                 recorded_request_sha256=call["request_sha256"], replay_request_sha256=digest), indent=2))
        return call["response"]


def run(out):
    data = json.loads((HERE/"proposals.json").read_text())
    if sha(HERE/"note.txt") != data["source_sha256"]:
        raise ValueError("Recorded review requires the unchanged note")
    replay = Replay(data["calls"])
    result = run_paper(HERE/"note.txt", out, replay)
    if replay.mismatch or replay.remaining or result["status"] != "blocked" or read_graph(out)["revision"] != 0:
        raise ValueError("Expected both proposals to be rejected after reviewing four recorded calls")
    print("Recorded Qwen review. The single case did not justify the general claim.")
    print("Both proposals rejected. Accepted steps", result["accepted_steps"])
    for call in data["calls"]:
        if call["purpose"] == "four-riders-review":
            for role, verdict in call["response"].items():
                if verdict["decision"] == "revise":
                    print(role, verdict["note"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    run(parser.parse_args().out)
