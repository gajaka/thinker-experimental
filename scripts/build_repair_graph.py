"""Run both authored studies, replay their journals and embed a portable trace."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from examples.interface_repair.study import build_engine, byte_addition, second_obstruction, seed
from thinker.interface_repair import InterfaceRepairAdapter, decoder, validate_native
from thinker.store import graph, read_graph

PAGE = ROOT / "experimental/GRAPH.html"
if not PAGE.exists():
    PAGE = ROOT / "GRAPH.html"  # The standalone distribution.
TRACE = re.compile(r'(<script id="trace" type="application/json">).*?(</script>)', re.S)
# Each node has an authored explanation. Refuse to apply it to a changed path.
PATHS = {
    "bytes": ["bound", "refuted", "propose", "established", "compose"],
    "bits": ["bound", "refuted", "propose", "refuted", "propose", "propose", "established", "compose"],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def reviews(stage):
    require(set(stage) == set(graph.RIDERS), "Incomplete review")
    require(all(r["decision"] == "admit" and r["note"] for r in stage.values()),
            "Unapproved step in the accepted trace")
    return {role: stage[role]["note"] for role in graph.RIDERS}


def study(folder, case, data):
    seed(folder, data)
    require(build_engine(folder).run()["status"] == "complete", "Study incomplete")
    final = read_graph(folder)  # Replay, including evidence and skill identities.
    bound, nodes, _, witnesses = InterfaceRepairAdapter(folder).state(final)
    require(bound == data and nodes["Q0"]["answer_status"] == "answered_yes", "Goal changed")
    journal = json.loads((folder / "journal.json").read_text())
    engine = json.loads((folder / "engine.json").read_text())
    events = journal["events"]
    require(events[0]["decision"]["selected"] == "setup", "Missing authored setup")
    completed, = [e for e in engine["events"] if e["kind"] == "completion_supported"]
    checks = [e for e in engine["events"] if e["kind"] == "reviewed"]
    require(len(checks) == 2 * (len(events) - 1) + 1, "Unexpected review count")
    steps = []
    for i, event in enumerate(events[1:], 1):
        evidence, = [n for n in event["add_nodes"] if n["kind"] == "evidence"]
        record, _ = InterfaceRepairAdapter(folder).artifact(evidence)
        require(record["revision"] == event["base_revision"] == i, "Stale evidence")
        operation = record["operation"]["inputs"]
        mode = operation["mode"]
        step = {"revision": i + 1, "action": event["decision"]["selected"],
                "outcome": event["execution"]["outcome"], "mode": mode,
                "columns": operation.get("columns", [])}
        for offset, when in enumerate(("before", "after")):
            check = checks[2 * (i - 1) + offset]
            require(check["stage"] == when and check["assessments"] == event["reviews"][when],
                    "Journal and engine reviews disagree")
            step[when] = reviews(check["assessments"])
        if mode == "compose":
            inference, = event["add_inferences"]
            expected = nodes["Q-range"]["answer_ids"] + nodes[operation["question"]]["answer_ids"]
            require(inference["premise_mode"] == "all" and inference["premises"] == expected
                    and inference["conclusions"] == nodes["Q0"]["answer_ids"], "Wrong premises")
            require(record["decoder"] == decoder(data["rows"], step["columns"]), "Wrong decoder")
            step["entries"] = len(record["decoder"])
        else:
            reply = record["response"]
            validate_native(data, record["request"], reply)
            if mode == "bound":
                require(reply["within_bound"], "Bound failed")
            elif mode == "propose":
                step["screened"] = reply["screened"]
                step["candidates"] = reply["candidates"]
            elif mode == "check":
                step["mode"] = reply["status"]
                if reply["witness"]:
                    step["witness"] = reply["witness"]
        steps.append(step)
    require([s["mode"] for s in steps] == PATHS[case], "Path changed. Review the map captions.")
    require(checks[-1]["stage"] == "completion"
            and checks[-1]["assessments"] == completed["assessments"], "Missing completion review")
    require(witnesses == ([["0", "256"]] if case == "bytes" else [["0", "1"], ["0", "2"]]),
            "Witnesses changed. Review the worked examples.")
    return {"steps": steps, "completion": reviews(completed["assessments"]),
            "rows": len(data["rows"]), "bound": data["target_bound"],
            "features": [x["id"] for x in data["features"]]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Fail if the saved trace differs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = {key: study(Path(tmp) / key, key, fixture()) for key, fixture in
                (("bytes", byte_addition), ("bits", second_obstruction))}
    html = PAGE.read_text(encoding="utf-8")
    payload = json.dumps(data, indent=2, sort_keys=True).replace("<", r"\u003c")
    updated, count = TRACE.subn(lambda m: m[1] + "\n" + payload + "\n" + m[2], html)
    require(count == 1, "Expected one trace in the graph page")
    if args.check:
        require(updated == html, "Graph trace differs from replay")
    elif updated != html:
        PAGE.write_text(updated, encoding="utf-8")
    print("PASS — two studies, 13 engine actions and both completion reviews")


if __name__ == "__main__":
    main()
