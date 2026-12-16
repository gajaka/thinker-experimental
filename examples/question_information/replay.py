"""Recompute an authored diagnostic study; this is not autonomous discovery."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE.parents[1] / ".agents/skills/thinker-question/scripts/question_analysis.py"
spec = importlib.util.spec_from_file_location("question_information", SCRIPT)
info = importlib.util.module_from_spec(spec)
spec.loader.exec_module(info)


def study():
    model = info.validate(json.loads((HERE / "model.json").read_text()))
    cases = [
        ("Power can narrow the boot answer", "all", [], ["power"], "boot"),
        ("Clock after known power", "all", ["power"], ["clock"], "boot"),
        ("Clock without power", "power_absent", [], ["clock"], "boot"),
        ("Clock with power", "power_present", [], ["clock"], "boot"),
        ("Power alone for XOR", "all", [], ["power"], "xor"),
        ("Clock alone for XOR", "all", [], ["clock"], "xor"),
        ("Both questions for XOR", "all", [], ["power", "clock"], "xor"),
        ("Renamed question after power is known", "all", ["power"], ["power_renamed"], "boot")]
    return {
        "scope": "Authored finite diagnostic model; computed results, no autonomous question discovery.",
        "input_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [HERE / "model.json", SCRIPT]},
        "comparisons": [
            info.compare(model, "all", ["power"], ["power_renamed"]),
            info.compare(model, "all", ["power"], ["clock"]),
            info.compare(model, "power_present", ["clock"], ["boot"]),
            info.compare(model, "all", ["clock"], ["boot"]),
            info.compare(model, "all", ["power", "clock"], ["power"])],
        "assessments": [dict(label=label, **info.assess(model, context, known, questions, goal))
                        for label, context, known, questions, goal in cases]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    result = study()
    (args.out / "ANALYSIS.json").write_text(json.dumps(result, indent=2) + "\n")
    rows = ["FINITE QUESTION STUDY", result["scope"], ""]
    for item in result["comparisons"]:
        rows.append("%s: %s / %s -> %s" % (item["context"], item["left"], item["right"], item["relation"]))
    rows.append("")
    for item in result["assessments"]:
        rows.append("%s: new=%s; goal=%s" % (item["label"], item["informationally_new"], item["goal_effect"]))
    (args.out / "REPORT.txt").write_text("\n".join(rows) + "\n")
    print("\n".join(rows))


if __name__ == "__main__":
    main()
