"""Recompute the six support cases without redistributing the source papers."""
import argparse
import json
from pathlib import Path

from thinker.atms import ATMS


def study():
    case = json.loads(Path(__file__).with_name("support.json").read_text())
    solution = ATMS.from_declarations(case["model"]).solve()
    if not solution.complete or solution.nogoods:
        raise ValueError("The declared support model did not solve as expected")
    active = frozenset(case["active"])
    for node, labels in case["labels"].items():
        if solution.label(node) != frozenset(map(frozenset, labels)):
            raise ValueError(f"Incorrect minimal support for {node}")

    def supported(environment):
        return {key for key in case["labels"]
                if solution.assess(key, environment).status == "supported"}

    baseline = supported(active)
    losses = {}
    for assumption in sorted(active):
        lost = baseline - supported(active - {assumption})
        if lost != set(case["lost"][assumption]):
            raise ValueError(f"Wrong withdrawal effect for {assumption}")
        losses[assumption] = sorted(lost)
    return dict(cases={name: solution.assess(key, active).status
                       for name, key in case["targets"].items()},
                withdrawal=losses, labels_checked=len(case["labels"]),
                scope="Declared report links and manual expected labels. No source re-reading or float32 proof.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    result = study()
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out/"summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["cases"])
    print("Withdraw a_supported_translations. Lost support for", result["withdrawal"]["a_supported_translations"])
