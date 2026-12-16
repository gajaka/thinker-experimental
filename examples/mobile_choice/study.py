"""Run the same decision procedure under five policies over published MobileNet metrics."""
import argparse
from copy import deepcopy
import json
from pathlib import Path

from thinker.sessions import seed, execute


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    metrics = json.loads(Path(__file__).with_name("metrics.json").read_text())
    results = {}
    for case in metrics["cases"]:
        directions = deepcopy(metrics["directions"])
        if "extra_metric" in case:
            directions[case["extra_metric"]] = "min"
        name = case["id"]
        group = "imagenet-tables-6-7"
        request = dict(version=1, origin=dict(kind="declared-input", source=metrics["source"],
                       description="Numerical transcription of MobileNets Tables 6 and 7. No device measurements."),
                       data=dict(rows=metrics["rows"], metric_directions=directions,
                                 domain=dict(width_multiplier=["0.25","1"], resolution=["128","224"]),
                                 properties={group:dict(bounds=[])}, anchor_x="0", binding=None),
                       goal=dict(kind="select", property=group, policy=case["policy"]))
        result = execute(seed(out/name, request))
        results[name] = dict(status=result["engine"]["status"], reason=result["engine"]["reason"],
                             decisions=result["selected"], questions=result["questions"])
        print(name, results[name]["status"], result["engine"]["reason"])
    (out/"summary.json").write_text(json.dumps(results, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    run(parser.parse_args().out)
