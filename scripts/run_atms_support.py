"""Run an authored ATMS control motivated by the frozen Alsomitra C1 probe.

This supplies symbolic assumptions, not measured uniform float32 error bounds.
No old model interpretation, research journal or scientific result is rewritten.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from thinker.atms import ATMS, Justification, Node, Nogood, Ref, Scope


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_control():
    context = Ref("authored-C1-control", "v1")
    artifacts = (("network", Ref("symbolic-example-not-a-loaded-checkpoint", "v1")),)
    real = Scope(context, Ref("unit-cube-6", "v1"), Ref("exact_real", "v1"), artifacts)
    floating = Scope(context, real.domain, Ref("float32_execution_model", "v1"), artifacts)
    evidence = Ref("authored-control-rule", "v1")
    model = ATMS()

    def add(key, kind, scoped, text, proof_for=()):
        model.add_node(Node(key, Ref(key, "v1"), scoped, text, kind, proof_for))

    add("a_real", "assumption", real, "Assume a matching exact-real certificate with bound 0.031")
    add("a_error", "assumption", floating,
        "Assume uniform execution-error bounds ex=0.034 and ey=0.035 on this same domain")
    add("float_result", "claim", floating, "The precisely scoped target robustness claim")
    add("P_transport", "bridge_proof", floating,
        "Transport argument for these exact endpoints under a uniform execution-error bound",
        ("a_real", "float_result"))
    model.add_navigation("related-source", "a_real", "float_result", "Related is not a transfer rule")
    model.add_justification(Justification("real-to-float", ("a_real",), "float_result",
                                        evidence, "bridge", "P_transport"))
    active = frozenset({"a_real", "a_error"})

    def inspect(solution, target, environment):
        verdict = solution.assess(target, environment)
        return {"revision": solution.revision, "complete": solution.complete,
                "status": verdict.status, "active_assumptions": sorted(environment),
                "label": [sorted(e) for e in sorted(solution.label(target),
                            key=lambda e: (len(e), tuple(sorted(e))))],
                "nogoods": [sorted(e) for e in solution.nogoods]}

    missing = inspect(model.solve(), "float_result", active)
    # Checking this rational inequality does not establish the uniform bounds.
    total = Fraction(31, 1000) + Fraction(34, 1000) + Fraction(35, 1000)
    assert total <= Fraction(1, 10)
    model.add_justification(Justification("conditional-triangle-argument", ("a_error",),
                                        "P_transport", evidence))
    conditional = inspect(model.solve(), "float_result", active)
    add("a_independent", "assumption", floating,
        "Authored independent-certificate assumption for an alternative support route")
    model.add_justification(Justification("independent-route", ("a_independent",),
                                        "float_result", evidence))
    before_conflict = model.solve()
    model.add_nogood(Nogood("synthetic-error-refutation", frozenset({"a_error"}), evidence,
                           "Authored contradiction control; no paper claim was refuted"))
    conflict = inspect(model.solve(), "float_result", active)
    survivor = inspect(model.solve(), "float_result", frozenset({"a_independent"}))
    changed = Scope(context, real.domain, floating.arithmetic,
                    (("network", Ref("symbolic-example-not-a-loaded-checkpoint", "v2")),))
    add("changed_result", "claim", changed, "New checkpoint, requiring its own transfer evidence")
    refused = False
    try:
        model.add_justification(Justification("reuse-wrong-proof", ("a_real",), "changed_result",
                                            evidence, "bridge", "P_transport"))
    except ValueError:
        refused = True
    changed_result = inspect(model.solve(), "changed_result", frozenset({"a_independent"}))
    assert missing["status"] == "unsupported" and missing["label"] == [] and not missing["nogoods"]
    assert conditional["status"] == "supported" and conditional["label"] == [["a_error", "a_real"]]
    assert conflict["status"] == "inconsistent" and survivor["status"] == "supported"
    assert refused and changed_result["status"] == "unsupported"
    assert before_conflict.label("float_result") == frozenset({active, frozenset({"a_independent"})})
    declarations = model.declarations()
    restored = ATMS.from_declarations(json.loads(json.dumps(declarations)))
    assert restored.solve().labels == model.solve().labels
    return {
        "status": "AUTHORED_ATMS_CONTROL_PASSED",
        "implementation_sha256": {str(p.relative_to(ROOT)): digest(p) for p in
                                  [ROOT / "thinker/atms.py", Path(__file__).resolve()]},
        "before_proof_support": missing, "after_conditional_proof_support": conditional,
        "after_explicit_nogood": conflict, "independent_route_survives": survivor,
        "changed_checkpoint": changed_result, "old_bridge_proof_reuse_refused": refused,
        "exact_numeric_budget": {"sum": str(total), "threshold": "1/10",
                                 "uniform_error_bounds_proved": False},
        "json_round_trip_preserves_labels": True,
        "scope": "Known ATMS support propagation over authored inputs, motivated by C1. "
                 "The error bounds and independent certificate are assumptions, not newly proved facts. "
                 "No actual float32 certificate, LLM comparison or Lean proof was produced.",
        "model": declarations,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write a new JSON receipt; refuse overwrite")
    args = parser.parse_args()
    result = run_control()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x") as stream:
            json.dump(result, stream, indent=2)
            stream.write("\n")
        print(json.dumps({"status": result["status"], "output": str(args.output),
                          "scope": result["scope"]}, indent=2))
    else:
        print(json.dumps(result, indent=2))
