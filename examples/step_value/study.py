"""Execute the new skill through the shared engine and existing Lean admission gate."""
import argparse
import json
from pathlib import Path
import shutil

from thinker import Engine, Limits
from thinker.catalogue_check import CheckedResearchPlanner
from thinker.paper_analysis import sha
from thinker.research import ResearchExecutor, ResearchReviewer, require
from thinker.step_value_research import StepValueAdapter, seed
from thinker.store import graph, read_graph
from thinker.workspace import ROOT, runtime_manifest
from .cases import cases


def execute(run):
    adapter = StepValueAdapter(run)
    planner = CheckedResearchPlanner(adapter, adapter.registry(), run/'catalogue_checks.jsonl')
    study, _ = planner.snapshot(read_graph(run))
    report = Engine(run, planner, ResearchExecutor(planner), ResearchReviewer(planner),
        completion_criteria=study.criteria, limits=Limits(max_attempts=4, max_result_revisions=0)).run()
    g = read_graph(run); graph.validate_graph(g, run)
    values = list((run/'artifacts/engine').glob('attempt-*/step-value.json'))
    summary = dict(engine=report, valuation=json.loads(values[0].read_text()) if values else None,
        skill='thinker-evaluate-step / evaluate',
        scope='A completed valuation is not a completed experiment or scientific investigation.')
    graph.write_json(run/'summary.json', summary)
    return summary


def run_all(out):
    out = Path(out).resolve(); require(not out.exists(), 'Use a new batch directory')
    out.mkdir(parents=True)
    runtime = runtime_manifest()
    graph.write_json(out/'protocol.json', dict(runtime_sha256=runtime, cases=cases(),
        lean_audit_sha256=sha(ROOT/'thinker-lean/.build/verified/verification.json'),
        origin='Authored controls; no fitted probabilities, measurements or autonomous discovery.'))
    for name in runtime:
        dest = out/'implementation'/name; dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT/name, dest)
    for name in ('cases.py', 'study.py'):
        dest = out/'implementation/examples/step_value'/name; dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(Path(__file__).parent/name, dest)
    shutil.copyfile(ROOT/'thinker-lean/.build/verified/verification.json', out/'lean-verification.json')
    results = {}
    for name, problem in cases().items():
        results[name] = execute(seed(out/name, problem))
        require(runtime_manifest() == runtime, 'Runtime changed during study')
        print(name, results[name]['engine']['status'], results[name]['valuation']['recommended'], flush=True)
    graph.write_json(out/'outcomes.json', results)
    lines = ['# One-step value: actual engine runs', '',
        'The generic planner selects the valuation operation; its result recommends an experiment without executing it.', '',
        '| Input | Valuation run | Recommended observation | Graph |', '|---|---|---|---|']
    for name, r in results.items():
        lines.append(f"| {name} | {r['engine']['status']} | {', '.join(r['valuation']['recommended']) or 'Unresolved'} | [ASCII]({name}/GRAPH.txt) |")
    (out/'RUNS.md').write_text('\n'.join(lines)+'\n')
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    run_all(parser.parse_args().out)
