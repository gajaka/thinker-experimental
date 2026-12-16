"""Run new scheduling methods and existing domains through the parametric gate."""
import argparse
import json
from pathlib import Path

from thinker import Engine, Limits
from thinker.catalogue_check import CheckedResearchPlanner
from thinker.research import ResearchExecutor, ResearchReviewer
from thinker.store import graph, read_graph
from thinker.workspace import runtime_manifest, ROOT
from thinker.paper_analysis import sha
from .scheduling import SchedulingAdapter, seed, cases


def engine(run,adapter):
    p=CheckedResearchPlanner(adapter,adapter.registry(),Path(run)/'catalogue_checks.jsonl')
    study,_=p.snapshot(read_graph(Path(run)))
    return Engine(run,p,ResearchExecutor(p),ResearchReviewer(p),completion_criteria=study.criteria,
                  limits=Limits(max_attempts=24,max_result_revisions=0))


def run_all(out):
    out=Path(out).resolve()
    if out.exists():raise ValueError('Use a new run directory')
    out.mkdir(parents=True);records={}
    sources=runtime_manifest()
    sources.update({str(p.relative_to(ROOT)):sha(p) for p in Path(__file__).parent.glob('*.py')})
    for name in sources:
        dest=out/'implementation'/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes((ROOT/name).read_bytes())
    audit=ROOT/'thinker-lean/.build/verified/verification.json'
    (out/'lean-verification.json').write_bytes(audit.read_bytes())
    graph.write_json(out/'provenance.json',dict(source_sha256=sources,lean_audit_sha256=sha(audit),
        scope='Captured implementations and declared inputs, not independent scientific validation.'))
    for name,(problem,full) in cases().items():
        run=seed(out/name,problem,full);a=SchedulingAdapter(run)
        report=engine(run,a).run();s=a.snapshot(read_graph(run))
        state=json.loads((run/'engine.json').read_text())
        records[name]=dict(status=report['status'],reason=report['reason'],facts={f.id:f.status for f in s.facts},
            selected=[e['decision']['selected'] for e in state['events'] if e['kind']=='selected'],
            oracle_records=len((run/'catalogue_checks.jsonl').read_text().splitlines()),
            methods=[o.id for o in s.operations],graph=str((run/'GRAPH.txt').relative_to(out)))
    graph.write_json(out/'outcomes.json',records)
    rows=['# Scheduling through the shared method contract','',
        'Authored finite inputs and checker implementations; actual engine choices and evidence. No blind evaluation or scheduling correctness theorem in Lean.',
        '', '| Case | Engine status | Feasibility judgment | Methods selected | Graph |','|---|---|---|---|---|']
    for name,r in records.items():
        rows.append(f"| {name} | {r['status']} | {r['facts']['feasible']} | {', '.join(r['selected'])} | [ASCII]({r['graph']}) |")
    (out/'RUNS.md').write_text('\n'.join(rows)+'\n');return records


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--out',type=Path,required=True)
    print(json.dumps(run_all(ap.parse_args().out),indent=2))
