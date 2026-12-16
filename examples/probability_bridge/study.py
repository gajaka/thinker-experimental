"""Run the probability bridge through Thinker's normal planner and review gates."""
import argparse
import json
from pathlib import Path
import shutil

from thinker import Engine, Limits
from thinker.catalogue_check import CheckedResearchPlanner
from thinker.research import ResearchExecutor, ResearchReviewer
from thinker.probability_research import seed, ProbabilityAdapter, CRITERIA
from thinker.probability_bridge import compile_policy, projection_check, posterior_budget_view
from thinker.store import graph,read_graph
from thinker.workspace import ROOT,runtime_manifest
from thinker.paper_analysis import sha
from .cases import cases


def execute(run):
    adapter=ProbabilityAdapter(run)
    planner=CheckedResearchPlanner(adapter,adapter.registry(),run/'catalogue_checks.jsonl')
    report=Engine(run,planner,ResearchExecutor(planner),ResearchReviewer(planner),
        completion_criteria=CRITERIA,limits=Limits(max_attempts=3,max_result_revisions=0)).run()
    g=read_graph(run);graph.validate_graph(g,run)
    assert report['status']=='complete',report
    evidence=next(n for n in g['nodes'] if n['id']=='probability-check')
    result=json.loads((run/evidence['artifact']['path']).read_text())
    summary=dict(engine=report,result=result,skills=[(s['skill'],s['operation']) for s in g['skill_history']],
        questions={n['id']:n['answer_status'] for n in g['nodes'] if n['kind']=='question'})
    assert summary['questions']['Q-world']=='partial'
    graph.write_json(run/'summary.json',summary)
    return summary


def run_all(out):
    out=Path(out).resolve()
    if out.exists():raise ValueError('Use a fresh output directory')
    out.mkdir(parents=True)
    requests,circuit_provenance=cases();runtime=runtime_manifest()
    inputs={**runtime,**{str(p.relative_to(ROOT)):sha(p) for p in Path(__file__).parent.glob('*.py')}}
    graph.write_json(out/'protocol.json',dict(cases=requests,runtime_sha256=runtime,
        implementation_sha256=inputs,circuit_provenance=circuit_provenance,
        scope='Policy analysis of existing controls, not new instrument observations or autonomous discovery.'))
    for name,h in inputs.items():
        target=out/'implementation'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/name,target)
        assert sha(target)==h
    shutil.copyfile(ROOT/'thinker-lean/probability/.build/verified/verification.json',out/'bridge-verification.json')
    results={}
    for name,request in requests.items():
        run=seed(out/name,request);summary=execute(run)
        exported=compile_policy(**request)
        projections={m:projection_check(c,posterior_budget_view(c)) for m,c in exported['chains'].items()}
        graph.write_json(run/'projection-check.json',projections)
        results[name]=dict(analysis=summary['result']['analysis'],
            generated_theorems=len(summary['result']['proof']['generated_theorems']),
            projection=projections,summary_sha256=sha(run/'summary.json'))
        print(name,{m:{g:r['expected_steps'] for g,r in goals.items()} for m,goals in results[name]['analysis'].items()},flush=True)
    assert runtime==runtime_manifest()
    assert all(sha(ROOT/p)==h for p,h in inputs.items())
    graph.write_json(out/'verification.json',dict(status='PASS',cases=results))
    lines=['# Checked policy guarantees','',
        'Four actual Thinker engine runs invoke Lean. They analyze declared policies; they do not execute new physical observations.','',
        '| Case | Session mean | Exact target mean | Evidence |','|---|---|---|---|']
    for name,r in results.items():
        first=next(iter(r['analysis'].values()))
        lines.append(f"| {name} | {first['finished']['expected_steps']} | {first['resolved']['expected_steps']} | [Graph]({name}/GRAPH.txt), [result]({name}/summary.json) |")
    (out/'RUNS.md').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path,required=True)
    run_all(p.parse_args().out)
