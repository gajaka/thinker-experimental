"""Research workflow controls with separate planning, observations and scoring."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import shutil

from thinker import Engine, Limits
from thinker.catalogue_check import CheckedResearchPlanner
from thinker.research import ResearchExecutor, ResearchReviewer, digest, require
from thinker.sequence_research import SequenceAdapter, seed, CRITERIA
from thinker.sequence_value import evaluate, myopic_policy
from thinker.store import graph,read_graph
from thinker.workspace import ROOT,runtime_manifest
from thinker.paper_analysis import sha
from .cases import cases,family
from .verify import TapeOracle


class TapeObserver:
    """Test device. Only the observation callback reads the private tape."""
    def __init__(self,tape):self._tape=deepcopy(tape);self.receipts={};self.calls=[]
    def observe(self,request):
        key=digest(request);require(key not in self.receipts,'Observation was executed twice')
        result=dict(request_sha256=key,experiment=request['experiment'],outcome=self._tape[request['experiment']],origin='Executed finite test device; not a hardware measurement')
        self.receipts[key]=deepcopy(result);self.calls.append(deepcopy(request));return result
    def verify(self,request,receipt):
        require(self.receipts.get(digest(request))==receipt,'Unknown or altered observation receipt')


def execute(run,observer):
    adapter=SequenceAdapter(run,observer.observe,observer.verify)
    planner=CheckedResearchPlanner(adapter,adapter.registry(),run/'catalogue_checks.jsonl')
    report=Engine(run,planner,ResearchExecutor(planner),ResearchReviewer(planner),completion_criteria=CRITERIA,
        limits=Limits(max_attempts=8,max_result_revisions=0)).run()
    g=read_graph(run);graph.validate_graph(g,run)
    records={n['sequence_record']['slot']:n['sequence_record']['value'] for n in g['nodes'] if 'sequence_record' in n}
    summary=dict(engine=report,records=records,observation_calls=len(observer.calls),
        target_status=next(n['answer_status'] for n in g['nodes'] if n['id']=='Q-target'),
        scope='Actual engine and callback execution over authored finite models; residual uncertainty is retained.')
    graph.write_json(run/'summary.json',summary);return summary


def compare(problem):
    actual=evaluate(problem);oracle=TapeOracle(problem);independent=oracle.solve()
    assert actual['risk']==independent['risk'] and actual['policy_count']==independent['policy_count']
    canonical=lambda p:json.dumps(p,sort_keys=True)
    assert {canonical(p['policy']) for p in actual['optimal_policies']}=={canonical(p) for p in independent['optimal_policies']}
    for p in actual['optimal_policies']:assert p['by_model']==oracle.score(p['policy'])
    baseline=myopic_policy(problem);scores=oracle.score(baseline);risk=max(F(v['total']) for v in scores.values())
    assert F(actual['risk'])<=risk
    return dict(two_step_risk=actual['risk'],myopic_risk=str(risk),improvement=str(risk-F(actual['risk'])),
        optimal_roots=actual['optimal_roots'],policies=actual['policy_count'],optimal_policy_count=len(actual['optimal_policies']),
        policy=actual['optimal_policies'][0]['policy'],myopic_policy=baseline,
        two_step_by_model=oracle.score(actual['optimal_policies'][0]['policy']),myopic_by_model=scores)


def run_all(out):
    out=Path(out).resolve();require(not out.exists(),'Use a fresh batch directory');out.mkdir(parents=True)
    runtime=runtime_manifest();controls=cases();grid=family()
    protocol=dict(runtime_sha256=runtime,controls=controls,family=grid,
        comparison='Same model set, loss, budget, observations and two-step allowance; fixed models throughout each complete policy.',
        execution='Exhaust all positive-probability histories for the primary control under both policies; representative histories for the other controls.',
        research_goal='Find next inquiries whose answers change a justified research direction; numerical loss is one explicit proxy.',
        lean_audit_sha256=sha(ROOT/'thinker-lean/.build/verified/verification.json'))
    graph.write_json(out/'protocol.json',protocol)
    paths={**runtime,**{str(p.relative_to(ROOT)):sha(p) for p in Path(__file__).parent.glob('*.py')}}
    for name in paths:
        dst=out/'implementation'/name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/name,dst)
    shutil.copyfile(ROOT/'thinker-lean/.build/verified/verification.json',out/'lean-verification.json')
    results={}
    for name,p in controls.items():results[name]=compare(p);print(name,results[name]['two_step_risk'],results[name]['myopic_risk'],results[name]['optimal_roots'],flush=True)
    gridresults={name:compare(p) for name,p in grid.items()}
    graph.write_json(out/'comparisons.json',dict(controls=results,family=gridresults))
    executions={};index=0
    for name,p in controls.items():
        for mode,key in [('two_step','policy'),('myopic','myopic_policy')]:
            trajectories=TapeOracle(p).trajectories(results[name][key])
            if name!='informative':trajectories=trajectories[:1]
            for trace in trajectories:
                label=f'{index:03d}-{name}-{mode}';index+=1
                observer=TapeObserver(trace['tape']);run=seed(out/'runs'/label,p,mode);r=execute(run,observer)
                assert r['engine']['status']=='complete',r['engine']
                decision=r['records']['decision']
                assert decision['answer']==trace['answer'] and decision['history']==trace['history']
                assert decision['state']['spent']==trace['spent'] and r['observation_calls']==len(trace['history'])
                assert r['target_status']=='partial'
                executions[label]=dict(case=name,mode=mode,trace=trace,engine=r['engine'],observation_calls=r['observation_calls'])
        print('engine',name,'verified',flush=True)
    require(runtime_manifest()==runtime,'Runtime changed during study')
    graph.write_json(out/'executions.json',executions)
    lines=['# Research sequences and observed consequences','',
        'These are actual engine runs with a finite test device. The target inquiry remains partial; each terminal answer is conditional.', '',
        '| Case | Two step risk | Myopic risk | Optimal first inquiry |','|---|---|---|---|']
    lines += [f"| {name} | {r['two_step_risk']} | {r['myopic_risk']} | {', '.join(r['optimal_roots'])} |" for name,r in results.items()]
    lines += ['','## Executed graphs','','| Run | Observations | Graph |','|---|---|---|']
    lines += [f"| {name} | {r['observation_calls']} | [ASCII](runs/{name}/GRAPH.txt) |" for name,r in executions.items()]
    (out/'RUNS.md').write_text('\n'.join(lines)+'\n')
    summary=dict(status='PASS',controls=len(results),family_cases=len(gridresults),
        family_improvements=sum(F(r['improvement'])>0 for r in gridresults.values()),
        family_ties=sum(F(r['improvement'])==0 for r in gridresults.values()),
        independently_scored_policies=sum(r['policies'] for r in [*results.values(),*gridresults.values()]),
        engine_runs=len(executions),accepted_operations=sum(r['engine']['accepted_steps'] for r in executions.values()),
        observations=sum(r['observation_calls'] for r in executions.values()),
        oracle_records=sum(len(p.read_text().splitlines()) for p in (out/'runs').glob('*/catalogue_checks.jsonl')),
        scope='Authored finite experiment family, exact independent tape oracle and simulated observation execution; not empirical scientific discovery.')
    graph.write_json(out/'verification.json',summary);print(json.dumps(summary,indent=2),flush=True)
    return summary


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--out',type=Path,required=True)
    run_all(parser.parse_args().out)
