"""Run different study adapters through ONE shared planner/executor/reviewer."""
import argparse
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:sys.path.insert(0,str(ROOT))
from thinker import Engine,Limits
from thinker.research import ResearchPlanner,ResearchExecutor,ResearchReviewer
from thinker.research_adapters import ObligationAdapter,SensorAdapter
from thinker.store import read_graph
from examples.obligations.study import METHODS,seed as seed_obligation
from examples.question_growth.study import seed as seed_growth
from examples.obstruction_selection.study import seed as seed_sensor
from examples.shared_research import reachability

CASES={
    'obligation-transfer':('obligation','transfer'),
    'obligation-refuted':('obligation','negative'),
    'obligation-unresolved':('obligation','inconclusive'),
    'growth-positive':('growth','generated-positive'),
    'growth-refuted':('growth','generated-refuted'),
    'growth-unresolved':('growth','candidate-unresolved'),
    'sensor-mechanism':('sensor','mechanism-change'),
    'sensor-failed-escape':('sensor','failed-escape'),
    'sensor-incomplete':('sensor','incomplete'),
    'sensor-premise-absent':('sensor','premise-absent'),
    'graph-path':('graph','reachable'),
    'graph-separated':('graph','separated'),
}


def seed(run,case):
    family,scenario=CASES[case]
    if family=='graph':return reachability.seed(run,scenario=='reachable')
    {'obligation':seed_obligation,'growth':seed_growth,'sensor':seed_sensor}[family](run,scenario)


def adapter_for(run,case):
    family,scenario=CASES[case]
    if family=='graph':return reachability.adapter(run)
    if family=='sensor':return SensorAdapter(run)
    return ObligationAdapter(run,METHODS,growth=family=='growth',
        check_limit=1 if scenario=='candidate-unresolved' else None)


def build_engine(run,adapter,limits=None,should_stop=None):
    registry=adapter.registry();planner=ResearchPlanner(adapter,registry)
    study,_=planner.snapshot(read_graph(run))
    return Engine(run,planner,ResearchExecutor(planner),ResearchReviewer(planner),
        completion_criteria=study.criteria,limits=limits or Limits(max_attempts=24,max_result_revisions=0),
        should_stop=should_stop)


def execute(run,case,limits=None):return build_engine(run,adapter_for(run,case),limits).run()


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--case',choices=CASES,default='sensor-mechanism')
    args=ap.parse_args();run=args.out.resolve();seed(run,args.case)
    report=execute(run,args.case)
    state=json.loads((run/'engine.json').read_text())
    print(json.dumps(dict(status=report['status'],reason=report['reason'],
        selected=[e['decision']['selected'] for e in state['events'] if e['kind']=='selected'],run=str(run)),indent=2))


if __name__=='__main__':main()
