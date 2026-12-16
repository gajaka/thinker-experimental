"""Finite counterexample-driven question growth; templates, not a supplied answer graph."""
import argparse
import copy
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path: sys.path.insert(0, str(ROOT))

from examples.obligations.study import METHODS, seed as seed_base
from thinker import Engine, Limits
from thinker.obligations import Knowledge
from thinker.question_growth import GrowthPolicy, GrowthExecutor, GrowthReviewer
from thinker.store import read_graph

CASES = {
    'generated-positive': [4,1,1,1,4],
    'generated-refuted': [5,1,-1,1,4],
    'no-candidate': [3,1,0,1,4],
    'already-equal': [4,1,0,1,4],
    'equality-unresolved': [4,1,0,1,4],
    'candidate-unresolved': [4,1,1,1,4],
}


def seed(run, scenario='generated-positive', values=None, transform=None):
    b = list(CASES[scenario] if values is None else values)
    def prepare(packet):
        nodes = {n['id']:n for n in packet['add_nodes']}
        nodes['H']['predicate']['right'] = b[:]
        nodes['B']['predicate']['values'] = b[:]
        catalog = nodes['obligations']['obligation_catalog']
        for procedure in catalog['procedures']:
            procedure['spec']['predicate'] = copy.deepcopy(nodes[procedure['claim']]['predicate'])
        if transform: transform(packet)
    # The initial catalog still contains only A, H, B. No generated question,
    # order predicate, future answer, or final graph is placed in the seed.
    return seed_base(run, 'inconclusive' if scenario=='equality-unresolved' else 'different', transform=prepare)


def execute(run, scenario='generated-positive', methods=None, limits=None):
    policy = GrowthPolicy('obligations', run, check_limit=1 if scenario=='candidate-unresolved' else None)
    methods = METHODS if methods is None else methods
    engine = Engine(run, policy, GrowthExecutor(policy, methods), GrowthReviewer(policy, methods),
                    completion_criteria=Knowledge(read_graph(run), 'obligations').criteria,
                    limits=limits or Limits(max_attempts=12, max_result_revisions=0))
    return engine.run()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--scenario',choices=CASES,default='generated-positive')
    args=parser.parse_args();run=args.out.resolve()
    seed(run,args.scenario)
    report=execute(run,args.scenario)
    state=json.loads((run/'engine.json').read_text())
    print(json.dumps(dict(status=report['status'], actions=[e['decision']['selected'] for e in state['events']
                      if e['kind']=='selected'], run=str(run), reason=report['reason']),indent=2))


if __name__=='__main__': main()
