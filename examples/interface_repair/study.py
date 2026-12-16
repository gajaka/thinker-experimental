"""Counterexample-guided interface repair; the shared engine chooses every step."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from thinker import Engine, Limits
from thinker.interface_repair import InterfaceRepairAdapter, SCHEMA, question, helper_claim, validate_input
from thinker.research import ResearchPlanner, ResearchExecutor, ResearchReviewer, digest
from thinker.store import graph, read_graph


def byte_addition():
    return dict(schema=SCHEMA, name='Unsigned byte addition with retained carry',
        meaning='Recover the exact sum a+b for every 0<=a,b<256. Rows cover every reachable sum 0..510; '
                'all feature functions depend only on that sum. Lean proves coverage, reachability and recombination.',
        features=[dict(id='low_byte', cost=1), dict(id='parity', cost=1),
                  dict(id='renamed_low_byte', cost=1), dict(id='carry', cost=1)],
        rows=[dict(id=str(s), features=[s % 256, s % 2, s % 256, s // 256], target=s) for s in range(511)],
        seed_columns=[[0]], target_bound=510)


def second_obstruction():
    # A first witness can admit a candidate that still loses another distinction.
    return dict(schema=SCHEMA, name='Two independent bit fields',
        meaning='Recover both bits of every two-bit unsigned integer from declared fields.',
        features=[dict(id='constant', cost=1), dict(id='low_bit', cost=1), dict(id='high_bit', cost=1)],
        rows=[dict(id=str(s), features=[0, s % 2, s // 2], target=s) for s in range(4)],
        seed_columns=[[0]], target_bound=3)


def seed(run, data):
    run = Path(run).resolve()
    validate_input(data)
    criteria = 'Construct a complete target decoder from declared features, with the target bound checked, for: ' + data['meaning']
    g = graph.init(run, criteria, data['meaning'], max_steps=32)
    path = run / 'artifacts/interface-input.json'
    path.write_text(json.dumps(data, indent=2) + '\n')
    common = dict(context='C0', origin='Authored exact problem and construction language; no future action sequence')
    bound = graph.question('Q-range', 'Does every target meet the unchanged bound?',
                           purpose='Independent obligation retained across interface changes.')
    bound.update(meaning='For every input row, target <= ' + str(data['target_bound']),
                 answer_contract='Exact check over every declared row.')
    children = [question(c, data) for c in data['seed_columns']]
    nodes = [dict(common, id='interface-input', kind='evidence', title='Exact interface study input',
        content=data['meaning'], evidence_kind='source', locator=path.name,
        artifact=dict(path=str(path.relative_to(run)), sha256=hashlib.sha256(path.read_bytes()).hexdigest())),
        dict(common, id='interface-study', kind='construction', title=data['name'],
            content='Feature vocabulary and full finite domain, without a successful interface or scripted actions.',
            input_hash=digest(data), criteria=criteria), bound] + children + [helper_claim(c) for c in data['seed_columns']]
    action = dict(id='setup', action='Record the exact interface problem', skill='thinker-question-structure',
        operation='decompose', targets=['Q0'], expected_gain='Expose independent and interface obligations.',
        cost='Input setup', reason='Separate authored problem definition from autonomous engine decisions.',
        evidence_plan='Immutable complete domain, feature vocabulary and unchanged target.')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected='setup', reason=action['reason']),
        reviews={stage: {r: dict(decision='admit', note='Input setup only; no obligation is preanswered.')
            for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Recorded finite problem and open obligations.',
            evidence_ids=['interface-input'], skill_use=graph.skill_receipt(g, action['skill'], action['operation'])),
        add_nodes=nodes, update_questions=[dict(id='Q0', reason='Make independent and alternative obligations explicit.',
            changes=dict(composition=dict(mode='custom', children=['Q-range'] + [q['id'] for q in children],
                rule='Target bound AND at least one sufficient interface for the same full domain.')))])
    graph.apply(run, packet)
    return run


def build_engine(run, should_stop=None):
    adapter = InterfaceRepairAdapter(run)
    planner = ResearchPlanner(adapter, adapter.registry())
    study, _ = planner.snapshot(read_graph(run))
    return Engine(run, planner, ResearchExecutor(planner), ResearchReviewer(planner),
                  completion_criteria=study.criteria, limits=Limits(max_attempts=32, max_result_revisions=0),
                  should_stop=should_stop)


def summarize(run, result):
    g = read_graph(run)
    data, nodes, candidates, witnesses = InterfaceRepairAdapter(run).state(g)
    engine = json.loads((run / 'engine.json').read_text())
    summary = dict(status=result['status'], reason=result['reason'], input_sha256=digest(data),
        selected=[e['decision']['selected'] for e in engine['events'] if e['kind'] == 'selected'],
        witnesses=witnesses, retained_independent_support=nodes['Q-range']['answer_ids'],
        interfaces=[dict(id=q['id'], columns=q['interface_columns'], status=q['answer_status'],
                        support=q['answer_ids']) for q in candidates],
        goal_status=nodes['Q0']['answer_status'],
        scope='Bounded synthesis in a declared feature language; no paper interpretation or novel-mathematics claim.')
    (run / 'coordination.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', required=True, type=Path)
    ap.add_argument('--case', choices=['byte-addition', 'second-obstruction'], default='byte-addition')
    ap.add_argument('--resume', action='store_true')
    args = ap.parse_args()
    run = args.out.resolve()
    if not args.resume:
        seed(run, byte_addition() if args.case == 'byte-addition' else second_obstruction())
    report = build_engine(run).run(resume=args.resume)
    print(json.dumps(summarize(run, report), indent=2))


if __name__ == '__main__':
    main()
