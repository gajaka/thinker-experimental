"""Execute a finite MDP experiment through Thinker's shared skills and journal."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from thinker import Engine, Limits
from thinker.contracts import Result
from thinker.mdp_research import MDPResearchPlanner
from thinker.research import Fact, Handler, Literal, Operation, Registry, ResearchExecutor, ResearchReviewer, Study, require
from thinker.store import graph, read_graph
from examples.decision_mdp.model import INITIAL, Instrument, Parameters, build_model, transition


CRITERION = 'Identify the fixed 3-bit configuration uniquely from the recorded instrument observations.'
QUESTION = 'Q-configuration'
COMMON = dict(context='C0', origin='Finite instrument scheduling experiment')


def state_data(state):
    return dict(candidates=list(state.candidates), calibrated=state.calibrated)


def params_data(params):
    return dict(setup_cost=params.setup_cost, read_cost=params.read_cost,
        bit_cost=params.bit_cost, success=str(params.success))


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')


def evidence(run, path, ident, title):
    return dict(COMMON, id=ident, kind='evidence', title=title,
        content='Exact finite simulator record; not a claim about a physical instrument.',
        evidence_kind='experiment', locator=str(path.relative_to(run)),
        artifact=dict(path=str(path.relative_to(run)), sha256=hashlib.sha256(path.read_bytes()).hexdigest()))


def seed(run, params=Parameters(), horizon=2):
    if type(horizon) is not int or horizon < 1 or horizon > 6:
        raise ValueError('This small experiment supports 1..6 decision steps')
    run = Path(run).resolve()
    if run.exists() and any(run.iterdir()):
        raise ValueError('Use a fresh output directory')
    g = graph.init(run, CRITERION, 'Which of the eight configurations is present?', max_steps=horizon + 3)
    config = dict(version=1, parameters=params_data(params), horizon=horizon,
        initial=state_data(INITIAL), loss='number of remaining configurations minus one',
        prior='Uniform over 0..7; read failure independent of configuration and earlier failures',
        observations='Bit queries and successful full reads are exact under the simulator model')
    path = run / 'artifacts' / 'model.json'
    write_json(path, config)
    source = evidence(run, path, 'model-source', 'Declared model, costs, and answer contract')
    source['evidence_kind'] = 'source'
    question = graph.question(QUESTION, 'Which value in {0,1,2,3,4,5,6,7} matches all observations?', purpose=CRITERION)
    question.update(meaning='Identify the one fixed configuration z in {0,...,7} that satisfies all exact recorded observations.',
        assumption_ids=['instrument-assumptions'],
        answer_contract='Exactly one configuration remains after intersecting the initial set with every observation constraint.',
        expected_insight='Remove unsupported alternatives while retaining the actual configuration under the observation assumptions.')
    nodes = [question, source, dict(COMMON, id='mdp-model', kind='construction', title='Finite diagnostic model',
        content='Authored actions and loss; no selected action sequence or hidden answer.', mdp_config=config),
        dict(COMMON, id='instrument-assumptions', kind='assumption', title='Exact observations; known kernel',
        content=config['prior'] + '. ' + config['observations'])]
    action = dict(id='setup', action='Record the experimental model', skill='thinker-insight', operation='construct',
        targets=['Q0'], expected_gain='Make question, costs and available operations explicit', cost='Authored input',
        reason='Compare policies on one fixed model', evidence_plan='Retain the input artifact')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected='setup', reason=action['reason']),
        reviews={stage: {r: dict(decision='admit', note='Authored setup, not a discovered answer or learned objective.')
                        for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Recorded assumptions and action model.', evidence_ids=['model-source'],
                       skill_use=graph.skill_receipt(g, 'thinker-insight', 'construct')), add_nodes=nodes,
        update_questions=[dict(id='Q0', reason='State the exact finite answer requirement.', changes=dict(
            composition=dict(mode='all', children=[QUESTION], rule='The initial question is resolved by unique configuration identification.')))])
    graph.apply(run, packet)
    return run


class Adapter:
    """Expose observations and typed operations, without choosing an action."""
    def __init__(self, run):
        self.run = Path(run).resolve()
        g = read_graph(self.run)
        self.config = next(n['mdp_config'] for n in g['nodes'] if 'mdp_config' in n)
        data = dict(self.config['parameters'])
        data['success'] = Fraction(data['success'])
        self.params = Parameters(**data)
        self.model = build_model(self.params)

    def records(self, g):
        require(next(n['mdp_config'] for n in g['nodes'] if 'mdp_config' in n) == self.config, 'Changed model contract')
        records = sorted([n['mdp_observation'] for n in g['nodes'] if 'mdp_observation' in n], key=lambda x: x['step'])
        state = INITIAL
        for step, record in enumerate(records):
            require(record['step'] == step and record['before'] == state_data(state), 'Broken observation history')
            require(step < self.config['horizon'], 'Execution beyond the decision budget')
            operation = self.model.actions[state].get(record['action'])
            require(operation is not None, 'Unavailable instrument operation')
            after = transition(state, record['action'], record['observation'])
            require(any(o.target == after and o.label == record['observation'] for o in operation.outcomes), 'Zero-probability observation')
            require(record['after'] == state_data(after), 'Candidate state disagrees with observations')
            require(record['cost'] == str(operation.cost), 'Changed recorded cost')
            require(record['reward'] == str(self.model.reward(state, record['action'], after)), 'Changed recorded reward')
            state = after
        return state, records

    def planning_model(self, g):
        state, records = self.records(g)
        return self.model, state, self.config['horizon'] - len(records)

    def snapshot(self, g):
        state, records = self.records(g)
        calibration = tuple('state-%d' % r['step'] for r in records if r['action'] == 'calibrate')
        answer = ('answer',) if len(state.candidates) == 1 else ()
        facts = (Fact('identified', dict(question=CRITERION), positive=answer),
                 Fact('calibrated', dict(condition='Full read has been enabled'), positive=calibration, control=True))
        operations = []
        for name, action in sorted(self.model.actions[state].items()):
            operations.append(Operation(id=name, title='Instrument operation: ' + name, skill='thinker-insight',
                operation='experiment', targets=(QUESTION,), handler='instrument-v1',
                inputs=dict(state=state_data(state), step=len(records), model=self.config),
                requires=(Literal('calibrated'),) if name == 'read' else (),
                resolves=('calibrated',) if name == 'calibrate' else ('identified',), contributes=('identified',),
                kind='check', cost=int(action.cost), expected_insight='Reduce the candidate set or enable a full read.',
                evidence_contract='Check artifact hash, observation semantics, candidate update, cost and exact goal scope.',
                outcomes=dict(progress='Enabled a measurement or obtained information',
                              inconclusive='A full read failed; all current candidates remain possible', tool_failure='No supported observation')))
        return Study('finite-instrument-v1', CRITERION, ((Literal('identified'),),), facts, tuple(operations))

    def make_result(self, op, record, ev):
        step = record['step']
        nodes = [ev, dict(COMMON, id='state-%d' % step, kind='construction', title='State after ' + op.id,
            content='Candidates: %s; calibrated: %s.' % (record['after']['candidates'], record['after']['calibrated']),
            evidence_ids=[ev['id']], mdp_observation=record)]
        relations = [dict(id='observation-%d' % step, type='has_source', source='state-%d' % step, target=ev['id'],
            reason='The retained state is reconstructed from this observation.')]
        relations.extend([
            dict(id='history-%d' % step, type='depends_on', source='state-%d' % step,
                 target='state-%d' % (step - 1) if step else 'mdp-model', reason='Candidate elimination preserves the previous observations.'),
            dict(id='question-step-%d' % step, type='serves', source='state-%d' % step,
                 target=QUESTION, reason='Measurement or preparation contributes to identifying the configuration.')])
        delta = dict(add_nodes=nodes, add_relations=relations)
        if len(record['after']['candidates']) == 1:
            value = record['after']['candidates'][0]
            # All prior observations, including their evidence, remain present.
            support = ['observation-evidence-%d' % i for i in range(step + 1)]
            nodes.append(dict(COMMON, id='answer', kind='claim', status='derived', title='Unique configuration: %d' % value,
                content='Under the declared observation model, the remaining candidate set is {%d}.' % value, evidence_ids=support))
            delta['update_questions'] = [dict(id=ident, reason='A singleton is justified by the complete observation history.',
                changes=dict(answer_status='answered', answer_ids=['answer'])) for ident in (QUESTION, 'Q0')]
            delta['add_inferences'] = [dict(id='identify-singleton', premise_mode='all',
                premises=['instrument-assumptions'] + ['state-%d' % i for i in range(step + 1)],
                conclusions=['answer'], evidence_ids=support,
                rule='Intersect the initial configurations with every exact observation; a singleton identifies the value.')]
            relations.append(dict(id='answer-serves', type='serves', source='answer', target=QUESTION,
                reason='The singleton identifies the configuration under the instrument model.'))
        outcome = 'inconclusive' if record['observation'] == 'failure' else 'progress'
        return Result(outcome, '%s observed %s; candidates %s; reward %s.' %
            (op.id, record['observation'], record['after']['candidates'], record['reward']), delta, [ev['id']])

    def validate(self, view, op, result):
        state, records = self.records(view.graph)
        require(op.inputs == dict(state=state_data(state), step=len(records), model=self.config), 'Stale execution input')
        evs = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evs) == 1, 'Exactly one measurement artifact is required')
        ev = evs[0]
        path = (self.run / ev['artifact']['path']).resolve()
        require(path.is_relative_to(self.run), 'Artifact escaped run directory')
        require(hashlib.sha256(path.read_bytes()).hexdigest() == ev['artifact']['sha256'], 'Artifact hash mismatch')
        record = json.loads(path.read_text())
        require(record['step'] == len(records) and record['before'] == state_data(state) and record['action'] == op.id, 'Stale observation')
        successor = transition(state, op.id, record['observation'])
        action = self.model.actions[state][op.id]
        require(any(o.target == successor and o.label == record['observation'] for o in action.outcomes), 'Impossible observation')
        expected = dict(step=len(records), action=op.id, observation=record['observation'], before=state_data(state),
            after=state_data(successor), cost=str(action.cost), reward=str(self.model.reward(state, op.id, successor)))
        require(record == expected, 'Incorrect observation state, cost or reward')
        require(ev == evidence(self.run, path, 'observation-evidence-%d' % len(records), 'Instrument observation'), 'Changed evidence record')
        require(result == self.make_result(op, record, ev), 'Unsupported result or graph effect')

    def registry(self, instrument):
        def execute(view, op, skill, workspace):
            state, records = self.records(view.graph)
            observation = instrument.observe(op.id, len(records))
            after = transition(state, op.id, observation)
            record = dict(step=len(records), action=op.id, observation=observation, before=state_data(state),
                after=state_data(after), cost=str(self.model.actions[state][op.id].cost),
                reward=str(self.model.reward(state, op.id, after)))
            path = workspace / 'observation.json'
            write_json(path, record)
            return self.make_result(op, record, evidence(self.run, path, 'observation-evidence-%d' % len(records), 'Instrument observation'))
        registry = Registry()
        registry.register('instrument-v1', Handler((('thinker-insight', 'experiment'),), execute, self.validate))
        return registry


def execute(run, hidden=5, policy='planned', seed_value=0):
    require(policy in {'planned', 'myopic'}, 'Unknown policy')
    adapter = Adapter(run)
    instrument = Instrument(hidden, adapter.params, seed_value)
    planner = MDPResearchPlanner(adapter, adapter.registry(instrument), myopic=policy == 'myopic')
    h = adapter.config['horizon']
    engine = Engine(run, planner, ResearchExecutor(planner), ResearchReviewer(planner), completion_criteria=CRITERION,
        limits=Limits(max_attempts=h + 3, max_result_revisions=0, max_unproductive_attempts=h + 2))
    report = engine.run()
    state, records = adapter.records(read_graph(run))
    total_cost = sum((Fraction(r['cost']) for r in records), Fraction(0))
    total_reward = sum((Fraction(r['reward']) for r in records), Fraction(0))
    summary = dict(policy=policy, status=report['status'], reason=report['reason'],
        actions=[r['action'] for r in records], final=state_data(state),
        final_loss=len(state.candidates) - 1, cost=str(total_cost), realized_return=str(total_reward),
        telescoping_check=total_reward == 7 - (len(state.candidates) - 1) - total_cost,
        simulation_audit=dict(hidden=hidden, retained=hidden in state.candidates, seed=seed_value),
        engine=report, scope='Known finite model; authored objective and action vocabulary; no learned interestingness.')
    # Hidden configuration is disclosed for evaluation only after the engine stops.
    write_json(Path(run) / 'summary.json', summary)
    return summary


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--policy', choices=('planned', 'myopic'), default='planned')
    ap.add_argument('--hidden', type=int, default=5)
    ap.add_argument('--horizon', type=int, default=2)
    ap.add_argument('--setup-cost', type=int, default=1)
    ap.add_argument('--read-cost', type=int, default=1)
    ap.add_argument('--bit-cost', type=int, default=1)
    ap.add_argument('--success', type=Fraction, default=Fraction(1))
    ap.add_argument('--seed', type=int, default=0)
    args = ap.parse_args()
    run = seed(args.out, Parameters(args.setup_cost, args.read_cost, args.bit_cost, args.success), args.horizon)
    print(json.dumps(execute(run, args.hidden, args.policy, args.seed), indent=2))


if __name__ == '__main__':
    main()
