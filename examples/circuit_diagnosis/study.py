"""Published-circuit diagnosis through the shared Thinker execution/review loop."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from thinker import Engine, Limits
from thinker.contracts import Result
from thinker.planned_reporting import PlanningProblem, ReportingResearchPlanner, planning_decision
from thinker.research import Fact, Handler, Literal, Operation, Registry, ResearchExecutor, ResearchReviewer, Study, require
from thinker.store import graph, read_graph
from examples.circuit_diagnosis import probe


CRITERION = 'Justify one unique physical hypothesis for c17 under the declared fault and observation model.'
QUESTIONS = ('Q-physical', 'Q-class', 'Q-further')
COMMON = dict(context='C0', origin='Checked c17 diagnostic study')
POLICIES = ('planned', 'myopic', 'complete')


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evidence(run, path, ident, kind):
    return dict(COMMON, id=ident, kind='evidence', title=ident,
        content='Retained source or checked finite-model artifact; not a physical measurement or a Lean theorem.',
        evidence_kind=kind, locator=str(path.relative_to(run)),
        artifact=dict(path=str(path.relative_to(run)), sha256=sha(path)))


def seed(run, policy='planned', horizon=3, max_steps=None):
    require(policy in POLICIES, 'Unknown policy')
    require(type(horizon) is int and 0 <= horizon <= 5, 'Measurement horizon must be 0..5')
    run = Path(run).resolve()
    require(not run.exists() or not any(run.iterdir()), 'Use a fresh run directory')
    _, signatures, provenance = probe.load()
    g = graph.init(run, CRITERION, 'Which physical hypothesis explains the c17 output measurements?',
                   max_steps=horizon + 5 if max_steps is None else max_steps)
    source_dir = run / 'artifacts' / 'sources'
    source_dir.mkdir()
    sources = []
    for record in provenance['sources']:
        path = source_dir / record['file']
        shutil.copyfile(probe.HERE / 'sources' / record['file'], path)
        require(sha(path) == record['sha256'], 'Source changed during capture')
        sources.append(evidence(run, path, 'source-' + record['file'], 'source'))
    config = dict(version=1, policy=policy, horizon=horizon,
        objective='completion-first' if policy == 'complete' else 'loss-cost',
        completion_event='All remaining hypotheses have the same response for every one of the 32 input vectors.',
        primary_goal=CRITERION, hypotheses=sorted(signatures), prior='Uniform over the 13 physical hypotheses',
        test_cost=1, loss='number of remaining hypotheses minus one', source_provenance=provenance,
        assumptions='Healthy or one gate-output net stuck at 0/1, fixed during the run; exact settled outputs; all 32 input tests available.')
    config_path = run / 'artifacts' / 'contract.json'
    write_json(config_path, config)
    sources.append(evidence(run, config_path, 'contract-source', 'source'))
    nodes = sources + [dict(COMMON, id='circuit-model', kind='construction', title='Pinned circuit and decision contract',
        content=config['assumptions'], evidence_ids=[e['id'] for e in sources], circuit_contract=config),
        dict(COMMON, id='circuit-assumptions', kind='assumption', title='Fault universe and trusted observations',
             content=config['assumptions'] + ' Prior and costs are declared choices, not measurements.')]
    descriptions = (
        ('Q-physical', 'Which unique physical hypothesis is justified?', 'A singleton candidate set supported by every recorded observation.'),
        ('Q-class', 'Which complete output-behavior class is justified?', 'The remaining set is exactly one full equivalence class over all 32 allowed inputs.'),
        ('Q-further', 'At the reporting point, can another allowed test distinguish remaining hypotheses?',
         'Yes: provide a distinguishing input and two predicted outputs. No: exhaust all 32 inputs.'))
    for ident, title, contract in descriptions:
        q = graph.question(ident, title, purpose='Keep physical identification, observable limits and stopping reasons distinct.')
        q.update(meaning=title, answer_contract=contract, assumption_ids=['circuit-assumptions'],
            expected_insight='State precisely what the retained observations and available tests justify.')
        nodes.append(q)
    action = dict(id='setup', action='Record the external circuit and diagnostic questions', skill='thinker-insight',
        operation='construct', targets=['Q0'], expected_gain='Make hypotheses, objectives and answer requirements explicit',
        cost='Authored setup', reason='Preserve the physical goal while comparing declared selection objectives',
        evidence_plan='Capture all three source descriptions and the fixed study contract')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected='setup', reason=action['reason']),
        reviews={stage: {r: dict(decision='admit', note='Authored input, source hashes and distinct question contracts; no diagnosis asserted.')
                        for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Recorded circuit, questions and assumptions.', evidence_ids=[e['id'] for e in sources],
                       skill_use=graph.skill_receipt(g, 'thinker-insight', 'construct')),
        add_nodes=nodes, update_questions=[dict(id='Q0', reason='Separate the physical goal from observable classification and further inquiry.',
            changes=dict(composition=dict(mode='custom', children=list(QUESTIONS),
                rule='The physical question governs positive goal completion; class and further-test questions explain its scope.')))])
    graph.apply(run, packet)
    return run


class Circuit:
    """Executor-only circuit simulator, evaluated forward from BENCH gates."""
    def __init__(self, circuit, fault_name):
        self.circuit = circuit
        self.fault = None if fault_name == 'healthy' else (fault_name.split('/')[0], int(fault_name[-1]))

    def observe(self, vector):
        return probe.forward(self.circuit, vector, self.fault)


class Adapter:
    def __init__(self, run):
        self.run = Path(run).resolve()
        g = read_graph(self.run)
        self.config = next(n['circuit_contract'] for n in g['nodes'] if 'circuit_contract' in n)
        sources = self.run / 'artifacts' / 'sources'
        for source in self.config['source_provenance']['sources']:
            require(sha(sources / source['file']) == source['sha256'], 'Changed circuit source')
        self.bench = probe.parse_bench((sources / 'c17.bench').read_text())
        self.reference = probe.parse_verilog((sources / 'c17.v').read_text())
        self.signatures = {f: tuple(self.response(f, v) for v in probe.VECTORS) for f in self.config['hypotheses']}
        self.model, self.initial = probe.build_model(self.signatures)
        self.goals = tuple(s for s in self.model.losses if len({self.signatures[f] for f in s}) == 1)

    def response(self, fault, vector):
        named = None if fault == 'healthy' else ('N' + fault.split('/')[0], int(fault[-1]))
        return probe.recursive(self.reference, vector, named)

    def observe_record(self, state, step, action, observed):
        require(action in self.model.actions[state], 'Unavailable or uninformative test')
        require(isinstance(observed, str) and len(observed) == 2 and set(observed) <= {'0', '1'}, 'Invalid output bits')
        vector = tuple(map(int, action.split(':')[1]))
        after = tuple(f for f in state if ''.join(map(str, self.response(f, vector))) == observed)
        require(after, 'Output contradicts every remaining hypothesis; do not invent a diagnosis')
        return dict(step=step, action=action, input=list(vector), output=observed,
                    before=list(state), after=list(after), cost=1, reward=len(state) - len(after) - 1)

    def state(self, g):
        require(next(n['circuit_contract'] for n in g['nodes'] if 'circuit_contract' in n) == self.config, 'Changed study contract')
        records = sorted([n['circuit_observation'] for n in g['nodes'] if 'circuit_observation' in n], key=lambda r: r['step'])
        state = self.initial
        for step, record in enumerate(records):
            require(step < self.config['horizon'], 'Measurement budget exceeded')
            require(record == self.observe_record(state, step, record['action'], record['output']), 'Invalid observation history')
            state = tuple(record['after'])
        reports = [n['circuit_diagnosis'] for n in g['nodes'] if 'circuit_diagnosis' in n]
        require(len(reports) <= 1, 'Duplicate diagnosis')
        if reports:
            require(reports[0]['candidates'] == list(state) and reports[0]['measurements'] == len(records), 'Stale diagnosis')
        return state, records, reports[0] if reports else None

    def planning_problem(self, g):
        state, records, _ = self.state(g)
        return PlanningProblem(self.model, state, self.config['horizon'] - len(records), 'report',
            self.config['objective'], self.config['policy'] == 'myopic', self.goals)

    def snapshot(self, g):
        state, records, report = self.state(g)
        support = ('diagnosis-claim',) if report else ()
        facts = (Fact('physical', {'answer': CRITERION}, positive=support if report and report['physical_unique'] else ()),
                 Fact('class', {'answer': 'One complete observable class at the reporting point'},
                      positive=support if report and report['class_complete'] else ()),
                 Fact('further', {'answer': 'There is a distinguishing permitted test at the reporting point'},
                      positive=support if report and report['witness'] else (),
                      negative=support if report and not report['witness'] else ()))
        operations = []
        if report is None:
            inputs = dict(state=list(state), step=len(records), contract=self.config)
            for action in sorted(self.model.actions[state]):
                operations.append(Operation(action, 'Measure c17 for input ' + action.split(':')[1],
                    'thinker-insight', 'experiment', ('Q-physical',), 'circuit-measurement', inputs, (), (), ('physical',),
                    'check', 1, 'Eliminate hypotheses inconsistent with the actual output.',
                    'Retain the measurement; independently recompute all candidate predictions.',
                    dict(progress='Checked observation', tool_failure='No admitted observation')))
            operations.append(Operation('report', 'Check and record the diagnostic stopping point',
                'thinker-establish-answer', 'establish', ('Q-physical', 'Q-class', 'Q-further'),
                'circuit-report', inputs, (), ('physical', 'class', 'further'), ('physical',), 'derive', 0,
                'Distinguish unique identification, observational limits and policy/budget stopping.',
                'Check all 32 possible tests, the exact policy decision, question statuses and evidence chain.',
                dict(progress='Checked diagnosis or unresolved diagnostic boundary', negative_result='Proved finite observational limit',
                     tool_failure='No admitted diagnosis')))
        return Study('c17-diagnosis-v1', CRITERION, ((Literal('physical'),),), facts, tuple(operations))

    def observation_result(self, record, ev):
        step = record['step']
        node = dict(COMMON, id='measurement-%d' % step, kind='construction', title='Input %s gave output %s' %
            (record['action'].split(':')[1], record['output']), content='Remaining hypotheses: ' + ', '.join(record['after']),
            evidence_ids=[ev['id']], circuit_observation=record)
        relations = [dict(id='source-%d' % step, source=node['id'], type='has_source', target=ev['id'], reason='Actual recorded output.'),
            dict(id='previous-%d' % step, source=node['id'], type='depends_on',
                 target='measurement-%d' % (step - 1) if step else 'circuit-model', reason='Retain every preceding observation.'),
            dict(id='purpose-%d' % step, source=node['id'], type='serves', target='Q-physical', reason='Constrain physical hypotheses.')]
        return Result('progress', node['title'], dict(add_nodes=[ev, node], add_relations=relations), [ev['id']])

    def diagnose(self, view):
        state, records, old = self.state(view.graph)
        require(old is None, 'Already reported')
        decision = planning_decision(self.planning_problem(view.graph), view)
        require(decision['action'] is None, 'A report cannot replace the selected measurement')
        rows, witness = [], None
        for vector in probe.VECTORS:
            predictions = {f: ''.join(map(str, self.response(f, vector))) for f in state}
            row = dict(input=list(vector), outputs=predictions)
            rows.append(row)
            if witness is None and len(set(predictions.values())) > 1:
                a = state[0]
                b = next(f for f in state if predictions[f] != predictions[a])
                witness = dict(input=list(vector), hypotheses=[a, b], outputs=[predictions[a], predictions[b]])
        complete = witness is None
        full_class = [f for f in self.initial if self.signatures[f] == self.signatures[state[0]]]
        if complete:
            require(list(state) == full_class, 'Reported class must be maximal, not an arbitrary subset')
        unique = len(state) == 1
        category = 'unique' if unique else 'observability_limit' if complete else {
            'value_stop': 'economic_stop', 'horizon_limit': 'horizon_limit', 'control_budget': 'control_budget',
            'completion_stop': 'completion_stop'}[decision['cause']]
        return dict(category=category, physical_unique=unique, class_complete=complete, candidates=list(state),
            measurements=len(records), witness=witness, all_tests=rows, decision=decision,
            physical_goal=CRITERION, complete_class=full_class if complete else None)

    def report_result(self, report, ev):
        state, count, category = report['candidates'], report['measurements'], report['category']
        evidence_ids = ['contract-source'] + ['source-' + s['file'] for s in self.config['source_provenance']['sources']] + [
            'measurement-evidence-%d' % i for i in range(count)] + [ev['id']]
        text = {'unique': 'One physical hypothesis is justified: ',
                'observability_limit': 'These physical hypotheses cannot be separated by any of the 32 allowed tests: ',
                'economic_stop': 'Further discrimination exists; the declared loss/cost policy stops with: ',
                'horizon_limit': 'The measurement horizon ended while distinguishable hypotheses remain: ',
                'control_budget': 'The control budget requires reporting while distinguishable hypotheses remain: ',
                'completion_stop': 'The declared completion/cost policy stops with unresolved distinguishable hypotheses: '}[category] + ', '.join(state)
        claim = dict(COMMON, id='diagnosis-claim', kind='claim', title='Diagnosis: ' + category,
                     content=text, status='derived', evidence_ids=evidence_ids, circuit_diagnosis=report)
        nodes = [ev, claim]
        updates = []
        for ident in ('Q0', 'Q-physical'):
            updates.append(dict(id=ident, reason=text, changes=dict(
                answer_status='answered' if report['physical_unique'] else 'partial', answer_ids=['diagnosis-claim'],
                work_status='active' if report['physical_unique'] else 'blocked' if report['class_complete'] else 'deferred')))
        updates.append(dict(id='Q-class', reason='Exhaustive output partition check.', changes=dict(
            answer_status='answered' if report['class_complete'] else 'partial', answer_ids=['diagnosis-claim'])))
        updates.append(dict(id='Q-further', reason='Concrete witness or exhaustive all-input check.', changes=dict(
            answer_status='answered_yes' if report['witness'] else 'answered_no', answer_ids=['diagnosis-claim'])))
        relations = [dict(id='diagnosis-source', source='diagnosis-claim', type='has_source', target=ev['id'],
                         reason='Independently checked final candidate set and all allowed tests.')]
        relations.extend(dict(id='diagnosis-' + q, source='diagnosis-claim', type='serves', target=q,
                              reason='Record the exact supported scope of the result.') for q in QUESTIONS)
        if report['witness']:
            witness = dict(COMMON, id='next-test-witness', kind='insight', status='derived',
                title='An informative test remains available', content=json.dumps(report['witness'], sort_keys=True), evidence_ids=evidence_ids)
            nodes.append(witness)
            relations.append(dict(id='witness-question', source=witness['id'], type='supports', target='Q-further',
                reason='Different predicted outputs distinguish two retained hypotheses.'))
        conclusions = ['diagnosis-claim'] + (['next-test-witness'] if report['witness'] else [])
        inference = dict(id='diagnostic-inference', premise_mode='all', premises=['circuit-model', 'circuit-assumptions'] + [
            'measurement-%d' % i for i in range(count)], conclusions=conclusions, evidence_ids=evidence_ids,
            rule='Intersect all measurement constraints, enumerate the 32 allowed tests, and check the immutable decision objective.')
        return Result('negative_result' if category == 'observability_limit' else 'progress', text,
            dict(add_nodes=nodes, add_relations=relations, add_inferences=[inference], update_questions=updates), [ev['id']])

    def validate(self, view, op, result):
        require(op in self.snapshot(view.graph).operations, 'Unbound diagnostic operation')
        state, records, report = self.state(view.graph)
        require(report is None and op.inputs == dict(state=list(state), step=len(records), contract=self.config), 'Stale operation input')
        evs = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evs) == 1, 'One exact result artifact is required')
        ev = evs[0]
        path = (self.run / ev['artifact']['path']).resolve()
        require(path.is_relative_to(self.run) and path.is_file(), 'Invalid evidence path')
        require(sha(path) == ev['artifact']['sha256'], 'Evidence hash mismatch')
        actual = json.loads(path.read_text())
        if op.id == 'report':
            expected = self.diagnose(view)
            expected_ev = evidence(self.run, path, 'diagnosis-evidence', 'derivation')
            expected_result = self.report_result(expected, expected_ev)
        else:
            require(len(records) < self.config['horizon'], 'Measurement horizon exhausted')
            expected = self.observe_record(state, len(records), op.id, actual['output'])
            expected_ev = evidence(self.run, path, 'measurement-evidence-%d' % len(records), 'experiment')
            expected_result = self.observation_result(expected, expected_ev)
        require(actual == expected and ev == expected_ev and result == expected_result, 'Unsupported evidence, diagnosis or question update')

    def registry(self, circuit):
        def execute(view, op, skill, workspace):
            state, records, _ = self.state(view.graph)
            if op.id == 'report':
                result = self.diagnose(view)
                path = workspace / 'diagnosis.json'
                write_json(path, result)
                return self.report_result(result, evidence(self.run, path, 'diagnosis-evidence', 'derivation'))
            vector = tuple(map(int, op.id.split(':')[1]))
            output = ''.join(map(str, circuit.observe(vector)))
            record = self.observe_record(state, len(records), op.id, output)
            path = workspace / 'observation.json'
            write_json(path, record)
            return self.observation_result(record, evidence(self.run, path, 'measurement-evidence-%d' % len(records), 'experiment'))
        registry = Registry()
        registry.register('circuit-measurement', Handler((('thinker-insight', 'experiment'),), execute, self.validate))
        registry.register('circuit-report', Handler((('thinker-establish-answer', 'establish'),), execute, self.validate))
        return registry


def build_engine(run, actual='healthy', **kwargs):
    adapter = Adapter(run)
    require(actual in adapter.initial, 'Unknown physical hypothesis')
    planner = ReportingResearchPlanner(adapter, adapter.registry(Circuit(adapter.bench, actual)))
    h = adapter.config['horizon']
    return Engine(run, planner, ResearchExecutor(planner), ResearchReviewer(planner), completion_criteria=CRITERION,
        limits=Limits(max_attempts=h + 5, max_result_revisions=0, max_unproductive_attempts=3), **kwargs)


def execute(run, actual='healthy'):
    engine_result = build_engine(run, actual).run()
    state, records, diagnosis = Adapter(run).state(read_graph(run))
    summary = dict(engine=engine_result, policy=Adapter(run).config['policy'], actual_hypothesis=actual,
        category=diagnosis['category'] if diagnosis else 'no_admitted_report', remaining=list(state),
        physical_unique=bool(diagnosis and diagnosis['physical_unique']), class_complete=bool(diagnosis and diagnosis['class_complete']),
        measurements=len(records), actions=[r['action'] for r in records], reward=12 - (len(state) - 1) - len(records),
        truth_retained=actual in state, further_test=diagnosis['witness'] if diagnosis else None,
        scope='Finite simulator and exact contracts; no hardware measurement, new Lean proof or learned research objective.')
    require(sum(r['reward'] for r in records) == summary['reward'], 'Reward telescoping failed')
    write_json(Path(run) / 'summary.json', summary)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--policy', choices=POLICIES, default='planned')
    parser.add_argument('--fault', default='healthy')
    parser.add_argument('--horizon', type=int, default=3)
    args = parser.parse_args()
    run = seed(args.out, args.policy, args.horizon)
    print(json.dumps(execute(run, args.fault), indent=2))


if __name__ == '__main__':
    main()
