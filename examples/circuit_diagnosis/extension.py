"""Let a checked output obstruction open, solve and execute a sensor question."""
import argparse
from dataclasses import replace
from fractions import Fraction
import json
from pathlib import Path

from thinker import Engine, Limits
from thinker.contracts import Result
from thinker.expanding_planner import ExpandingResearchPlanner
from thinker.observation_design import design_observations, check_design
from thinker.planned_reporting import PlanningProblem, planning_decision
from thinker.research import Fact, Handler, Literal, Operation, ResearchExecutor, ResearchReviewer, require
from thinker.store import graph, read_graph
from . import probe, study
from .observations import catalogue, measurement_model, signals, fault_tuple

COMMON = dict(context='C-probe', origin='Computed observation-extension study')


def seed(run, available=None, installation_budget=2, probe_horizon=2, costs=None, horizon=3):
    bench, _, _ = probe.load()
    internal = sorted(out for out, _, _ in bench[2] if out not in bench[1])
    available = internal if available is None else sorted(available)
    costs = {w: 1 for w in internal} if costs is None else costs
    require(type(probe_horizon) is int and 0 <= probe_horizon <= 5, 'Invalid probe horizon')
    # Validate without choosing a sensor or seeing the simulator's actual fault.
    catalogue(bench, ('healthy',), available, costs, installation_budget)
    require(installation_budget >= 0 and all(type(c) is int and c >= 0 for c in costs.values()), 'Invalid installation costs')
    run = study.seed(run, 'complete', horizon, max_steps=horizon + probe_horizon + 12)
    config = dict(available=available, costs=costs, installation_budget=installation_budget, probe_horizon=probe_horizon,
        generator='Every gate-output wire that is not a primary output, crossed with every Boolean input vector.',
        assumption='Declared simulator capability: exact, non-invasive reads of the available internal wires; '
                   'installing a sensor does not change the circuit or its fixed fault. Hardware access is not established.',
        objective='Separate all remaining hypotheses at minimum installation cost within the declared installation budget; '
                  'then maximize physical completion probability and minimize expected measurement count within the probe horizon.')
    path = run / 'artifacts' / 'probe-contract.json'
    study.write_json(path, config)
    ev = study.evidence(run, path, 'probe-contract-evidence', 'source')
    assumption = dict(study.COMMON, id='probe-access-contract', kind='assumption', title='Permitted optional probe access',
        content=config['assumption'], evidence_ids=[ev['id']], probe_contract=config)
    g = read_graph(run)
    action = dict(id='probe-contract', action='Declare optional measurement capabilities and separate budgets',
        skill='thinker-assumptions', operation='inspect_context', targets=['Q-physical'],
        expected_gain='Expose conditional access before it is used', cost='Authored setup',
        reason='No winning sensor or new question is supplied in the initial graph', evidence_plan='Immutable capability contract')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected=action['id'], reason=action['reason']),
        reviews={stage: {r: dict(decision='admit', note='Authored capability assumptions; no diagnosis, design or probe result asserted.')
                        for r in graph.RIDERS} for stage in ('before', 'after')},
        execution=dict(outcome='progress', summary='Optional simulator capabilities declared.', evidence_ids=[ev['id']],
                       skill_use=graph.skill_receipt(g, action['skill'], action['operation'])), add_nodes=[ev, assumption])
    graph.apply(run, packet)
    return run


class Adapter(study.Adapter):
    def __init__(self, run):
        super().__init__(run)
        self.access = self.record(read_graph(run), 'probe_contract')
        self._models = {}

    @staticmethod
    def record(g, key):
        records = [n[key] for n in g['nodes'] if key in n]
        require(len(records) <= 1, 'Duplicate extension record: ' + key)
        return records[0] if records else None

    def problem(self, state, reference=False):
        evaluator = None
        if reference:
            def evaluator(h, v, wires):
                fault = fault_tuple(h)
                fault = None if fault is None else ('N' + fault[0], fault[1])
                net = (self.reference[0], tuple('N' + w for w in wires), self.reference[2])
                return probe.recursive(net, v, fault)
        return catalogue(self.bench, state, self.access['available'], self.access['costs'],
                         self.access['installation_budget'], evaluator)

    def extension_state(self, g):
        require(self.record(g, 'probe_contract') == self.access, 'Changed probe contract')
        state, _, base_report = self.state(g)
        design = self.record(g, 'probe_design')
        activated = self.record(g, 'probe_activation')
        records = sorted([n['probe_observation'] for n in g['nodes'] if 'probe_observation' in n], key=lambda r: r['step'])
        if records or activated:
            require(design is not None and design['selected'] is not None, 'Probes require an admitted feasible design')
        if records:
            require(activated is not None, 'No observations before access activation')
        if design and design['selected']:
            model, _, predictions = self.model_for(state, design)
            for i, rec in enumerate(records):
                require(i < self.access['probe_horizon'], 'Exceeded probe measurement horizon')
                expected = self.observation(state, i, rec['action'], rec['output'], model, predictions)
                require(rec == expected, 'Invalid probe observation history')
                state = tuple(rec['after'])
        final = self.record(g, 'probe_final')
        if final:
            require(final['remaining'] == list(state), 'Stale final extension result')
        return state, records, base_report, design, activated, final

    def model_for(self, state, design):
        key = (tuple(state), tuple(design['selected']['sensors']))
        if key not in self._models:
            self._models[key] = measurement_model(self.problem(state, reference=True), key[1])
        return self._models[key]

    def planning_problem(self, g):
        state, records, report, design, active, final = self.extension_state(g)
        if report is None:
            return super().planning_problem(g)
        if active and not final:
            base = tuple(report['candidates'])
            model, _, _ = self.model_for(base, design)
            goals = tuple(s for s in model.losses if len(s) == 1)
            # Feasible design guarantees singleton states are reachable, but a
            # finite horizon may still prevent executing enough measurements.
            return PlanningProblem(model, state, self.access['probe_horizon'] - len(records),
                                   'probe-report', 'completion-first', goals=goals)
        return None

    def snapshot(self, g):
        base = super().snapshot(g)
        state, records, report, design, active, final = self.extension_state(g)
        if report is None or report['physical_unique']:
            return base
        facts = list(base.facts)
        if final and final['physical_unique']:
            facts[0] = replace(facts[0], positive=facts[0].positive + ('probe-transfer',))
        opened = self.record(g, 'probe_question')
        ops = []
        def operation(ident, title, skill, method, targets, kind, resolves=(), requires=(), cost=0):
            return Operation(ident, title, skill, method, tuple(targets), 'probe-extension',
                dict(candidates=list(state), step=len(records), access=self.access), tuple(requires), tuple(resolves),
                ('physical',), kind, cost, title,
                'Recompute the exact finite contract, reference predictions, graph scope and evidence artifact.',
                dict(progress='Checked step with explicit scope', negative_result='Checked finite or budget limitation',
                     tool_failure='No supported result'))
        if report['category'] != 'observability_limit':
            # A horizon stop is not a reason to invent new observations.
            return replace(base, facts=tuple(facts), operations=())
        if not opened:
            ops.append(operation('open-observation-question', 'Open a question from the checked observational obstruction',
                'thinker-question-explore', 'open_from_insight', ['diagnosis-claim'], 'expand'))
        else:
            facts += [Fact('probe-design', {'answer': 'A permitted, affordable sensor set separates this observed class.'},
                           positive=('probe-design-claim',) if design and design['selected'] else (),
                           negative=('probe-design-claim',) if design and not design['selected'] else ()),
                      Fact('probe-access', {'answer': 'Selected probes are activated under the declared simulator access contract.'},
                           positive=('probe-activation-claim',) if active else ())]
            if final:
                pass
            elif design is None:
                ops.append(operation('design-observations', 'Generate all topology-derived candidates and check the cheapest sufficient set',
                    'thinker-insight', 'derive', ['Q-probe-design'], 'derive', ['probe-design']))
            elif design['selected'] and not active and self.access['probe_horizon'] == 0:
                ops.append(operation('probe-budget-report', 'Record that no probe measurement is budgeted; do not install sensors',
                    'thinker-justification', 'review_evidence', ['Q-probe-identify'], 'derive'))
            elif design['selected'] and not active:
                ops.append(operation('activate-probes', 'Record the additional access assumption and charge installation',
                    'thinker-assumptions', 'inspect_context', ['Q-probe-identify'], 'derive', ['probe-access'], [Literal('probe-design')],
                    int(Fraction(design['selected']['cost']))))
            elif active and not final:
                model, _, _ = self.model_for(tuple(report['candidates']), design)
                for action in sorted(model.actions[state]):
                    ops.append(operation(action, 'Measure selected internal wires for input ' + action.split(':')[1],
                        'thinker-insight', 'experiment', ['Q-probe-identify'], 'check', requires=[Literal('probe-access')], cost=1))
                ops.append(operation('probe-report', 'Check whether the new observations establish physical uniqueness',
                    'thinker-establish-answer', 'establish', ['Q-probe-identify'], 'derive', ['physical'], [Literal('probe-access')]))
        return replace(base, facts=tuple(facts), operations=tuple(ops))

    def frame(self, g):
        _, _, report = self.state(g)
        require(report is not None and report['category'] == 'observability_limit', 'Need a checked observation obstruction')
        require(len(report['candidates']) > 1, 'No open distinction')
        # Check every currently permitted test before claiming inadequacy.
        problem = self.problem(tuple(report['candidates']), reference=True)
        require(len(set(problem.baseline.values())) == 1, 'An original test still distinguishes the hypotheses')
        return dict(candidates=report['candidates'], obstruction='diagnosis-claim',
            question='Which permitted additional observations can distinguish ' + ' versus '.join(report['candidates']) + '?',
            preserves='Original physical hypothesis universe and every original measurement.',
            changes='Optional internal access under the previously declared capability contract.',
            obligation='Check all generated candidates and costs; then execute an actual simulated measurement.')

    @staticmethod
    def observation(state, step, action, output, model, predictions):
        require(action in model.actions[state], 'Unavailable probe test')
        q = action.split(':')[1]
        after = tuple(h for h in state if predictions[q][h] == output)
        require(after, 'Probe output contradicts the entire retained model')
        return dict(step=step, action=action, output=output, before=list(state), after=list(after), cost=1)

    def compute(self, view, op, observed=None, reference=False):
        state, records, report, design, active, final = self.extension_state(view.graph)
        if op.id == 'open-observation-question':
            return self.frame(view.graph)
        if op.id == 'design-observations':
            p = self.problem(state, reference=reference)
            value = design_observations(p)
            check_design(p, value)
            return value
        if op.id == 'activate-probes':
            require(design and design['selected'], 'No admissible sensor set')
            check_design(self.problem(state, reference=True), design)
            return dict(sensors=design['selected']['sensors'], installation_cost=design['selected']['cost'],
                        capability=self.access['assumption'], domain='C-probe', physical_measurement=False)
        if op.id == 'probe-budget-report':
            require(self.access['probe_horizon'] == 0 and active is None, 'Not a zero measurement budget')
            return dict(physical_unique=False, remaining=list(state), measurements=0,
                        decision=dict(cause='horizon_limit', action=None), category='horizon_limit',
                        original_obstruction_retained=True, conditional_on=self.access['assumption'])
        if op.id == 'probe-report':
            decision = planning_decision(self.planning_problem(view.graph), view)
            require(decision['action'] is None, 'Cannot report instead of the selected probe')
            return dict(physical_unique=len(state) == 1, remaining=list(state), measurements=len(records), decision=decision,
                        category='unique_with_probes' if len(state) == 1 else decision['cause'],
                        original_obstruction_retained=True, conditional_on=self.access['assumption'])
        model, _, predictions = self.model_for(tuple(report['candidates']), design)
        require(len(records) < self.access['probe_horizon'], 'Probe horizon exhausted')
        return self.observation(state, len(records), op.id, observed, model, predictions)

    def extension_result(self, op, value, ev):
        nodes, relations, inferences, updates, contexts = [ev], [], [], [], []
        def relation(ident, a, kind, b, why):
            relations.append(dict(id=ident, source=a, type=kind, target=b, reason=why))
        def claim(ident, title, key, premises):
            nodes.append(dict(COMMON, id=ident, kind='claim', title=title, content=json.dumps(value, sort_keys=True),
                              status='derived', evidence_ids=[ev['id']], **{key: value}))
            inferences.append(dict(id=ident + '-inference', premise_mode='all', premises=premises, conclusions=[ident],
                evidence_ids=[ev['id']], rule='Check the exact deterministic model, declared access and recorded evidence.',
                context_bridge='Original circuit, fault universe and observations persist; new internal access is an explicit conditional assumption.'))
            relation(ident + '-source', ident, 'has_source', ev['id'], 'Retain the checked artifact.')
        def update(q, status, answer, work='active'):
            updates.append(dict(id=q, reason='Checked observation-extension result with explicit scope.',
                                changes=dict(answer_status=status, answer_ids=[answer], work_status=work)))
        outcome = 'progress'
        if op.id == 'open-observation-question':
            contexts.append(dict(id='C-probe', description=self.access['assumption'] + ' Original outputs-only obstruction remains in C0.'))
            nodes.append(dict(COMMON, id='probe-assumption', kind='assumption', title='Conditional internal measurement semantics',
                              content=self.access['assumption'], evidence_ids=['probe-contract-evidence']))
            for ident, title, contract in (
                ('Q-probe', value['question'], 'Combine a justified feasible design with measurements sufficient for unique identification.'),
                ('Q-probe-design', 'Which affordable available sensors separate the remaining hypotheses?',
                 'An exact minimum-cost set with witnesses, or a scoped catalogue/access/budget limitation.'),
                ('Q-probe-identify', 'Which physical hypothesis remains after using the admitted probes?',
                 'A singleton supported by original and newly obtained observations, conditional on probe semantics.')):
                q = graph.question(ident, title, purpose='Resolve the concrete distinction left open by the original measurements.')
                q.update(context='C-probe', meaning=title, answer_contract=contract, assumption_ids=['probe-assumption'],
                    expected_insight='Identify whether additional observations can improve the original answer.',
                    interest=dict(level='high', reason='A checked observational obstruction leaves the original physical goal unresolved.',
                                  revisit_when='Sensor search fails, access changes, costs exceed budget, or the physical question is resolved.'))
                if ident == 'Q-probe':
                    q['probe_question'] = value
                    q['composition'] = dict(mode='custom', children=['Q-probe-design', 'Q-probe-identify'],
                        rule='Design feasibility alone cannot identify the physical case; actual observations are required.')
                nodes.append(q)
            relation('obstruction-opens-question', 'diagnosis-claim', 'opens', 'Q-probe', 'Computed from a verified indistinguishable class.')
            relation('probe-serves-original', 'Q-probe', 'serves', 'Q-physical', 'Retain the goal and explicitly enlarge observation capabilities.')
            updates.append(dict(id='Q-physical', reason='Open a conditional route without erasing the outputs-only obstruction.',
                changes=dict(work_status='active', composition=dict(mode='custom', children=['Q-probe'],
                    rule='A checked conditional transfer is required to use new observations for the original physical goal.'))))
        elif op.id == 'design-observations':
            claim('probe-design-claim', 'Observation design: ' + value['status'], 'probe_design', ['diagnosis-claim', 'probe-assumption'])
            update('Q-probe-design', 'answered', 'probe-design-claim')
            relation('design-serves-question', 'probe-design-claim', 'serves', 'Q-probe-design', 'Exact catalogue-relative design answer.')
            if not value['selected']:
                outcome = 'negative_result'
                update('Q-probe', 'answered_no', 'probe-design-claim', 'blocked')
                updates.append(dict(id='Q-probe-identify', reason='No feasible complete design in this catalogue and budget.',
                                    changes=dict(work_status='blocked')))
        elif op.id == 'activate-probes':
            claim('probe-activation-claim', 'Activate declared simulator access', 'probe_activation', ['probe-design-claim', 'probe-assumption'])
        elif op.id in ('probe-report', 'probe-budget-report'):
            premises = ['probe-design-claim', 'diagnosis-claim'] + (['probe-activation-claim'] if op.id == 'probe-report' else ['probe-assumption']) + ['probe-observation-%d' % i for i in range(value['measurements'])]
            claim('probe-final-claim', 'Extended diagnosis: ' + value['category'], 'probe_final', premises)
            status = 'answered' if value['physical_unique'] else 'partial'
            update('Q-probe-identify', status, 'probe-final-claim')
            update('Q-probe', status, 'probe-final-claim')
            if value['physical_unique']:
                nodes.append(dict(study.COMMON, id='probe-transfer', kind='claim', title='Conditional physical identification', status='derived',
                    content='Unique physical hypothesis ' + value['remaining'][0] + ' under the declared extra probe access. '
                            'The original outputs-only obstruction remains valid.', evidence_ids=[ev['id']]))
                inferences.append(dict(id='probe-transfer-inference', premise_mode='all',
                    premises=['probe-final-claim', 'probe-access-contract', 'circuit-assumptions'], conclusions=['probe-transfer'],
                    evidence_ids=[ev['id']], rule='Transfer the singleton to the unchanged physical hypothesis universe.',
                    context_bridge='The original goal permits explicitly declared probe access. Preserve fixed faults, exact non-invasive reads and all old observations.'))
                update('Q-physical', 'answered_conditionally', 'probe-transfer')
                update('Q0', 'answered_conditionally', 'probe-transfer')
        else:
            ident = 'probe-observation-%d' % value['step']
            nodes.append(dict(COMMON, id=ident, kind='construction', title=op.id + ' observed ' + value['output'],
                content='Remaining: ' + ', '.join(value['after']), evidence_ids=[ev['id']], probe_observation=value))
            relation(ident + '-previous', ident, 'depends_on',
                     'probe-observation-%d' % (value['step'] - 1) if value['step'] else 'probe-activation-claim', 'Preserve every observation and access dependency.')
            relation(ident + '-purpose', ident, 'serves', 'Q-probe-identify', 'An observation, not a predicted outcome, filters hypotheses.')
        delta = dict(add_nodes=nodes)
        for name, items in [('add_relations', relations), ('add_inferences', inferences), ('update_questions', updates), ('add_contexts', contexts)]:
            if items:
                delta[name] = items
        return Result(outcome, op.title, delta, [ev['id']])

    def validate_extension(self, view, op, result):
        require(op in self.snapshot(view.graph).operations, 'Stale extension operation')
        evs = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evs) == 1, 'Need one result artifact')
        ev = evs[0]
        path = (self.run / ev['artifact']['path']).resolve()
        require(path.is_relative_to(self.run) and path.is_file() and study.sha(path) == ev['artifact']['sha256'], 'Invalid artifact')
        actual = json.loads(path.read_text())
        expected = self.compute(view, op, actual.get('output'), reference=True)
        expected_ev = study.evidence(self.run, path, 'extension-evidence-' + op.id.replace(':', '-'),
                                     'experiment' if op.id.startswith('probe:') else 'derivation')
        expected_ev['context'] = 'C-probe'
        require(actual == expected and result == self.extension_result(op, expected, expected_ev), 'Unsupported extension evidence or graph change')

    def registry(self, circuit):
        registry = super().registry(circuit)
        def execute(view, op, skill, workspace):
            observed = None
            if op.id.startswith('probe:'):
                _, _, _, design, active, _ = self.extension_state(view.graph)
                require(active is not None, 'Access was not activated')
                vector = tuple(map(int, op.id.split(':')[1]))
                values = signals(circuit.circuit, vector, circuit.fault)
                observed = ''.join(str(values[w]) for w in design['selected']['sensors'])
            value = self.compute(view, op, observed)
            path = workspace / 'extension.json'
            study.write_json(path, value)
            ev = study.evidence(self.run, path, 'extension-evidence-' + op.id.replace(':', '-'),
                                'experiment' if observed is not None else 'derivation')
            ev['context'] = 'C-probe'
            return self.extension_result(op, value, ev)
        registry.register('probe-extension', Handler((('thinker-question-explore', 'open_from_insight'),
            ('thinker-insight', 'derive'), ('thinker-insight', 'experiment'), ('thinker-assumptions', 'inspect_context'),
            ('thinker-justification', 'review_evidence'), ('thinker-establish-answer', 'establish')), execute, self.validate_extension))
        return registry


def execute(run, actual='healthy'):
    adapter = Adapter(run)
    require(actual in adapter.initial, 'Unknown physical case')
    planner = ExpandingResearchPlanner(adapter, adapter.registry(study.Circuit(adapter.bench, actual)))
    limit = adapter.config['horizon'] + adapter.access['probe_horizon'] + 10
    result = Engine(run, planner, ResearchExecutor(planner), ResearchReviewer(planner), completion_criteria=study.CRITERION,
        limits=Limits(max_attempts=limit, max_result_revisions=0, max_unproductive_attempts=3)).run()
    state, records, report, design, active, final = adapter.extension_state(read_graph(run))
    summary = dict(engine=result, actual_hypothesis=actual, remaining=list(state), truth_retained=actual in state,
        original_category=report['category'] if report else None, generated_question=bool(adapter.record(read_graph(run), 'probe_question')),
        design_status=design['status'] if design else None, sensors=design['selected']['sensors'] if design and design['selected'] else [],
        installation_cost=active['installation_cost'] if active else '0', probe_measurements=len(records),
        original_measurements=report['measurements'] if report else 0, category=final['category'] if final else report['category'] if report else 'unreported',
        scope='Conditional finite-model diagnosis with generated sensor search; no hardware or new Lean proof.')
    study.write_json(Path(run) / 'summary.json', summary)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--fault', default='10/sa0')
    parser.add_argument('--available', help='Comma-separated accessible internal wires; an empty string allows none')
    parser.add_argument('--installation-budget', type=int, default=2)
    parser.add_argument('--probe-horizon', type=int, default=2)
    args = parser.parse_args()
    run = seed(args.out, None if args.available is None else tuple(filter(None, args.available.split(','))),
               args.installation_budget, args.probe_horizon)
    print(json.dumps(execute(run, args.fault), indent=2))


if __name__ == '__main__':
    main()
