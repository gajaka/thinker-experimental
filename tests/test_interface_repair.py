"""Behavioral and adversarial tests of the integrated repair path."""
import copy
from dataclasses import asdict, replace
import json
from pathlib import Path
import random
import tempfile
import unittest
from unittest.mock import patch

from examples.interface_repair.study import byte_addition, second_obstruction, seed, build_engine
from thinker.contracts import Result, ReviewContext, Skill, View
from thinker.interface_repair import (InterfaceRepairAdapter, decoder, invoke, native_request,
                                      obstructs, validate_input, validate_native)
from thinker.research import ResearchPlanner, ResearchExecutor, ResearchReviewer, preview
from thinker.store import read_graph


class InterfaceRepairTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def setup(self, data=None):
        run = self.root / str(len(list(self.root.iterdir())))
        seed(run, data or second_obstruction())
        adapter = InterfaceRepairAdapter(run)
        planner = ResearchPlanner(adapter, adapter.registry())
        g = read_graph(run)
        view = View(g, 0, {}, [], [], planner.snapshot(g)[0].criteria)
        return run, adapter, planner, view

    def actions(self, run):
        return [e['decision']['selected'] for e in json.loads((run / 'engine.json').read_text())['events']
                if e['kind'] == 'selected']

    def reports(self, run):
        return [json.loads(p.read_text()) for p in sorted((run / 'artifacts/engine').glob('*/interface-result.json'))]

    def test_real_byte_case_runs_through_shared_engine(self):
        run, adapter, _, _ = self.setup(byte_addition())
        self.assertEqual(build_engine(run).run()['status'], 'complete')
        g = read_graph(run); data, nodes, _, witnesses = adapter.state(g)
        self.assertEqual(witnesses, [['0', '256']])
        self.assertEqual(nodes['Q-interface-0']['answer_status'], 'answered_no')
        self.assertEqual(nodes['Q-interface-0-3']['answer_status'], 'answered_yes')
        self.assertEqual(nodes['Q0']['answer_status'], 'answered_yes')
        refutation = next(r for r in g['relations'] if r['type'] == 'refutes')
        self.assertEqual(nodes[refutation['target']]['kind'], 'claim')
        self.assertEqual(self.actions(run).count('check:range'), 1)
        proposals = next(r['response'] for r in self.reports(run) if r['operation']['inputs']['mode'] == 'propose')
        self.assertEqual(proposals['candidates'], [[0, 3]])
        self.assertEqual([c['blocked_by_witness'] for c in proposals['screened']], [True, True, False])
        reconstructed = {tuple(r['view']): r['target'] for r in self.reports(run)[-1]['decoder']}
        # Every actual pair, independently of the compressed 511-row domain.
        for a in range(256):
            for b in range(256):
                self.assertEqual(reconstructed[((a+b) % 256, (a+b) // 256)], a+b)
        self.assertEqual(len(data['rows']), 511)

    def test_first_witness_does_not_certify_proposal(self):
        run, adapter, _, _ = self.setup()
        self.assertEqual(build_engine(run).run()['status'], 'complete')
        _, nodes, _, witnesses = adapter.state(read_graph(run))
        self.assertEqual(witnesses, [['0', '1'], ['0', '2']])
        self.assertEqual(nodes['Q-interface-0-1']['answer_status'], 'answered_no')
        self.assertEqual(nodes['Q-interface-0-1-2']['answer_status'], 'answered_yes')
        journal = json.loads((run / 'journal.json').read_text())
        for event in journal['events']:
            for n in event.get('add_nodes', []):
                if 'interface_columns' in n:
                    self.assertEqual(n['answer_status'], 'open')
                    self.assertEqual(n['answer_ids'], [])

    def test_independent_support_and_goal_meaning_survive_repair(self):
        run, _, _, view = self.setup()
        original = next(n for n in view.graph['nodes'] if n['id'] == 'Q0')
        stop = lambda: any('interface_witness' in n for n in read_graph(run)['nodes'])
        self.assertEqual(build_engine(run, stop).run()['status'], 'paused')
        middle = {n['id']: n for n in read_graph(run)['nodes']}
        independent = middle['Q-range']['answer_ids'][:]
        self.assertEqual(middle['Q0']['answer_status'], 'open')
        self.assertEqual(build_engine(run).run(resume=True)['status'], 'complete')
        final = {n['id']: n for n in read_graph(run)['nodes']}
        self.assertEqual(final['Q-range']['answer_ids'], independent)
        for k in ('meaning', 'purpose', 'context', 'assumption_ids', 'answer_contract'):
            self.assertEqual(final['Q0'][k], original[k])
        for ident in independent:
            self.assertEqual(final[ident], middle[ident])

    def test_exhausted_language_leaves_goal_open(self):
        data = second_obstruction(); data['features'] = data['features'][:1]
        for row in data['rows']: row['features'] = row['features'][:1]
        run, _, _, _ = self.setup(data)
        result = build_engine(run).run()
        self.assertEqual(result['status'], 'partial')
        self.assertIn('not global impossibility', result['reason'])
        nodes = {n['id']: n for n in read_graph(run)['nodes']}
        self.assertEqual(nodes['Q0']['answer_status'], 'open')
        self.assertEqual(nodes['Q-interface-0']['answer_status'], 'answered_no')

    def test_tool_failure_does_not_become_refutation(self):
        run, _, _, _ = self.setup()
        real = invoke
        def fail_check(request):
            if request['mode'] == 'check': raise TimeoutError('simulated worker timeout')
            return real(request)
        with patch('thinker.interface_repair.invoke', side_effect=fail_check):
            self.assertEqual(build_engine(run).run()['status'], 'partial')
        g = read_graph(run)
        self.assertFalse(any('interface_witness' in n for n in g['nodes']))
        self.assertFalse(any(a.startswith('repair:') for a in self.actions(run)))

    def test_alternative_route_can_complete_after_other_route_fails(self):
        data = second_obstruction()
        data['features'] = [dict(id='constant', cost=1), dict(id='complete_field', cost=1)]
        for row in data['rows']: row['features'] = [0, row['target']]
        data['seed_columns'] = [[0], [1]]
        run, _, _, _ = self.setup(data)
        self.assertEqual(build_engine(run).run()['status'], 'complete')
        nodes = {n['id']: n for n in read_graph(run)['nodes']}
        self.assertEqual(nodes['Q-interface-0']['answer_status'], 'answered_no')
        self.assertEqual(nodes['Q-interface-1']['answer_status'], 'answered_yes')
        self.assertEqual(nodes['Q0']['answer_status'], 'answered_yes')

    def test_stale_worker_report_and_changed_model_are_rejected(self):
        run, adapter, planner, view = self.setup()
        plan = planner.decide(view); action = next(a for a in plan.candidates if a['id'] == plan.selected)
        _, _, op = planner.operation(view, action)
        workspace = run / 'artifacts/test-worker'; workspace.mkdir()
        raw = adapter.execute(view, op, None, workspace)
        path = workspace / 'interface-result.json'; record = json.loads(path.read_text())
        changed = copy.deepcopy(view.graph); changed['revision'] += 1
        with self.assertRaisesRegex(ValueError, 'Stale'):
            adapter.result(changed, op, record, path)
        record['model'] = 'wrong'
        with self.assertRaisesRegex(ValueError, 'Stale'):
            adapter.result(view.graph, op, record, path)
        self.assertEqual(raw.outcome, 'progress')

    def test_unresolved_result_cannot_assert_success(self):
        run, _, planner, view = self.setup()
        plan = planner.decide(view); action = next(a for a in plan.candidates if a['id'] == plan.selected)
        skill = Skill(action['skill'], action['operation'], '', {}, {}, '')
        workspace = run / 'artifacts/test-worker'; workspace.mkdir()
        result = ResearchExecutor(planner).execute(view, action, skill, workspace)
        context = ReviewContext('after', view, asdict(plan), skill, replace(result, outcome='inconclusive'))
        self.assertEqual(ResearchReviewer(planner).assess('justification', '', context).decision, 'revise')

    def test_candidate_order_is_not_a_script(self):
        _, _, planner, view = self.setup()
        study = planner.adapter.snapshot(view.graph)
        expected = planner.decide(view).selected
        with patch.object(planner.adapter, 'snapshot', return_value=replace(study, operations=tuple(reversed(study.operations)))):
            self.assertEqual(planner.decide(view).selected, expected)

    def test_forged_native_positive_and_witness_are_rejected(self):
        data = second_obstruction(); request = native_request(data, 'check', [0])
        reply = invoke(request)
        forged = dict(reply, status='established', sufficient=True, witness=None, witness_valid=None)
        with self.assertRaisesRegex(ValueError, 'sufficiency'):
            validate_native(data, request, forged)
        for witness in [['outside', '1'], ['0', '0']]:
            with self.assertRaises(ValueError):
                validate_native(data, request, dict(reply, witness=witness))

    def test_source_and_native_contract_rejections(self):
        data = second_obstruction()
        for change in [dict(seed_columns=[[0,0]]), dict(seed_columns=[[True]]), dict(rows=[]),
                       dict(target_bound=True), dict(seed_columns=[[9]])]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate_input(dict(data, **change))
        request = native_request(data, 'check', [0])
        for change in [dict(rows=[]), dict(columns=[0,0]), dict(columns=[3]),
                       dict(mode='assume'), dict(witnesses=[['0','missing']]), dict(width=2)]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                invoke(dict(request, **change))

    def test_no_counterexample_means_no_repair(self):
        data = second_obstruction()
        for row in data['rows']: row['target'] = 1
        run, _, _, _ = self.setup(data)
        self.assertEqual(build_engine(run).run()['status'], 'complete')
        self.assertFalse(any(a.startswith('repair:') for a in self.actions(run)))


if __name__ == '__main__':
    unittest.main()
