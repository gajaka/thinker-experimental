"""Goal scope, checked stopping, objective separation and adversarial artifacts."""
import copy
from dataclasses import asdict, replace
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from thinker.completion_mdp import CompletionPlanner
from thinker.contracts import ReviewContext, Skill, View
from thinker.mdp import Action, FiniteMDP, Outcome
from thinker.planned_reporting import ReportingResearchPlanner
from thinker.research import ResearchExecutor, ResearchReviewer
from thinker.store import read_graph
from examples.circuit_diagnosis import probe
from examples.circuit_diagnosis.study import Adapter, Circuit, CRITERION, build_engine, execute, seed, sha, write_json


class CompletionPlanningTests(unittest.TestCase):
    def test_completion_precedes_cost(self):
        m = FiniteMDP({'s': 1, 'done': 0}, {'s': {'finish': Action(F(1000), (Outcome(F(1), 'done', 'ok'),))}, 'done': {}})
        d = CompletionPlanner(m, ('done',)).decide('s', 1)
        self.assertEqual((d.action, d.probability, d.cost), ('finish', 1, 1000))

    def test_stopping_and_invalid_goals(self):
        m = FiniteMDP({'s': 1, 'g': 0}, {'s': {}, 'g': {}})
        p = CompletionPlanner(m, ('g',))
        self.assertEqual(p.decide('s', 0).probability, 0)
        self.assertEqual(p.decide('g', 0).probability, 1)
        self.assertIsNone(p.decide('s', 4).action)
        for goals in ((), ('missing',)):
            with self.assertRaises(ValueError):
                CompletionPlanner(m, goals)
        with self.assertRaises(ValueError):
            p.decide('s', -1)

    def test_exact_completion_dp_against_all_policy_trees(self):
        m = FiniteMDP({'s': 2, 't': 1, 'g': 0}, {
            's': {'direct': Action(F(4), (Outcome(F(1), 'g', 'ok'),)),
                  'risk': Action(F(1), (Outcome(F(1, 2), 'g', 'ok'), Outcome(F(1, 2), 't', 'later')))},
            't': {'finish': Action(F(1), (Outcome(F(1), 'g', 'ok'),))}, 'g': {}})
        def enumerate_policies(state, h):
            values = {(F(int(state == 'g')), F(0))}
            if h and state != 'g':
                for action in m.actions[state].values():
                    for children in product(*(enumerate_policies(o.target, h - 1) for o in action.outcomes)):
                        probability = sum(o.probability * child[0] for o, child in zip(action.outcomes, children))
                        cost = action.cost + sum(o.probability * child[1] for o, child in zip(action.outcomes, children))
                        values.add((probability, cost))
            return values
        planner = CompletionPlanner(m, ('g',))
        for state in m.losses:
            for horizon in range(4):
                expected = max(enumerate_policies(state, horizon), key=lambda v: (v[0], -v[1]))
                d = planner.decide(state, horizon)
                self.assertEqual((d.probability, d.cost), expected)

    def test_circuit_completion_cost_matches_independent_partition_solver(self):
        _, signatures, _ = probe.load()
        model, initial = probe.build_model(signatures)
        goals = tuple(s for s in model.losses if len({signatures[f] for f in s}) == 1)
        d = CompletionPlanner(model, goals).decide(initial, 3)
        self.assertEqual(d.probability, 1)
        self.assertEqual(d.cost, probe.minimum_diagnostic_tests(signatures, initial))
        self.assertEqual(d.cost, F(27, 13))


class CircuitEngineTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def setup_case(self, policy='planned', horizon=3, actual='healthy'):
        run = seed(self.root / str(len(list(self.root.iterdir()))), policy, horizon)
        adapter = Adapter(run)
        planner = ReportingResearchPlanner(adapter, adapter.registry(Circuit(adapter.bench, actual)))
        return run, adapter, planner, View(read_graph(run), 0, {}, [], [], CRITERION)

    def result(self, run, planner, view):
        plan = planner.decide(view)
        action = next(c for c in plan.candidates if c['id'] == plan.selected)
        skill = Skill(action['skill'], action['operation'], '', {}, {}, '')
        workspace = run / 'artifacts' / 'unit'
        workspace.mkdir()
        result = ResearchExecutor(planner).execute(view, action, skill, workspace)
        return ReviewContext('after', view, asdict(plan), skill, result), workspace

    def test_unique_identification_completes_original_goal(self):
        run, _, _, _ = self.setup_case()
        result = execute(run)
        self.assertEqual(result['category'], 'unique')
        self.assertEqual(result['engine']['status'], 'complete')
        nodes = {n['id']: n for n in read_graph(run)['nodes']}
        self.assertEqual(nodes['Q0']['answer_status'], 'answered')
        self.assertEqual(nodes['Q-further']['answer_status'], 'answered_no')

    def test_observable_limit_is_not_physical_uniqueness(self):
        run, _, _, _ = self.setup_case(actual='10/sa0')
        result = execute(run, '10/sa0')
        self.assertEqual(result['category'], 'observability_limit')
        self.assertEqual(result['remaining'], ['10/sa0', '22/sa1'])
        self.assertEqual(result['engine']['status'], 'partial')
        nodes = {n['id']: n for n in read_graph(run)['nodes']}
        self.assertEqual(nodes['Q-physical']['answer_status'], 'partial')
        self.assertEqual(nodes['Q-class']['answer_status'], 'answered')
        self.assertEqual(nodes['Q-further']['answer_status'], 'answered_no')
        self.assertEqual(len(nodes['diagnosis-claim']['circuit_diagnosis']['all_tests']), 32)

    def test_economic_stop_has_a_real_counterexample_to_impossibility(self):
        run, _, _, _ = self.setup_case(actual='11/sa0')
        result = execute(run, '11/sa0')
        self.assertEqual(result['category'], 'economic_stop')
        self.assertEqual(result['further_test'], dict(input=[0, 0, 0, 0, 1], hypotheses=['11/sa0', '16/sa1'], outputs=['00', '01']))
        self.assertFalse(result['class_complete'])
        nodes = {n['id']: n for n in read_graph(run)['nodes']}
        self.assertEqual(nodes['Q-further']['answer_status'], 'answered_yes')
        self.assertIn('next-test-witness', nodes)

    def test_completion_objective_executes_the_missing_test(self):
        run, _, _, _ = self.setup_case('complete', actual='11/sa0')
        result = execute(run, '11/sa0')
        self.assertEqual(result['actions'][-1], 'test:00001')
        self.assertEqual(result['remaining'], ['11/sa0'])
        self.assertEqual(result['engine']['status'], 'complete')

    def test_zero_budget_still_records_unresolved_questions(self):
        run, _, _, _ = self.setup_case(horizon=0)
        result = execute(run)
        self.assertEqual(result['category'], 'horizon_limit')
        self.assertEqual(result['measurements'], 0)
        self.assertEqual(result['engine']['status'], 'partial')
        self.assertIsNotNone(result['further_test'])

    def test_unobserved_fault_cannot_leak_into_planning(self):
        run, a, p, view = self.setup_case(actual='healthy')
        other = ReportingResearchPlanner(a, a.registry(Circuit(a.bench, '11/sa0')))
        with patch.object(Circuit, 'observe', side_effect=AssertionError('Planner must not query the hidden circuit')):
            self.assertEqual(p.decide(view), other.decide(view))

    def test_domain_cannot_report_before_planner_selects_reporting(self):
        _, a, _, view = self.setup_case()
        with self.assertRaisesRegex(ValueError, 'cannot replace'):
            a.diagnose(view)

    def test_evidence_and_question_status_tampering_are_rejected(self):
        run, _, p, view = self.setup_case(horizon=0)
        context, workspace = self.result(run, p, view)
        reviewer = ResearchReviewer(p)
        self.assertEqual(reviewer.assess('justification', '', context).decision, 'admit')
        wrong = copy.deepcopy(context.result)
        next(n for n in wrong.delta['add_nodes'] if n['id'] == 'diagnosis-claim')['circuit_diagnosis']['physical_unique'] = True
        self.assertEqual(reviewer.assess('justification', '', replace(context, result=wrong)).decision, 'revise')
        wrong = copy.deepcopy(context.result)
        wrong.delta['update_questions'][0]['changes']['answer_status'] = 'answered'
        self.assertEqual(reviewer.assess('question', '', replace(context, result=wrong)).decision, 'revise')
        (workspace / 'diagnosis.json').write_text('{}')
        self.assertEqual(reviewer.assess('justification', '', context).decision, 'revise')

    def test_false_measurement_filter_is_rejected(self):
        run, _, p, view = self.setup_case()
        context, _ = self.result(run, p, view)
        wrong = copy.deepcopy(context.result)
        next(n for n in wrong.delta['add_nodes'] if 'circuit_observation' in n)['circuit_observation']['after'] = ['healthy']
        self.assertEqual(ResearchReviewer(p).assess('justification', '', replace(context, result=wrong)).decision, 'revise')

    def test_forged_impossibility_with_matching_file_hash_is_rejected(self):
        run, _, p, view = self.setup_case(horizon=0)
        context, workspace = self.result(run, p, view)
        wrong = copy.deepcopy(context.result)
        report = next(n for n in wrong.delta['add_nodes'] if n['id'] == 'diagnosis-claim')['circuit_diagnosis']
        report.update(witness=None, class_complete=True, category='observability_limit')
        path = workspace / 'diagnosis.json'
        write_json(path, report)
        next(n for n in wrong.delta['add_nodes'] if n['kind'] == 'evidence')['artifact']['sha256'] = sha(path)
        self.assertEqual(ResearchReviewer(p).assess('justification', '', replace(context, result=wrong)).decision, 'revise')

    def test_absent_observations_do_not_support_healthy_hypothesis(self):
        _, a, p, view = self.setup_case(horizon=0)
        s, facts = p.snapshot(view.graph)
        self.assertEqual(facts['physical'].status, 'open')
        self.assertEqual(len(a.state(view.graph)[0]), 13)

    def test_reporting_operation_cannot_change_original_question(self):
        run, a, p, view = self.setup_case(horizon=0)
        context, _ = self.result(run, p, view)
        wrong = copy.deepcopy(context.result)
        wrong.delta['update_questions'][0]['changes']['meaning'] = 'Identify an observable class instead'
        self.assertEqual(ResearchReviewer(p).assess('question', '', replace(context, result=wrong)).decision, 'revise')

    def test_reporting_reserves_control_budget(self):
        _, _, p, view = self.setup_case()
        view = replace(view, attempts=2, resources={'limits': {'max_attempts': 3}})
        plan = p.decide(view)
        self.assertEqual(plan.selected, 'report')
        self.assertEqual(next(c for c in plan.candidates if c['id'] == 'report')['planning']['cause'], 'control_budget')

    def test_run_and_sources_are_not_silently_replaced(self):
        run, _, _, _ = self.setup_case()
        with self.assertRaisesRegex(ValueError, 'fresh'):
            seed(run)
        (run / 'artifacts/sources/c17.v').write_text('corrupt')
        with self.assertRaises(ValueError):
            Adapter(run)


if __name__ == '__main__':
    unittest.main()
