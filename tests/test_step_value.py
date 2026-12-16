import copy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from examples.step_value.cases import cases
from thinker.contracts import View
from thinker.research import ResearchPlanner, ResearchExecutor, ResearchReviewer
from thinker import Engine, Limits
from thinker.step_value import evaluate, validate
from thinker.step_value_research import seed, StepValueAdapter, SKILL, CRITERIA
from thinker.store import graph, read_graph
from thinker.workspace import ROOT, runtime_manifest


class StepValueTests(unittest.TestCase):
    def setUp(self):
        self.cases = cases()

    def test_hand_calculated_known_case(self):
        r = evaluate(self.cases['known_model'])
        self.assertEqual(r['stop_risk'], '5')
        self.assertEqual(r['recommended'], ['quick_check'])
        self.assertEqual({q:v['net_gain'] for q,v in r['experiments'].items()},
                         {'quick_check':'3', 'reference_check':'3/2', 'unrelated_check':'-1/4'})

    def test_uncertainty_changes_the_recommendation(self):
        r = evaluate(self.cases['uncertain_accuracy'])
        self.assertEqual(r['recommended'], ['reference_check'])
        self.assertEqual(r['experiments']['quick_check']['net_gain'], '0')

    def test_common_policy_not_an_oracle_that_knows_the_model(self):
        p = self.cases['unknown_orientation']; r = evaluate(p)
        self.assertEqual(r['experiments']['quick_check']['net_gain'], '-1')
        self.assertEqual(len(r['experiments']['quick_check']['optimal_policies']), 2)
        # Optimizing separately in each model would falsely report gain +3.
        for model in p['models']:
            local = copy.deepcopy(p); local['models'] = [model]
            self.assertEqual(evaluate(local)['experiments']['quick_check']['net_gain'], '3')

    def test_free_observation_can_be_ignored(self):
        p = self.cases['unknown_orientation']
        for q in p['experiments']: q['cost'] = 0
        r = evaluate(p)
        self.assertTrue(all(Fraction(v['net_gain']) >= 0 for v in r['experiments'].values()))

    def test_no_positive_gain_is_not_a_global_stopping_claim(self):
        p = self.cases['known_model']
        for q in p['experiments']: q['cost'] = 10
        r = evaluate(p)
        self.assertEqual(r['recommended'], [])
        self.assertEqual(r['conclusion'], 'no_positive_one_step_gain')
        self.assertIn('No experiment was executed', r['scope'])

    def test_ties_are_preserved(self):
        p = self.cases['known_model']
        p['experiments'][1]['cost'] = 0
        r = evaluate(p)
        self.assertEqual(r['recommended'], ['quick_check', 'reference_check'])
        self.assertEqual(r['baseline_answers'], ['use_A', 'use_B'])

    def test_impossible_outcome_and_zero_prior(self):
        p = self.cases['known_model']; m = p['models'][0]
        m['prior'] = {'fast':1, 'slow':0}
        for q in m['likelihood']:
            m['likelihood'][q] = {w: {'pass':1, 'fail':0} for w in p['worlds']}
        r = evaluate(p)
        self.assertEqual(r['stop_risk'], '0')
        self.assertEqual(len(r['experiments']['quick_check']['optimal_policies']), 2)

    def test_missing_model_is_incomplete_not_a_fabricated_prior(self):
        r = evaluate(self.cases['missing_models'])
        self.assertEqual(r['status'], 'incomplete')
        self.assertNotIn('stop_risk', r)

    def test_invalid_inputs_are_rejected(self):
        mutations = [lambda p:p.update(horizon=2), lambda p:p.update(version=True),
            lambda p:p.update(assumptions=[]), lambda p:p.update(secret_goal='x'),
            lambda p:p['experiments'][0].update(cost=-1), lambda p:p['experiments'][0].update(cost=0.1),
            lambda p:p['models'][0].update(prior={'fast':'2/3','slow':'2/3'}),
            lambda p:p['models'][0]['likelihood']['quick_check'].pop('slow'),
            lambda p:p['loss']['use_A'].update(fast=True),
            lambda p:p['answers'].append('use_A')]
        for mutate in mutations:
            with self.subTest(mutate=mutate):
                p = copy.deepcopy(self.cases['known_model']); mutate(p)
                with self.assertRaises(ValueError): validate(p)

    def test_skill_resources_are_part_of_runtime_identity(self):
        manifest = runtime_manifest()
        for name in ('SKILL.md', 'scripts/evaluate.py', 'references/model.md'):
            self.assertIn('.agents/skills/thinker-evaluate-step/'+name, manifest)

    def test_actual_engine_loads_skill_and_retains_scoped_evidence(self):
        for case, expected in [('known_model','complete'), ('missing_models','partial')]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as td:
                run = seed(Path(td)/'run', self.cases[case]); adapter = StepValueAdapter(run)
                planner = ResearchPlanner(adapter, adapter.registry())
                engine = Engine(run, planner, ResearchExecutor(planner), ResearchReviewer(planner),
                    completion_criteria=CRITERIA, limits=Limits(max_attempts=4, max_result_revisions=0))
                result = engine.run(); self.assertEqual(result['status'], expected, result)
                g = read_graph(run); graph.validate_graph(g, run)
                events = json.loads((run/'engine.json').read_text())['events']
                selected = [e['decision'] for e in events if e['kind']=='selected']
                self.assertEqual(len(selected), 1)
                self.assertEqual(selected[0]['selected'], 'evaluate-step')
                skill = next(s for s in g['skills'] if s['name']==SKILL)
                self.assertIn('evaluate', skill['operations'])
                self.assertEqual(any(n.get('step_value') for n in g['nodes']), expected=='complete')

    def test_forged_valuation_is_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            run = seed(Path(td)/'run', self.cases['known_model']); adapter = StepValueAdapter(run)
            g = read_graph(run); view = View(g, 0, {}, [], [], 'Valuation')
            op = adapter.snapshot(g).operations[0]; workspace = run/'artifacts/test'; workspace.mkdir()
            result = adapter.execute(view, op, None, workspace)
            adapter.validate(view, op, result)
            path = workspace/'step-value.json'; value = json.loads(path.read_text()); value['recommended'] = ['unrelated_check']
            graph.write_json(path, value)
            with self.assertRaisesRegex(ValueError, 'does not match'): adapter.validate(view, op, result)

    def test_thin_skill_cli(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td)/'input.json'; dest = Path(td)/'output.json'
            source.write_text(json.dumps(self.cases['known_model']))
            cmd = [sys.executable, str(ROOT/'.agents/skills/thinker-evaluate-step/scripts/evaluate.py'),
                   '--input', str(source), '--output', str(dest)]
            r = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(json.loads(dest.read_text()), evaluate(self.cases['known_model']))
            self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)


if __name__ == '__main__':
    unittest.main()
