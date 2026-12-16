"""Observation design, scoped obstruction-driven expansion and adversarial checks."""
import copy
from dataclasses import asdict, replace
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import random
import tempfile
import unittest

from thinker.contracts import ReviewContext, Skill, View
from thinker.expanding_planner import ExpandingResearchPlanner
from thinker.observation_design import ObservationProblem, Sensor, design_observations, check_design
from thinker.research import ResearchExecutor, ResearchReviewer
from thinker.store import graph, read_graph
from examples.circuit_diagnosis import extension, observations, probe, study


class ObservationDesignTests(unittest.TestCase):
    def binary_problem(self):
        hs = ('00', '01', '10', '11')
        return ObservationProblem(hs, {h: (0,) for h in hs}, tuple(
            Sensor('bit%d' % i, F(1), True, {'read': {h: int(h[i]) for h in hs}}) for i in range(2)), F(2))

    def test_joint_gain_requires_two_sensors(self):
        p = self.binary_problem(); r = design_observations(p)
        self.assertEqual(r['selected']['sensors'], ['bit0', 'bit1'])
        self.assertTrue(all(not x['separates_all'] for x in r['alternatives'] if len(x['sensors']) == 1))
        check_design(p, r)

    def test_distinct_budget_access_and_catalogue_obstructions(self):
        p = self.binary_problem()
        self.assertEqual(design_observations(replace(p, budget=F(1)))['status'], 'installation_budget_limit')
        s = (replace(p.sensors[0], available=False), p.sensors[1])
        self.assertEqual(design_observations(replace(p, sensors=s))['status'], 'required_access_unavailable')
        self.assertEqual(design_observations(replace(p, sensors=p.sensors[:1]))['status'], 'catalogue_insufficient')

    def test_existing_observations_need_no_new_sensor(self):
        p = self.binary_problem()
        p = replace(p, baseline={h: (h,) for h in p.hypotheses}, budget=F(0))
        self.assertEqual(design_observations(p)['selected']['sensors'], [])

    def test_cost_is_exact_and_does_not_mean_fewest_sensors(self):
        p = self.binary_problem()
        p = replace(p, sensors=p.sensors + (Sensor('whole', F(5, 2), True, {'read': {h: h for h in p.hypotheses}}),), budget=F(3))
        self.assertEqual(design_observations(p)['selected']['sensors'], ['bit0', 'bit1'])

    def test_reject_missing_predictions_duplicate_sensors_and_inexact_costs(self):
        p = self.binary_problem()
        bad = [replace(p, hypotheses=()), replace(p, sensors=p.sensors * 2), replace(p, budget=0.5),
               replace(p, sensors=(replace(p.sensors[0], queries={'q': {'00': 0}}),))]
        for b in bad:
            with self.assertRaises(ValueError): design_observations(b)

    def test_random_catalogues_against_independent_brute_force(self):
        rng = random.Random(732)
        for _ in range(60):
            hs = tuple('h%d' % i for i in range(rng.randint(2, 6)))
            ss = tuple(Sensor('s%d' % i, F(rng.randint(0, 4)), rng.choice((True, True, False)),
                {'q%d' % j: {h: rng.randrange(3) for h in hs} for j in range(2)}) for i in range(rng.randint(0, 5)))
            p = ObservationProblem(hs, {h: (rng.randrange(2),) for h in hs}, ss, F(rng.randint(0, 7)))
            r = design_observations(p); check_design(p, r)
            feasible = []
            for bits in product((0, 1), repeat=len(ss)):
                chosen = [s for s, b in zip(ss, bits) if b]
                sigs = [p.baseline[h] + tuple(s.queries[q][h] for s in chosen for q in sorted(s.queries)) for h in hs]
                cost = sum(s.cost for s in chosen)
                if len(set(sigs)) == len(hs) and cost <= p.budget and all(s.available for s in chosen):
                    feasible.append((cost, len(chosen), sorted(s.name for s in chosen)))
            expected = min(feasible) if feasible else None
            selected = r['selected']
            self.assertEqual(None if selected is None else (F(selected['cost']), len(selected['sensors']), selected['sensors']), expected)

    def test_forged_optimum_rejected(self):
        p = self.binary_problem(); r = design_observations(p)
        r['selected']['sensors'] = ['bit0']
        with self.assertRaises(ValueError): check_design(p, r)

    def test_all_c17_wire_predictions_match_independent_verilog(self):
        bench, sigs, _ = probe.load()
        ref = probe.parse_verilog((probe.HERE / 'sources/c17.v').read_text())
        for h in sigs:
            f = observations.fault_tuple(h)
            rf = None if f is None else ('N' + f[0], f[1])
            wires = tuple(g[0] for g in bench[2])
            for v in probe.VECTORS:
                actual = observations.signals(bench, v, f)
                expected = probe.recursive((ref[0], tuple('N' + w for w in wires), ref[2]), v, rf)
                self.assertEqual(tuple(actual[w] for w in wires), expected)

    def test_global_design_comes_from_topology(self):
        bench, sigs, _ = probe.load()
        internal = tuple(g[0] for g in bench[2] if g[0] not in bench[1])
        p = observations.catalogue(bench, tuple(sigs), internal, dict.fromkeys(internal, 1), 4)
        r = design_observations(p)
        self.assertEqual(r['selected']['sensors'], ['10', '19'])
        self.assertEqual([x['sensors'] for x in r['alternatives'] if x['separates_all'] and len(x['sensors']) == 2], [['10', '19']])

    def test_unrelated_two_gate_fixture_uses_same_generator_and_solver(self):
        # Authored independent topology, not an additional published benchmark.
        c = (('a', 'b'), ('z',), (('middle', 'a', 'b'), ('z', 'middle', 'middle')))
        hs = ('healthy', 'middle/sa0', 'middle/sa1', 'z/sa0', 'z/sa1')
        p = observations.catalogue(c, hs, ('middle',), {'middle': 1}, 1)
        r = design_observations(p); check_design(p, r)
        self.assertEqual(r['selected']['sensors'], ['middle'])
        self.assertEqual(len(r['unresolved_pairs']), 2)

    def test_renaming_c17_does_not_change_selected_physical_locations(self):
        c, _, _ = probe.load()
        names = {w: 'node_%d' % (80 - i) for i, w in enumerate(c[0] + tuple(g[0] for g in c[2]))}
        renamed = (tuple(names[w] for w in c[0]), tuple(names[w] for w in c[1]), tuple(tuple(names[w] for w in g) for g in c[2]))
        hs = ('healthy',) + tuple('%s/sa%d' % (g[0], bit) for g in renamed[2] for bit in (0, 1))
        internal = tuple(g[0] for g in renamed[2] if g[0] not in renamed[1])
        p = observations.catalogue(renamed, hs, internal, dict.fromkeys(internal, 1), 4)
        self.assertEqual(set(design_observations(p)['selected']['sensors']), {names['10'], names['19']})


class ExtensionEngineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix='thinker-extension-tests-')
        cls.root = Path(cls.temp.name)
        cls.run_path = extension.seed(cls.root / 'success')
        cls.summary = extension.execute(cls.run_path, '10/sa0')

    @classmethod
    def tearDownClass(cls): cls.temp.cleanup()

    def test_generated_subquestions_and_original_negative_answer_coexist(self):
        s = self.summary; ns = {n['id']: n for n in read_graph(self.run_path)['nodes']}
        self.assertEqual(s['engine']['status'], 'complete')
        self.assertEqual(s['sensors'], ['10'])
        self.assertEqual(s['remaining'], ['10/sa0'])
        self.assertEqual(ns['Q-further']['answer_status'], 'answered_no')
        self.assertEqual(ns['Q-probe']['composition']['children'], ['Q-probe-design', 'Q-probe-identify'])
        self.assertEqual(ns['Q0']['answer_status'], 'answered_conditionally')
        self.assertEqual(ns['diagnosis-claim']['circuit_diagnosis']['candidates'], ['10/sa0', '22/sa1'])
        self.assertEqual(ns['probe-observation-0']['probe_observation']['action'], 'probe:00000')

    def context_before(self, action_id):
        journal = json.loads((self.run_path / 'journal.json').read_text())
        index = next(i for i, ev in enumerate(journal['events']) if ev['decision']['selected'] == action_id)
        prefix = dict(journal, events=journal['events'][:index])
        g = graph.replay(prefix, self.run_path)
        adapter = extension.Adapter(self.run_path)
        planner = ExpandingResearchPlanner(adapter, adapter.registry(study.Circuit(adapter.bench, '10/sa0')))
        return adapter, planner, View(g, index - 1, {}, [], [], study.CRITERION)

    def test_design_and_access_do_not_identify_actual_hypothesis(self):
        a, p, v = self.context_before('probe:00000')
        self.assertEqual(a.extension_state(v.graph)[0], ('10/sa0', '22/sa1'))
        self.assertEqual(a.snapshot(v.graph).facts[0].status, 'open')
        self.assertEqual(p.decide(v).selected, 'probe:00000')

    def test_hidden_fault_never_selects_the_question_or_design(self):
        for action in ('open-observation-question', 'design-observations', 'probe:00000'):
            a, p, v = self.context_before(action)
            other = ExpandingResearchPlanner(a, a.registry(study.Circuit(a.bench, '22/sa1')))
            self.assertEqual(p.decide(v), other.decide(v))

    def test_tampered_design_even_with_rehashed_artifact_is_rejected(self):
        a, p, v = self.context_before('design-observations')
        plan = p.decide(v); action = next(c for c in plan.candidates if c['id'] == plan.selected)
        skill = Skill(action['skill'], action['operation'], '', {}, {}, '')
        workspace = self.run_path / 'artifacts' / 'adversarial-test'; workspace.mkdir(exist_ok=True)
        result = ResearchExecutor(p).execute(v, action, skill, workspace)
        context = ReviewContext('after', v, asdict(plan), skill, result)
        reviewer = ResearchReviewer(p)
        self.assertEqual(reviewer.assess('justification', '', context).decision, 'admit')
        wrong = copy.deepcopy(result)
        claim = next(n for n in wrong.delta['add_nodes'] if 'probe_design' in n)
        claim['probe_design']['selected']['sensors'] = ['11']
        path = workspace / 'extension.json'; study.write_json(path, claim['probe_design'])
        ev = next(n for n in wrong.delta['add_nodes'] if n['kind'] == 'evidence')
        ev['artifact']['sha256'] = study.sha(path)
        self.assertEqual(reviewer.assess('justification', '', replace(context, result=wrong)).decision, 'revise')

    def test_question_cannot_be_opened_from_insufficient_measurement_budget(self):
        run = extension.seed(self.root / 'early-stop', horizon=0)
        result = extension.execute(run)
        self.assertEqual(result['engine']['status'], 'partial')
        self.assertFalse(result['generated_question'])
        self.assertEqual(result['original_category'], 'horizon_limit')

    def test_no_access_retains_original_physical_question_as_unresolved(self):
        run = extension.seed(self.root / 'no-access', available=())
        s = extension.execute(run, '10/sa0')
        self.assertEqual(s['design_status'], 'required_access_unavailable')
        self.assertEqual(s['engine']['status'], 'partial')
        self.assertEqual(s['probe_measurements'], 0)
        self.assertEqual(s['installation_cost'], '0')

    def test_zero_probe_horizon_never_claims_a_measurement(self):
        run = extension.seed(self.root / 'no-measurements', probe_horizon=0)
        s = extension.execute(run, '10/sa0')
        self.assertEqual(s['engine']['status'], 'partial')
        self.assertEqual(s['probe_measurements'], 0)
        self.assertEqual(s['remaining'], ['10/sa0', '22/sa1'])
        self.assertEqual(s['installation_cost'], '0')


if __name__ == '__main__': unittest.main()
