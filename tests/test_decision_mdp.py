"""Exact DP, independent world enumeration, and hostile execution artifacts."""
import copy
from dataclasses import asdict, replace
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from thinker.contracts import ReviewContext, Skill, Stop, View
from thinker.mdp import Action, FiniteMDP, FiniteHorizonPlanner, Outcome
from thinker.mdp_research import MDPResearchPlanner
from thinker.research import ResearchExecutor, ResearchPlanner, ResearchReviewer
from thinker.store import read_graph
from examples.decision_mdp.model import INITIAL, Instrument, Parameters, State, build_model, transition
from examples.decision_mdp.study import Adapter, CRITERION, execute, seed
from examples.decision_mdp.verify import CASES, evaluate


class ExactPlanningTests(unittest.TestCase):
    def test_delayed_reward_and_myopic_choice(self):
        p = FiniteHorizonPlanner(build_model())
        self.assertEqual((p.decide(INITIAL, 1).action, p.decide(INITIAL, 1).value), ('bit:0', F(3)))
        self.assertEqual((p.decide(INITIAL, 2).action, p.decide(INITIAL, 2).value), ('calibrate', F(5)))
        self.assertEqual(dict(p.decide(INITIAL, 2).scores)['bit:0'], 4)

    def test_policy_changes_when_setup_is_expensive_or_unreliable(self):
        for params in (Parameters(setup_cost=3), Parameters(success=F(1, 2)), Parameters(success=F(0))):
            self.assertEqual(FiniteHorizonPlanner(build_model(params)).decide(INITIAL, 2).action, 'bit:0')

    def test_exact_threshold_and_deterministic_tie(self):
        for probability, expected in ((F(6, 7), 'bit:0'), (F(6, 7) + F(1, 10000), 'calibrate')):
            self.assertEqual(FiniteHorizonPlanner(build_model(Parameters(success=probability))).decide(INITIAL, 2).action, expected)
        self.assertEqual(FiniteHorizonPlanner(build_model(Parameters(setup_cost=2))).decide(INITIAL, 2).action, 'bit:0')

    def test_stop_is_an_option_and_zero_horizon_has_no_action(self):
        self.assertIsNone(FiniteHorizonPlanner(build_model(Parameters(9, 9, 9))).decide(INITIAL, 2).action)
        self.assertEqual(FiniteHorizonPlanner(build_model()).decide(INITIAL, 0).value, 0)
        self.assertIsNone(FiniteHorizonPlanner(build_model()).decide(State((5,), True), 5).action)

    def test_independent_world_enumeration_matches_all_cases(self):
        for name, params, horizon in CASES:
            with self.subTest(name=name):
                planned, myopic = evaluate(params, horizon), evaluate(params, horizon, True)
                self.assertGreaterEqual(F(planned['expected_return']), F(myopic['expected_return']))
        self.assertEqual(evaluate(Parameters(), 2)['completion_probability'], '1')
        self.assertEqual(evaluate(Parameters(), 2, True)['completion_probability'], '0')

    def test_probability_and_cost_contracts(self):
        bad = [Action(0, (Outcome(F(1, 2), 's', 'ok'),)), Action(-1, (Outcome(F(1), 's', 'ok'),)),
               Action(0, (Outcome(F(1), 'missing', 'ok'),)), Action(0, ()),
               Action(0, (Outcome(F(0), 's', 'zero'), Outcome(F(1), 's', 'ok'))),
               Action(0, (Outcome(F(1, 2), 's', 'same'), Outcome(F(1, 2), 's', 'same')))]
        for action in bad:
            with self.assertRaises(ValueError):
                FiniteMDP({'s': 1}, {'s': {'act': action}})
        for value in (0.5, float('nan'), True):
            with self.assertRaises(ValueError):
                FiniteMDP({'s': value}, {'s': {}})
        with self.assertRaises(ValueError):
            Parameters(success=F(3, 2))

    def test_kernel_is_a_defensive_snapshot(self):
        actions = {'s': {}}
        m = FiniteMDP({'s': 1}, actions)
        actions['s']['bad'] = None
        self.assertEqual(dict(m.actions['s']), {})
        with self.assertRaises(TypeError):
            m.losses['s'] = 4

    def test_state_must_retain_preparation_flag(self):
        m = build_model()
        self.assertNotIn('read', m.actions[INITIAL])
        self.assertIn('read', m.actions[State(INITIAL.candidates, True)])
        p = FiniteHorizonPlanner(m)
        self.assertEqual(p.decide(INITIAL, 1).value, 3)
        self.assertEqual(p.decide(State(INITIAL.candidates, True), 1).value, 6)

    def test_exhaustive_policy_trees_agree_with_bellman(self):
        # A separate tiny stochastic MDP, including a self-loop and optional stop.
        m = FiniteMDP({'u': 4, 'v': 1, 'w': 0}, {
            'u': {'risk': Action(F(1), (Outcome(F(1, 2), 'w', 'win'), Outcome(F(1, 2), 'u', 'stay'))),
                  'safe': Action(F(1), (Outcome(F(1), 'v', 'ok'),))},
            'v': {'finish': Action(F(1, 2), (Outcome(F(1), 'w', 'ok'),))}, 'w': {}})
        def all_returns(s, h):
            values = {F(0)}
            if h:
                for name, action in m.actions[s].items():
                    children = [all_returns(o.target, h - 1) for o in action.outcomes]
                    for returns in product(*children):
                        values.add(sum(o.probability * (m.losses[s] - m.losses[o.target] - action.cost + v)
                                       for o, v in zip(action.outcomes, returns)))
            return values
        for h in range(4):
            for s in m.losses:
                self.assertEqual(FiniteHorizonPlanner(m).decide(s, h).value, max(all_returns(s, h)))

    def test_semantics_preserve_truth_for_every_supported_measurement(self):
        m = build_model(Parameters(success=F(1, 2)))
        for s, actions in m.actions.items():
            for name, action in actions.items():
                for o in action.outcomes:
                    self.assertEqual(transition(s, name, o.label), o.target)
                    self.assertTrue(set(o.target.candidates) <= set(s.candidates))


class EnginePlanningTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def setup_case(self, params=Parameters(), horizon=2):
        run = seed(self.root / str(len(list(self.root.iterdir()))), params, horizon)
        adapter = Adapter(run)
        planner = MDPResearchPlanner(adapter, adapter.registry(Instrument(5, params)))
        return run, adapter, planner, View(read_graph(run), 0, {}, [], [], CRITERION)

    def test_all_hidden_values_both_policies_through_shared_engine(self):
        for hidden in range(8):
            for policy in ('planned', 'myopic'):
                run, _, _, _ = self.setup_case()
                summary = execute(run, hidden, policy)
                self.assertEqual(summary['status'], 'complete' if policy == 'planned' else 'partial')
                self.assertTrue(summary['telescoping_check'] and summary['simulation_audit']['retained'])
                self.assertEqual(summary['final_loss'], 0 if policy == 'planned' else 1)

    def test_failed_read_is_retained_and_can_be_retried_with_less_budget(self):
        run, adapter, _, _ = self.setup_case(Parameters(success=F(9, 10)), 3)
        summary = execute(run, seed_value=22)
        self.assertEqual(summary['actions'], ['calibrate', 'read', 'read'])
        self.assertEqual(summary['status'], 'complete')
        _, observations = adapter.records(read_graph(run))
        self.assertEqual(observations[1]['before'], observations[1]['after'])
        receipt = [n['research_step'] for n in read_graph(run)['nodes'] if 'research_step' in n][1]
        self.assertEqual(receipt['outcome'], 'inconclusive')
        self.assertEqual(receipt['changed_facts'], {})

    def test_horizon_and_economic_stopping_do_not_complete_the_question(self):
        for params, horizon, count in ((Parameters(), 1, 4), (Parameters(9, 9, 9), 2, 8)):
            run, _, _, _ = self.setup_case(params, horizon)
            s = execute(run)
            self.assertEqual(s['status'], 'partial')
            self.assertEqual(len(s['final']['candidates']), count)
            self.assertEqual(next(n for n in read_graph(run)['nodes'] if n['id'] == 'Q0')['answer_status'], 'open')

    def test_planning_cannot_query_instrument_or_receive_hidden_answer(self):
        _, _, p, view = self.setup_case()
        with patch.object(Instrument, 'observe', side_effect=AssertionError('peek')):
            plan = p.decide(view)
        self.assertEqual(plan.selected, 'calibrate')
        def keys(value):
            if isinstance(value, dict):
                return set(value) | set().union(*(keys(v) for v in value.values()))
            if isinstance(value, (list, tuple)):
                return set().union(*(keys(v) for v in value))
            return set()
        self.assertNotIn('hidden', keys(view.graph))
        self.assertNotIn('hidden', keys(asdict(p.snapshot(view.graph)[0])))

    def test_mdp_cannot_bypass_current_eligibility(self):
        _, a, p, v = self.setup_case()
        with patch.object(a, 'planning_model', return_value=(a.model, State(INITIAL.candidates, True), 2)):
            with self.assertRaisesRegex(ValueError, 'disagree'):
                p.decide(v)

    def test_available_control_budget_bounds_lookahead(self):
        _, _, p, v = self.setup_case()
        v = replace(v, attempts=2, resources={'limits': {'max_attempts': 3}})
        self.assertEqual(p.decide(v).selected, 'bit:0')

    def test_artifact_and_result_tampering_are_rejected(self):
        run, a, p, v = self.setup_case()
        plan = p.decide(v)
        action = next(c for c in plan.candidates if c['id'] == plan.selected)
        skill = Skill(action['skill'], action['operation'], '', {}, {}, '')
        workspace = run / 'artifacts' / 'unit'
        workspace.mkdir()
        result = ResearchExecutor(p).execute(v, action, skill, workspace)
        context = ReviewContext('after', v, asdict(plan), skill, result)
        reviewer = ResearchReviewer(p)
        self.assertEqual(reviewer.assess('justification', '', context).decision, 'admit')
        corrupted = copy.deepcopy(result)
        next(n for n in corrupted.delta['add_nodes'] if 'mdp_observation' in n)['mdp_observation']['after']['candidates'] = [5]
        self.assertEqual(reviewer.assess('justification', '', replace(context, result=corrupted)).decision, 'revise')
        (workspace / 'observation.json').write_text('{}')
        self.assertEqual(reviewer.assess('justification', '', context).decision, 'revise')

    def test_existing_shared_kernel_is_used(self):
        run, _, _, _ = self.setup_case()
        with patch.object(ResearchPlanner, 'wrap', autospec=True, side_effect=ResearchPlanner.wrap) as wrap:
            self.assertEqual(execute(run)['status'], 'complete')
            self.assertGreaterEqual(wrap.call_count, 2)

    def test_run_directory_is_not_silently_replaced(self):
        run, _, _, _ = self.setup_case()
        with self.assertRaisesRegex(ValueError, 'fresh'):
            seed(run)


if __name__ == '__main__':
    unittest.main()
