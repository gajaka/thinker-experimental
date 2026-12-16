"""Finite policy evaluation, including adverse evidence and changed research state."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

from examples.obligations.study import METHODS, check_table, execute, seed, verify_table
from thinker import Engine, Limits
from thinker.contracts import Plan, Stop, View
from thinker.obligations import (Finding, Knowledge, Method, ObligationError, ObligationExecutor,
                                  ObligationPlanner, ObligationReviewer)
from thinker.store import read_graph


class ObligationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.run = Path(self.tmp.name) / 'run'
        seed(self.run)
        self.g = read_graph(self.run)

    def node(self, ident):
        return next(n for n in self.g['nodes'] if n['id'] == ident)

    def catalog(self):
        return self.node('obligations')['obligation_catalog']

    def view(self, criteria=None, feedback=None):
        return View(self.g, 0, {}, [], feedback or [], criteria)

    def plan(self):
        return ObligationPlanner('obligations').decide(self.view())

    def actions(self, run=None):
        state = json.loads(((run or self.run) / 'engine.json').read_text())
        return [e['decision']['selected'] for e in state['events'] if e['kind'] == 'selected']

    def known(self, claim, verdict='established'):
        n = copy.deepcopy(self.node('known-A'))
        n['id'] = 'support-' + claim + '-' + verdict
        n['content'] = 'Explicit test input judgment'
        self.g['nodes'].append(n)
        self.catalog()['givens'].append(dict(claim=claim, verdict=verdict, support=n['id']))

    def test_open_premise_prevents_early_conclusion(self):
        p = self.plan()
        self.assertIsInstance(p, Plan)
        self.assertEqual(p.selected, 'check:check-equality')
        self.assertEqual({c['id'] for c in p.candidates}, {'check:check-equality', 'check:check-target'})
        for c in p.candidates:
            self.assertEqual(set(c['riders']), {'question', 'assumptions', 'insight', 'justification'})
            self.assertIn('refuted', c['riders']['insight'])
            self.assertIn('open premises', c['rejected_shortcut'])

    def test_new_supported_premise_selects_deduction(self):
        self.known('H')
        p = self.plan()
        self.assertEqual(p.selected, 'derive:transfer')
        self.assertEqual(p.candidates[0]['obligation_action']['premises'], {'A': 'known-A', 'H': 'support-H-established'})

    def test_refuted_premise_blocks_only_its_route(self):
        self.known('H', 'refuted')
        p = self.plan()
        self.assertEqual(p.selected, 'check:check-target')
        self.assertEqual(p.candidates[0]['blocked_routes'], [{'rule': 'transfer', 'refuted_premises': ['H']}])
        self.assertEqual(Knowledge(self.g, 'obligations').status('B'), 'open')

    def test_direct_check_can_be_selected_first(self):
        self.catalog()['procedures'][0]['cost'] = 9
        self.assertEqual(self.plan().selected, 'check:check-target')

    def test_order_and_opaque_ids_do_not_determine_the_path(self):
        rename = {'A': 'proposition-17', 'H': 'condition-902', 'B': 'goal-property',
                  'QA': 'question-x', 'QH': 'question-y', 'QB': 'question-z'}
        def change(value):
            if isinstance(value, str):
                return rename.get(value, value)
            if isinstance(value, list):
                return [change(x) for x in value]
            if isinstance(value, dict):
                return {rename.get(k, k): change(v) for k, v in value.items()}
            return value
        self.g = change(self.g)
        self.g['nodes'].reverse()
        self.catalog()['procedures'].reverse()
        p = self.plan()
        self.assertEqual(p.selected, 'check:check-equality')
        self.assertEqual(p.candidates[0]['targets'], ['question-y'])

    def test_no_available_checker_leaves_an_open_obligation(self):
        self.catalog()['procedures'] = []
        result = self.plan()
        self.assertEqual(result.status, 'blocked')
        self.assertIn('H', result.reason)

    def test_cyclic_rules_cannot_bootstrap_a_proof(self):
        c = self.catalog()
        c['procedures'] = []
        c['rules'].append(dict(id='back', premises=['B'], conclusion='H', support='transfer-theorem'))
        self.assertEqual(self.plan().status, 'blocked')

    def test_missing_procedure_precondition_becomes_work(self):
        c = self.catalog()
        c['rules'] = []
        c['procedures'][1]['requires'] = ['H']
        self.assertEqual([x['id'] for x in self.plan().candidates], ['check:check-equality'])

    def test_refuted_procedure_precondition_prevents_execution(self):
        self.catalog()['rules'] = []
        self.catalog()['procedures'][1]['requires'] = ['H']
        self.known('H', 'refuted')
        self.assertEqual(self.plan().status, 'blocked')

    def test_all_joint_premises_are_required(self):
        self.catalog()['givens'] = []
        self.known('H')
        self.assertEqual(self.plan().selected, 'check:check-target')

    def test_nested_obligations_are_traversed(self):
        # Proving A is now an intermediate step, not an initial given.
        c = self.catalog()
        c['givens'] = []
        c['rules'].append(dict(id='inner', premises=['H'], conclusion='A', support='transfer-theorem'))
        c['rules'][0]['premises'] = ['A']
        self.assertEqual(self.plan().selected, 'check:check-equality')

    def test_conflicting_inputs_stop_without_explosion(self):
        self.known('A', 'refuted')
        p = self.plan()
        self.assertEqual(p.status, 'blocked')
        self.assertIn('Conflicting', p.reason)

    def test_applicable_rule_conflicting_with_target_is_reported(self):
        self.known('H')
        self.known('B', 'refuted')
        self.assertEqual(self.plan().status, 'blocked')

    def test_refuted_target_is_not_positive_goal_completion(self):
        self.known('B', 'refuted')
        self.assertEqual(self.plan().status, 'partial')

    def test_question_answer_status_is_not_a_proof(self):
        self.node('QH')['answer_status'] = 'answered_yes'
        self.node('QH')['answer_ids'] = ['known-A']
        self.assertEqual(self.plan().selected, 'check:check-equality')

    def test_context_mismatch_is_rejected(self):
        self.node('known-A')['context'] = 'another-domain'
        with self.assertRaisesRegex(ObligationError, 'context'):
            self.plan()

    def test_source_report_is_not_an_established_given(self):
        self.node('known-A')['status'] = 'reported'
        with self.assertRaisesRegex(ObligationError, 'Unsupported'):
            self.plan()

    def test_observed_cases_are_not_a_general_transfer_theorem(self):
        self.node('transfer-theorem')['status'] = 'observed'
        with self.assertRaisesRegex(ObligationError, 'Unsupported'):
            self.plan()

    def test_invalid_cost_or_duplicate_contract_rejected(self):
        self.catalog()['procedures'][0]['cost'] = True
        with self.assertRaisesRegex(ObligationError, 'cost'):
            self.plan()

    def test_duplicate_procedure_id_rejected(self):
        self.catalog()['procedures'].append(copy.deepcopy(self.catalog()['procedures'][0]))
        with self.assertRaisesRegex(ObligationError, 'Duplicate'):
            self.plan()

    def test_prior_review_rejection_does_not_loop(self):
        p = ObligationPlanner('obligations').decide(self.view(feedback=[dict(stage='after', message='Invalid witness')]))
        self.assertEqual(p.status, 'blocked')

    def test_broader_goal_is_not_automatically_completed(self):
        self.known('B')
        p = ObligationPlanner('obligations').decide(self.view(criteria='Prove nonnegativity for every real-valued input'))
        self.assertEqual(p.status, 'partial')

    def test_positive_run_checks_H_then_applies_rule_with_joint_support(self):
        report = execute(self.run)
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(self.actions(), ['check:check-equality', 'derive:transfer'])
        g = read_graph(self.run)
        k = Knowledge(g, 'obligations')
        self.assertEqual(k.status('B'), 'established')
        j = next(j for j in g['inferences'] if j['conclusions'] == [k.proof('B')])
        self.assertEqual(set(j['premises']), {'known-A', k.proof('H'), 'transfer-theorem'})
        state = json.loads((self.run / 'engine.json').read_text())
        reviewed = [e for e in state['events'] if e['kind'] == 'rider_assessed']
        self.assertEqual(len(reviewed), 20)  # two actions x eight reviews + completion

    def test_failed_equality_can_coexist_with_true_target(self):
        run = seed(Path(self.tmp.name) / 'different', 'different')
        self.assertEqual(execute(run)['status'], 'complete')
        self.assertEqual(self.actions(run), ['check:check-equality', 'check:check-target'])
        k = Knowledge(read_graph(run), 'obligations')
        self.assertEqual((k.status('H'), k.status('B')), ('refuted', 'established'))

    def test_actual_target_counterexample_finishes_partial(self):
        run = seed(Path(self.tmp.name) / 'negative', 'negative')
        self.assertEqual(execute(run)['status'], 'partial')
        self.assertEqual(Knowledge(read_graph(run), 'obligations').status('B'), 'refuted')

    def test_inconclusive_attempt_chooses_another_route_without_refuting(self):
        run = seed(Path(self.tmp.name) / 'limited', 'inconclusive')
        self.assertEqual(execute(run)['status'], 'complete')
        self.assertEqual(self.actions(run), ['check:check-equality', 'check:check-target'])
        k = Knowledge(read_graph(run), 'obligations')
        self.assertEqual(k.status('H'), 'open')
        self.assertIn('check-equality', k.attempted)

    def test_tool_failure_retains_open_claim_and_uses_other_route(self):
        def fail_equality(p, g):
            if p['claim'] == 'H':
                raise RuntimeError('Unavailable checker')
            return check_table(p, g)
        methods = {'finite-table-v1': Method(fail_equality, verify_table)}
        self.assertEqual(execute(self.run, methods)['status'], 'complete')
        self.assertEqual(self.actions(), ['check:check-equality', 'check:check-target'])
        k = Knowledge(read_graph(self.run), 'obligations')
        self.assertEqual(k.status('H'), 'open')

    def test_fabricated_counterexample_is_rejected(self):
        methods = {'finite-table-v1': Method(lambda p, g: Finding('refuted', {'witness_index': 0}), verify_table)}
        self.assertEqual(execute(self.run, methods)['status'], 'blocked')
        self.assertEqual(read_graph(self.run)['revision'], 1)  # setup only
        self.assertEqual(Knowledge(read_graph(self.run), 'obligations').status('H'), 'open')

    def test_out_of_domain_witness_and_incomplete_success_rejected(self):
        p = self.catalog()['procedures'][0]
        for finding in [Finding('refuted', {'witness_index': -1}), Finding('refuted', {'witness_index': 5}),
                        Finding('refuted', {'witness_index': True}), Finding('established', {'checked_indices': [0]})]:
            self.assertFalse(verify_table(p, self.g, finding))

    def test_wrong_predicate_cannot_borrow_evidence(self):
        p = copy.deepcopy(self.catalog()['procedures'][0])
        p['spec']['predicate'] = self.node('A')['predicate']
        self.assertFalse(verify_table(p, self.g, Finding('established', {'checked_indices': list(range(5))})))

    def test_extra_conclusion_is_not_admitted(self):
        class Smuggler(ObligationExecutor):
            def execute(self, *args):
                result = super().execute(*args)
                result.delta['update_questions'].append(dict(id='QB', reason='Premature closure',
                    changes=dict(answer_status='answered_yes', answer_ids=result.delta['update_questions'][0]['changes']['answer_ids'])))
                return result
        engine = Engine(self.run, ObligationPlanner('obligations'), Smuggler('obligations', METHODS),
                        ObligationReviewer('obligations', METHODS, self.run), limits=Limits(max_attempts=3, max_result_revisions=0))
        self.assertEqual(engine.run()['status'], 'blocked')
        self.assertEqual(read_graph(self.run)['revision'], 1)

    def test_malformed_procedure_return_is_failure_not_a_false_claim(self):
        methods = {'finite-table-v1': Method(lambda p, g: 'not evidence' if p['claim'] == 'H' else check_table(p, g), verify_table)}
        self.assertEqual(execute(self.run, methods)['status'], 'complete')
        self.assertEqual(self.actions(), ['check:check-equality', 'check:check-target'])
        self.assertEqual(Knowledge(read_graph(self.run), 'obligations').status('H'), 'open')

    def test_validator_crash_cannot_admit_evidence(self):
        def crash(*args):
            raise RuntimeError('Validator unavailable')
        methods = {'finite-table-v1': Method(check_table, crash)}
        self.assertEqual(execute(self.run, methods)['status'], 'blocked')
        self.assertEqual(read_graph(self.run)['revision'], 1)

    def test_derived_receipt_without_joint_inference_is_rejected(self):
        execute(self.run)
        self.g = read_graph(self.run)
        self.g['inferences'] = [j for j in self.g['inferences'] if j['id'] == 'input-argument']
        with self.assertRaisesRegex(ObligationError, 'joint inference'):
            self.plan()

    def test_receipts_cannot_be_reused_under_a_changed_catalog(self):
        execute(self.run)
        self.g = read_graph(self.run)
        self.catalog()['procedures'][0]['cost'] = 11
        with self.assertRaisesRegex(ObligationError, 'different catalog'):
            self.plan()


if __name__ == '__main__':
    unittest.main()
