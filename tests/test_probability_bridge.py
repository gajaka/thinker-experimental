"""Model boundaries, independent probabilities, fresh proofs and graph effects."""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import tempfile
import unittest

from examples.probability_bridge.cases import noisy,zero_prior,circuit_pair,mixed
from examples.probability_bridge.study import execute
from thinker.probability_bridge import compile_policy,analyze,validate_chain,projection_check,posterior_budget_view,solve
from thinker.probability_proof import replay,verifier,lean_source
from thinker.probability_research import seed,ProbabilityAdapter,CRITERIA
from thinker.contracts import View
from thinker.store import graph,read_graph


class ProbabilityBridgeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.noisy=noisy();cls.exported=compile_policy(**cls.noisy)

    def test_two_models_are_separate_and_never_averaged(self):
        a,b=self.exported['chains'].values()
        self.assertNotEqual(a['transition'][0],b['transition'][0])
        self.assertEqual(a['states'],b['states'])
        self.assertEqual(set(self.exported['chains']),{'A_reliable','B_reliable'})

    def test_transitions_match_independent_joint_history_probability(self):
        for model in self.noisy['problem']['models']:
            c=self.exported['chains'][model['id']]
            def mass(history):
                total=F(0)
                for w,p in model['prior'].items():
                    weight=F(p)
                    for h in history:weight*=F(model['likelihood'][h['experiment']][w][h['outcome']])
                    total+=weight
                return total
            for i,s in enumerate(c['states']):
                if s['terminal']:continue
                for j,t in enumerate(c['states']):
                    is_child=len(t['history'])==len(s['history'])+1 and t['history'][:-1]==s['history']
                    expected=mass(t['history'])/mass(s['history']) if is_child else F(0)
                    self.assertEqual(F(c['transition'][i][j]),expected)

    def test_noisy_episode_finishes_without_resolving(self):
        for c in self.exported['chains'].values():
            self.assertEqual(analyze(c,'finished')['expected_steps'],'2')
            target=analyze(c,'resolved')
            self.assertEqual(target['expected_steps'],'infinite')
            self.assertEqual(target['initial_survival'],'1')
            self.assertTrue(all(target['closed_bad']))

    def test_exact_existing_c17_probe_determines_fault(self):
        request,_=circuit_pair();c=compile_policy(**request)['chains']['exact_c17']
        self.assertEqual(c['resolved'],[False,True,True])
        self.assertEqual(analyze(c,'resolved')['finite_mean'],['1','0','0'])
        self.assertEqual(analyze(c,'finished')['expected_steps'],'1')
        self.assertEqual(c['states'][1]['target_answers'],['10/sa0'])
        self.assertEqual(c['states'][2]['target_answers'],['22/sa1'])

    def test_zero_prior_does_not_delete_logical_world(self):
        for c in compile_policy(**zero_prior())['chains'].values():
            self.assertEqual(c['resolved'],[False]);self.assertEqual(c['finished'],[True])
            self.assertEqual(c['states'][0]['target_answers'],['no','yes'])
            self.assertEqual(analyze(c,'finished')['expected_steps'],'0')
            self.assertEqual(analyze(c,'resolved')['expected_steps'],'infinite')

    def test_missing_logical_support_rejected(self):
        r=deepcopy(self.noisy);r['target'].pop('possible')
        with self.assertRaisesRegex(ValueError,'logical possibility'):compile_policy(**r)

    def test_positive_likelihood_cannot_be_removed_by_support(self):
        r=deepcopy(self.noisy);r['target']['possible']['A_reliable']['probe_A']['slow']=['fail']
        with self.assertRaisesRegex(ValueError,'Positive probability'):compile_policy(**r)

    def test_zero_probability_histories_omitted_per_model_only(self):
        r=deepcopy(self.noisy)
        r['problem']['models'][0]['likelihood']['calibrate']={w:{'A':1,'B':0} for w in ('fast','slow')}
        e=compile_policy(**r)
        self.assertEqual(len(e['chains']['A_reliable']['states']),4)
        self.assertEqual(len(e['chains']['B_reliable']['states']),7)
        self.assertTrue(all(s['target_answers']==['no','yes'] for s in e['chains']['A_reliable']['states']))

    def test_bad_stochastic_matrix_rejected(self):
        c=deepcopy(next(iter(self.exported['chains'].values())));c['transition'][0][0]='-1'
        with self.assertRaisesRegex(ValueError,'stochastic'):validate_chain(c)

    def test_floating_probability_rejected(self):
        c=deepcopy(next(iter(self.exported['chains'].values())));c['transition'][0][0]=0.0
        with self.assertRaisesRegex(ValueError,'exact rational'):validate_chain(c)

    def test_nonabsorbing_good_predicate_rejected(self):
        c=deepcopy(next(iter(self.exported['chains'].values())));c['resolved'][0]=True
        with self.assertRaisesRegex(ValueError,'absorbing'):validate_chain(c)

    def test_singular_solver_is_not_a_certificate(self):
        self.assertIsNone(solve([[1,-1],[-1,1]],[1,1]))

    def test_reachable_bad_set_is_not_overclaimed_as_never_success(self):
        c=dict(states=[{}, {}, {}],start=0,transition=[['0','1/2','1/2'],['0','1','0'],['0','0','1']],
            cost=['1','0','0'],finished=[False,True,True],resolved=[False,True,False])
        r=analyze(c,'resolved')
        self.assertEqual(r['closed_bad'],[False,False,True]);self.assertFalse(r['initial_in_closed_bad'])
        self.assertEqual(r['expected_steps'],'not_certified');self.assertEqual(r['initial_survival'],'1/2')

    def test_geometric_retry_has_exact_mean_and_tail(self):
        c=dict(states=[{},{}],start=0,transition=[['1/2','1/2'],['0','1']],
            cost=['1','0'],finished=[False,True],resolved=[False,True])
        r=analyze(c,'resolved',horizon=8)
        self.assertEqual(r['expected_steps'],'2');self.assertEqual(r['initial_survival'],'1/256')

    def test_calibration_view_cannot_drive_the_committed_policy(self):
        for c in self.exported['chains'].values():
            check=projection_check(c,posterior_budget_view(c))
            self.assertFalse(check['accepted'])
            self.assertTrue(any(f['kind']=='policy_factor' for f in check['failures']))

    def test_identity_projection_preserves_all_obligations(self):
        for c in self.exported['chains'].values():
            self.assertTrue(projection_check(c,[str(i) for i in range(len(c['states']))])['accepted'])

    def test_lean_accepts_export_and_rejects_wrong_mean(self):
        with tempfile.TemporaryDirectory() as d:
            receipt=replay(self.exported,Path(d))
            self.assertTrue(any(t['name'].endswith('_view_insufficient') for t in receipt['generated_theorems']))
            p=Path(d)/'Wrong.lean';text=lean_source(self.exported)
            text=text.replace('C0_finished_f : Fin 7 → ℚ := ![(2 / 1 : ℚ)', 'C0_finished_f : Fin 7 → ℚ := ![(1 / 1 : ℚ)')
            self.assertNotEqual(text,lean_source(self.exported));p.write_text(text)
            with self.assertRaises(RuntimeError):verifier().run_lean(p)

    def test_fresh_engine_check_does_not_invent_a_measurement(self):
        with tempfile.TemporaryDirectory() as d:
            request,_=circuit_pair();run=seed(Path(d)/'run',request);r=execute(run)
            self.assertEqual(r['questions']['Q-world'],'partial')
            self.assertIn(('thinker-establish-answer','establish'),r['skills'])
            self.assertEqual(r['result']['analysis']['exact_c17']['resolved']['expected_steps'],'1')

    def test_mixed_success_keeps_unproved_initial_mean_open_in_graph(self):
        with tempfile.TemporaryDirectory() as d:
            run=seed(Path(d)/'run',mixed());r=execute(run)
            self.assertEqual(r['questions']['Q-resolve'],'partial')
            result=r['result']['analysis']['erasure_model']['resolved']
            self.assertEqual(result['expected_steps'],'not_certified')
            self.assertEqual(result['initial_survival'],'1/2')
            self.assertFalse(result['initial_in_closed_bad'])

    def test_rehashed_forgery_and_target_closure_are_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            request=zero_prior();run=seed(Path(d)/'run',request);adapter=ProbabilityAdapter(run)
            view=View(read_graph(run),0,{},[],[],CRITERIA);op=adapter.snapshot(view.graph).operations[0]
            work=run/'artifacts/review';work.mkdir();result=adapter.execute(view,op,None,work)
            adapter.validate(view,op,result)
            wrong=deepcopy(result);wrong.delta['update_questions'][-1]['changes']['answer_status']='answered'
            with self.assertRaisesRegex(ValueError,'Unsupported'):adapter.validate(view,op,wrong)
            path=work/'probability-result.json';value=json.loads(path.read_text());value['analysis']['A_reliable']['resolved']['expected_steps']='0'
            graph.write_json(path,value);wrong=adapter.result(value,path)
            with self.assertRaisesRegex(ValueError,'fresh proof'):adapter.validate(view,op,wrong)


if __name__=='__main__':unittest.main()
