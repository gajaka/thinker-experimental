from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import tempfile
import unittest

from examples.sequence_value.cases import cases,problem
from examples.sequence_value.verify import TapeOracle,traverse
from examples.sequence_value.study import TapeObserver,execute,compare
from thinker.contracts import View
from thinker.sequence_research import seed,SequenceAdapter
from thinker.sequence_value import evaluate,update,follow,parse_policy,myopic_policy,score,validate
from thinker.step_value import evaluate as one_step
from thinker.store import graph,read_graph


class SequenceValueTests(unittest.TestCase):
    def test_independent_complete_tape_oracle_for_all_controls(self):
        expected={'informative':('43/20','3'),'uninformative':('3','3'),
            'expensive':('3','3'),'known_method':('3/2','3/2'),'tight_budget':('5','5'),
            'perfect_calibration':('7/4','3')}
        for name,p in cases().items():
            with self.subTest(case=name):
                r=compare(p);self.assertEqual((r['two_step_risk'],r['myopic_risk']),expected[name])

    def test_calibration_has_no_immediate_target_information_but_changes_next_inquiry(self):
        p=problem();r=evaluate(p);tree=r['optimal_policies'][0]['policy']
        self.assertEqual(r['optimal_roots'],['observe:calibrate'])
        for z,expected in [('A','probe_A'),('B','probe_B')]:
            node,state=follow(p,tree,[dict(experiment='calibrate',outcome=z)])
            self.assertEqual(node['experiment'],expected)
            self.assertTrue(all(m['posterior']=={'fast':'1/2','slow':'1/2'} for m in state['retained'].values()))

    def test_rare_observation_does_not_refute_a_model(self):
        state=update(problem(),[dict(experiment='calibrate',outcome='A')])
        self.assertEqual(state['excluded'],[])
        self.assertEqual(state['retained']['B_reliable']['history_probability'],'1/10')
        self.assertNotIn('model_probability',state['retained']['B_reliable'])

    def test_only_zero_likelihood_model_is_excluded(self):
        state=update(problem(1),[dict(experiment='calibrate',outcome='B')])
        self.assertEqual(state['excluded'],['A_reliable'])
        self.assertEqual(list(state['retained']),['B_reliable'])

    def test_posteriors_normalize_and_use_all_observations(self):
        state=update(problem(),[dict(experiment='calibrate',outcome='A'),dict(experiment='probe_A',outcome='pass')])
        self.assertEqual(state['retained']['A_reliable']['posterior']['fast'],'9/10')
        self.assertEqual(state['retained']['B_reliable']['posterior']['fast'],'1/2')
        for m in state['retained'].values():self.assertEqual(sum(F(v) for v in m['posterior'].values()),1)
        self.assertEqual(state['spent'],'3/4')

    def test_fresh_conditional_minimax_is_not_the_committed_objective(self):
        p=problem();policy=evaluate(p)['optimal_policies'][0]['policy']
        node,state=follow(p,policy,[dict(experiment='calibrate',outcome='A')])
        q=deepcopy(p);q['horizon']=1;q['budget']=state['remaining_budget'];q['experiments']=[e for e in q['experiments'] if e['id']!='calibrate']
        q['research']['purposes'].pop('calibrate')
        for m in q['models']:m['prior']=state['retained'][m['id']]['posterior'];m['likelihood'].pop('calibrate')
        self.assertEqual(node['experiment'],'probe_A')
        self.assertEqual(evaluate(q)['optimal_roots'],['observe:reference'])

    def test_fixed_policy_scores_each_model_for_the_entire_trajectory(self):
        p=problem();r=evaluate(p);s=r['optimal_policies'][0]['by_model']
        self.assertEqual(s['A_reliable'],dict(loss='7/5',cost='3/4',total='43/20'))
        self.assertEqual(s['B_reliable'],s['A_reliable'])

    def test_one_step_agrees_with_previous_module_with_optional_stopping(self):
        p=problem();p['horizon']=1
        old={k:v for k,v in p.items() if k not in ('budget','observation_semantics','research')};old['version']=1
        a=one_step(old);b=evaluate(p)
        expected=min(F(a['stop_risk']),*(F(v['worst_total_risk']) for v in a['experiments'].values()))
        self.assertEqual(F(b['risk']),expected)

    def test_all_policy_paths_obey_budget_horizon_and_no_repeats(self):
        for p in (problem(budget='1/2'),problem(budget=1),problem()):
            r=evaluate(p);oracle=TapeOracle(p)
            for item in r['optimal_policies']:
                parse_policy(p,item['policy'])
                for tape in oracle.tapes:
                    _,spent,h=traverse(item['policy'],tape,oracle.costs)
                    self.assertLessEqual(F(spent,oracle.units),F(p['budget']))
                    self.assertLessEqual(len(h),p['horizon'])
                    self.assertEqual(len({v['experiment'] for v in h}),len(h))

    def test_stopping_ties_preserved(self):
        r=evaluate(problem(budget=0))
        self.assertEqual(r['optimal_roots'],['answer:deploy_candidate','answer:keep_alternative'])
        self.assertEqual(len(r['optimal_policies']),2)

    def test_myopic_stops_when_all_available_experiments_are_used(self):
        p=problem();p['experiments']=[q for q in p['experiments'] if q['id']=='reference']
        p['research']['purposes']={'reference':p['research']['purposes']['reference']}
        for m in p['models']:m['likelihood']={'reference':m['likelihood']['reference']}
        tree=myopic_policy(p)
        self.assertTrue(all(n['kind']=='answer' for n in tree['branches'].values()))
        self.assertEqual(score(p,tree)['risk'],'3')

    def test_missing_models_remain_unresolved(self):
        p=problem();p['models']=[]
        self.assertEqual(evaluate(p)['status'],'incomplete')

    def test_invalid_contracts_and_histories_rejected(self):
        for change in (lambda p:p.update(horizon=3),lambda p:p.update(budget=-1),
            lambda p:p.update(observation_semantics='unknown'),lambda p:p['research']['purposes'].pop('calibrate')):
            p=problem();change(p)
            with self.assertRaises(ValueError):validate(p)
        for h in ([dict(experiment='calibrate',outcome='X')],
                  [dict(experiment='calibrate',outcome='A')]*2):
            with self.assertRaises(ValueError):update(problem(),h)
        with self.assertRaises(ValueError):update(problem(budget=0),[dict(experiment='reference',outcome='pass')])

    def test_all_model_mismatch_is_explicit(self):
        p=problem()
        for m in p['models']:
            m['likelihood']['calibrate']={w:{'A':1,'B':0} for w in p['worlds']}
        self.assertEqual(update(p,[dict(experiment='calibrate',outcome='B')])['status'],'model_mismatch')

    def test_missing_or_overbudget_policy_branches_rejected(self):
        p=problem();tree=evaluate(p)['optimal_policies'][0]['policy']
        bad=deepcopy(tree);bad['branches'].pop('B')
        with self.assertRaises(ValueError):parse_policy(p,bad)
        p['budget']='1/4'
        with self.assertRaises(ValueError):parse_policy(p,tree)

    def test_policy_enumeration_bound_is_checked_before_materialization(self):
        p=problem();p['experiments']=[];p['research']['purposes']={}
        for m in p['models']:m['likelihood']={}
        for i in range(8):
            q='q'+str(i);p['experiments'].append(dict(id=q,cost=0,outcomes=['a','b','c','d']));p['research']['purposes'][q]='Compare a declared outcome.'
            for m in p['models']:m['likelihood'][q]={w:{z:'1/4' for z in ('a','b','c','d')} for w in p['worlds']}
        with self.assertRaisesRegex(ValueError,'policy-tree bound'):evaluate(p)

    def test_real_engine_follows_observation_and_keeps_target_partial(self):
        for signal in ('A','B'):
            with self.subTest(signal=signal),tempfile.TemporaryDirectory() as td:
                run=seed(Path(td)/'run',problem());observer=TapeObserver(dict(calibrate=signal,probe_A='pass',probe_B='fail',reference='pass'))
                r=execute(run,observer)
                self.assertEqual(r['engine']['status'],'complete',r['engine'])
                self.assertEqual([c['experiment'] for c in observer.calls],['calibrate','probe_'+signal])
                self.assertEqual(r['target_status'],'partial')
                self.assertIn('sequence-obs0-insight',(run/'GRAPH.txt').read_text())

    def test_planning_does_not_consult_the_observation_service(self):
        with tempfile.TemporaryDirectory() as td:
            run=seed(Path(td)/'run',problem())
            def forbidden(_):raise AssertionError('Planning read a hidden observation')
            adapter=SequenceAdapter(run,forbidden,forbidden)
            g=read_graph(run);request=adapter.request(g)
            a=adapter.plan(request)
            self.assertEqual(a['selected_policy']['experiment'],'calibrate')

    def test_forged_plan_evidence_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            run=seed(Path(td)/'run',problem());adapter=SequenceAdapter(run)
            g=read_graph(run);view=View(g,0,{},[],[],'test');op=adapter.snapshot(g).operations[0]
            work=run/'artifacts/test';work.mkdir();result=adapter.execute(view,op,None,work)
            adapter.validate(view,op,result)
            path=work/'sequence-result.json';v=json.loads(path.read_text());v['selected_policy']=dict(kind='answer',answer='deploy_candidate');graph.write_json(path,v)
            with self.assertRaisesRegex(ValueError,'Changed'):adapter.validate(view,op,result)

    def test_unregistered_observation_cannot_become_evidence(self):
        observer=TapeObserver(dict(calibrate='A'))
        request=dict(experiment='calibrate',history=[],input_sha256='input')
        receipt=observer.observe(request);observer.verify(request,receipt)
        receipt['outcome']='B'
        with self.assertRaises(ValueError):observer.verify(request,receipt)
        with self.assertRaises(ValueError):observer.observe(request)


if __name__=='__main__':unittest.main()
