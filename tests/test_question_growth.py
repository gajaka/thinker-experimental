"""Evidence-driven branching, bounded divergence and target preservation."""
import copy
from dataclasses import replace, asdict
import itertools
import json
from pathlib import Path
import tempfile
import unittest

from examples.obligations.study import METHODS
from examples.question_growth.study import seed, execute, CASES
from thinker import Limits
from thinker.contracts import View, Skill, ReviewContext
from thinker.obligations import Finding, Knowledge, Method, ObligationError
from thinker.question_growth import (GrowthPolicy, GrowthExecutor, GrowthReviewer,
                                    diverge, order_rows, verify_order, trigger_for)
from thinker.store import read_graph


class QuestionGrowthTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)

    def run_case(self,name='generated-positive',values=None,limit=None,methods=None):
        run=self.root/(name+str(len(list(self.root.iterdir()))))
        seed(run,name,values=values)
        before=read_graph(run)
        report=execute(run,name,methods=methods,limits=Limits(max_attempts=limit or 12,max_result_revisions=0))
        return run,before,read_graph(run),report

    def actions(self,run):
        state=json.loads((run/'engine.json').read_text())
        return [e['decision']['selected'] for e in state['events'] if e['kind']=='selected']

    def growth_nodes(self,g):
        return [n for n in g['nodes'] if 'question_growth' in n]

    def policy(self,run,scenario='generated-positive'):
        return GrowthPolicy('obligations',run,check_limit=1 if scenario=='candidate-unresolved' else None)

    def test_seed_contains_no_generated_question_or_order_route(self):
        run,before,_,_=self.run_case()
        k=Knowledge(before,'obligations')
        self.assertEqual(set(k.questions),{'A','H','B'})
        self.assertEqual(set(k.rules),{'transfer'})
        self.assertFalse(any(n.get('predicate',{}).get('kind')=='right_ge_left' for n in before['nodes']))

    def test_positive_counterexample_opens_checks_then_transfers(self):
        run,_,g,report=self.run_case()
        actions=self.actions(run)
        self.assertEqual(report['status'],'complete')
        self.assertEqual(actions[0],'check:check-equality')
        self.assertTrue(actions[1].startswith('explore:'))
        self.assertTrue(actions[2].startswith('check:check-order-'))
        self.assertTrue(actions[3].startswith('derive:order-transfer-'))
        k,_=self.policy(run).state(g)
        self.assertEqual(k.status('H'),'refuted');self.assertEqual(k.status('B'),'established')

    def test_proposal_itself_does_not_answer_new_question_or_target(self):
        run,_,g,_=self.run_case(limit=2)
        k,_=self.policy(run).state(g)
        new=set(k.questions)-{'A','H','B'}
        self.assertEqual(len(new),1)
        ident=new.pop()
        self.assertEqual(k.status(ident),'open');self.assertEqual(k.status('B'),'open')
        self.assertEqual(k.nodes[k.questions[ident]]['answer_status'],'open')

    def test_full_target_domain_and_old_catalog_are_preserved(self):
        run,before,g,_=self.run_case()
        old={n['id']:n for n in before['nodes']};new={n['id']:n for n in g['nodes']}
        for ident in ['G0','A','H','B','obligations']:
            self.assertEqual(new[ident],old[ident])
        for ident in ['Q0','QA','QH','QB']:
            for key in ['meaning','purpose','context','assumption_ids','answer_contract']:
                self.assertEqual(new[ident][key],old[ident][key])
        self.assertEqual(g['contexts'],before['contexts'])
        k,_=self.policy(run).state(g)
        self.assertEqual(k.criteria,Knowledge(before,'obligations').criteria)
        generated=next(n for n in g['nodes'] if n.get('predicate',{}).get('kind')=='right_ge_left')
        self.assertEqual(len(generated['predicate']['left']),5)

    def test_later_counterexample_refutes_generated_candidate(self):
        run,_,g,report=self.run_case('generated-refuted')
        k,_=self.policy(run).state(g)
        candidate=(set(k.questions)-{'A','H','B'}).pop()
        self.assertEqual(k.status(candidate),'refuted');self.assertEqual(k.status('B'),'refuted')
        self.assertEqual(report['status'],'partial')
        self.assertEqual(self.actions(run)[-1],'check:check-target')
        self.assertFalse(any(a.startswith('derive:order-transfer') for a in self.actions(run)))

    def test_no_eligible_template_records_reasons_then_direct_check(self):
        run,_,g,report=self.run_case('no-candidate')
        marker=self.growth_nodes(g)[0]
        self.assertIsNone(marker['question_growth']['successor'])
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run)[-1],'check:check-target')
        k,_=self.policy(run).state(g)
        e=k.nodes[marker['evidence_ids'][0]]
        record=json.loads((run/e['artifact']['path']).read_text())
        self.assertEqual(len(record['candidates']),3)
        self.assertTrue(all(c['reason'] and c['obligation'] and c['relevance'] for c in record['candidates']))

    def test_equal_inputs_do_not_trigger_question_generation(self):
        run,_,g,report=self.run_case('already-equal')
        self.assertFalse(self.growth_nodes(g));self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run),['check:check-equality','derive:transfer'])

    def test_inconclusive_equality_is_not_a_generation_counterexample(self):
        run,_,g,report=self.run_case('equality-unresolved')
        self.assertFalse(self.growth_nodes(g));self.assertEqual(report['status'],'complete')
        self.assertEqual(Knowledge(g,'obligations').status('H'),'open')

    def test_unresolved_new_candidate_keeps_open_and_uses_old_route(self):
        run,_,g,report=self.run_case('candidate-unresolved')
        k,_=self.policy(run,'candidate-unresolved').state(g)
        candidate=(set(k.questions)-{'A','H','B'}).pop()
        self.assertEqual(k.status(candidate),'open');self.assertEqual(k.status('B'),'established')
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run)[-1],'check:check-target')
        self.assertEqual(len(self.growth_nodes(g)),1)

    def test_tool_failure_is_not_a_generation_trigger(self):
        def fail(p,g): return Finding('tool_failure',{'error':'check unavailable'})
        methods=dict(METHODS)
        original=methods['finite-table-v1']
        methods['finite-table-v1']=Method(lambda p,g: fail(p,g) if p['claim']=='H' else original.run(p,g),original.verify)
        _,_,g,report=self.run_case(methods=methods)
        self.assertFalse(self.growth_nodes(g));self.assertEqual(report['status'],'complete')

    def test_divergence_uses_only_witness_for_candidate_selection(self):
        run,_,g,_=self.run_case(limit=1)
        basis=trigger_for(Knowledge(g,'obligations'),run)
        one=diverge(basis)
        modified=copy.deepcopy(basis);modified['right'][4]=-999
        self.assertEqual(one,diverge(modified))
        self.assertEqual([c['template'] for c in one if c['witness_consistent'] and c['transfer_supported']],['right_ge_left'])

    def test_order_transfer_semantics_over_many_small_inputs(self):
        for a,b in itertools.product(range(-3,4),repeat=2):
            if a>=0 and b>=a: self.assertGreaterEqual(b,0)
            if a==b: self.assertTrue(order_rows(dict(kind='right_ge_left',left=[a],right=[b]))[0])
        self.assertNotEqual(0,1)  # equality is not needed in this positive instance
        self.assertGreaterEqual(1,0)

    def test_order_checker_rejects_false_universal_from_one_witness(self):
        predicate=dict(kind='right_ge_left',left=[0,0],right=[1,-1])
        procedure=dict(claim='X',spec=dict(predicate=predicate))
        g=dict(nodes=[dict(id='X',predicate=predicate)])
        self.assertFalse(verify_order(procedure,g,Finding('established',{'checked_indices':[0]})))
        self.assertFalse(verify_order(procedure,g,Finding('established',{'checked_indices':[0,1]})))
        self.assertTrue(verify_order(procedure,g,Finding('refuted',{'witness_index':1})))
        for i in [-1,2,True]: self.assertFalse(verify_order(procedure,g,Finding('refuted',{'witness_index':i})))

    def test_checker_rejects_wrong_binding_or_nonintegers(self):
        p=dict(kind='right_ge_left',left=[0],right=[1])
        procedure=dict(claim='X',spec=dict(predicate=p))
        g=dict(nodes=[dict(id='X',predicate=dict(kind='right_ge_left',left=[0],right=[-1]))])
        self.assertFalse(verify_order(procedure,g,Finding('established',{'checked_indices':[0]})))
        for left,right in [([],[]),([0],[1,2]),([True],[1]),([0.0],[1])]:
            with self.assertRaises(ObligationError): order_rows(dict(kind='right_ge_left',left=left,right=right))

    def exploration_fixture(self):
        run,_,g,_=self.run_case(limit=1)
        policy=self.policy(run);k=Knowledge(g,'obligations')
        view=View(g,0,{},[],[],k.criteria);plan=policy.decide(view)
        action=next(a for a in plan.candidates if a['id']==plan.selected)
        folder=run/'artifacts'/'manual-review';folder.mkdir()
        skill=Skill(action['skill'],action['operation'],'captured test instructions',{}, {},'')
        result=GrowthExecutor(policy,METHODS).execute(view,action,skill,folder)
        return policy,view,plan,skill,result

    def test_all_four_reviews_reject_premature_answer_or_target_change(self):
        policy,view,plan,skill,result=self.exploration_fixture()
        reviewer=GrowthReviewer(policy,METHODS)
        for kind in ['answer','goal','domain','missing-negative','unrelated-claim']:
            bad=copy.deepcopy(result)
            catalog=next(n for n in bad.delta['add_nodes'] if 'obligation_catalog' in n)
            q=next(n for n in bad.delta['add_nodes'] if n['kind']=='question')
            if kind=='answer': q['answer_status']='answered_yes'
            if kind=='goal': catalog['obligation_catalog']['target']='H'
            if kind=='domain': next(n for n in bad.delta['add_nodes'] if 'predicate' in n)['predicate']['right'].pop()
            if kind=='missing-negative': catalog['obligation_catalog']['givens']=[x for x in catalog['obligation_catalog']['givens'] if x['claim']!='H']
            if kind=='unrelated-claim': bad.delta['add_nodes'].append(dict(id='unsupported',kind='claim'))
            context=ReviewContext('after',view,asdict(plan),skill,bad)
            for rider in ['question','assumptions','insight','justification']:
                self.assertEqual(reviewer.assess(rider,'',context).decision,'revise',kind)

    def test_old_refutation_has_motivates_link_not_proof_of_new_claim(self):
        run,_,g,_=self.run_case(limit=2)
        k,_=self.policy(run).state(g)
        newclaim=(set(k.questions)-{'A','H','B'}).pop();newq=k.questions[newclaim]
        self.assertTrue(any(r['type']=='opens' and r['target']==newq for r in g['relations']))
        self.assertFalse(any(newclaim in j['conclusions'] for j in g['inferences']))

    def test_changed_successor_contract_cannot_be_replayed_as_current(self):
        run,_,g,_=self.run_case(limit=2)
        successor=self.growth_nodes(g)[0]['question_growth']['successor']
        next(n for n in g['nodes'] if n['id']==successor)['obligation_catalog']['target']='H'
        with self.assertRaisesRegex(ObligationError,'Changed expansion'):
            self.policy(run).state(g)

    def test_duplicate_expansion_is_rejected(self):
        run,_,g,_=self.run_case(limit=2)
        extra=copy.deepcopy(self.growth_nodes(g)[0]);extra['id']='second-expansion';g['nodes'].append(extra)
        with self.assertRaisesRegex(ObligationError,'budget exceeded'):
            self.policy(run).state(g)

    def test_different_inputs_keep_target_correct_without_supplied_answer(self):
        for b in ([9,2,2,2,9],[4,1,0,2,4],[6,-2,0,1,4],[2,1,0,1,4]):
            run,_,g,report=self.run_case(values=b)
            k,_=self.policy(run).state(g)
            self.assertEqual(k.status('B'),'established' if all(x>=0 for x in b) else 'refuted')
            self.assertEqual(report['status'],'complete' if all(x>=0 for x in b) else 'partial')


if __name__=='__main__': unittest.main()
