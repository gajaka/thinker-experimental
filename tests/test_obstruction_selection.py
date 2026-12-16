"""Next-step selection, exact evidence scope and unchanged composite goals."""
import copy
from dataclasses import asdict, replace
from fractions import Fraction
import itertools
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from examples.obstruction_selection.study import candidate, catalog_for, seed, execute
from thinker import Engine, Limits
from thinker.contracts import View, Skill, ReviewContext
from thinker.obstruction_selection import (CRITERIA, ObstructionPolicy, ObstructionExecutor,
    ObstructionReviewer, measure, validate_measure, screen, valid_catalog)
from thinker.store import read_graph


class ObstructionSelectionTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)

    def run_case(self, case='mechanism-change', catalog=None, limit=36):
        run=self.root/str(len(list(self.root.iterdir())))
        seed(run,case,catalog);initial=read_graph(run)
        report=execute(run,Limits(max_attempts=limit,max_result_revisions=0))
        return run,initial,read_graph(run),report

    def actions(self,run):
        return [e['decision']['selected'] for e in json.loads((run/'engine.json').read_text())['events'] if e['kind']=='selected']

    def nodes(self,g): return {n['id']:n for n in g['nodes']}
    def view(self,g): return View(g,0,{},[],[],CRITERIA)

    def test_engine_selects_unblocked_mechanism_and_checks_it(self):
        run,initial,g,report=self.run_case()
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run),['screen','check:shared'])
        nodes=self.nodes(g)
        self.assertEqual(nodes['Q0']['answer_status'],'answered_yes')
        self.assertEqual(nodes['Q-retune-noise']['answer_status'],'answered_no')
        self.assertEqual(nodes['Q-silence-tracking']['answer_status'],'answered_no')
        self.assertEqual(nodes['Q-slow-shared-delay']['answer_status'],'answered_no')
        self.assertTrue(all(n['answer_status']=='open' for n in initial['nodes'] if n['kind']=='question'))

    def test_screening_does_not_answer_eligible_noise_or_goal(self):
        run,_,g,report=self.run_case(limit=1)
        nodes=self.nodes(g)
        self.assertEqual(report['status'],'budget')
        self.assertEqual(nodes['Q-shared-noise']['answer_status'],'open')
        self.assertEqual(nodes['Q-shared']['answer_status'],'open')
        self.assertEqual(nodes['Q0']['answer_status'],'open')

    def test_selection_does_not_call_measure_or_preview_outcome(self):
        run,_,g,_=self.run_case(limit=1)
        with patch('thinker.obstruction_selection.measure',side_effect=AssertionError('Outcome leak')):
            plan=ObstructionPolicy(run).decide(self.view(g))
        self.assertEqual(plan.selected,'check:shared')

    def test_escape_can_fail_and_next_candidate_is_reconsidered(self):
        run,_,g,report=self.run_case('failed-escape')
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run),['screen','check:opposed','check:shared'])
        nodes=self.nodes(g)
        self.assertEqual(nodes['Q-opposed']['answer_status'],'answered_no')
        self.assertEqual(nodes['Q-shared']['answer_status'],'answered_yes')
        self.assertIn('4 > cap 1',nodes['noise-opposed']['content'])

    def test_incomplete_enumeration_is_not_success_or_refutation(self):
        run,_,g,report=self.run_case('incomplete')
        self.assertEqual(report['status'],'partial')
        nodes=self.nodes(g)
        self.assertEqual(nodes['Q-shared-noise']['answer_status'],'open')
        self.assertEqual(nodes['Q0']['answer_status'],'open')
        self.assertNotIn('noise-shared',nodes)
        self.assertEqual(nodes['attempt-shared']['selection_attempt']['verdict'],'inconclusive')

    def test_exhaustion_is_not_global_impossibility(self):
        run,_,g,report=self.run_case('no-admissible')
        self.assertEqual(report['status'],'partial')
        self.assertEqual(self.actions(run),['screen'])
        self.assertEqual(self.nodes(g)['Q0']['answer_status'],'open')

    def test_missing_amplitude_premise_prevents_class_exclusion(self):
        run,_,g,report=self.run_case('premise-absent')
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run),['screen','check:retune'])
        self.assertNotIn('obstructed-retune',self.nodes(g))

    def test_looser_target_requires_fresh_applicability_check(self):
        run,_,g,report=self.run_case('looser-goal')
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run),['screen','check:retune'])
        self.assertNotIn('obstructed-retune',self.nodes(g))

    def test_name_and_position_do_not_encode_success(self):
        run,_,g,report=self.run_case('renamed-and-reordered')
        self.assertEqual(report['status'],'complete')
        self.assertEqual(self.actions(run),['screen','check:candidate-0'])

    def test_all_orders_have_same_selection_without_id_changes(self):
        c=catalog_for('mechanism-change')
        for items in itertools.permutations(c['candidates']):
            reordered=dict(c,candidates=list(items))
            eligible=[r['candidate'] for r in screen(reordered) if r['eligible']]
            self.assertEqual(eligible,['shared'])

    def test_goal_models_and_question_meanings_never_change(self):
        _,before,after,_=self.run_case('failed-escape')
        a,b=self.nodes(before),self.nodes(after)
        for ident,node in a.items():
            if node['kind']=='question':
                for field in ('meaning','purpose','context','assumption_ids','answer_contract','composition'):
                    self.assertEqual(node[field],b[ident][field])
            else:self.assertEqual(node,b[ident])

    def test_decision_keeps_excluded_alternatives_with_reasons(self):
        run,_,g,_=self.run_case(limit=1)
        plan=ObstructionPolicy(run).decide(self.view(g))
        self.assertEqual(len(plan.candidates),4)
        self.assertEqual(sum(a['eligible'] for a in plan.candidates),1)
        self.assertTrue(all(a['reason'] for a in plan.candidates))

    def test_exact_moment_checker_and_lean_formula_agree_over_grid(self):
        for mode,a,b,n in itertools.product(['independent','shared','opposed'],range(-2,3),range(-1,2),range(3)):
            item=candidate('grid',mode,gain=a,bias=b,amplitude=n)
            data=measure(item);validate_measure(item,data)
            coefficient={'independent':2,'shared':0,'opposed':4}[mode]
            self.assertEqual(Fraction(*data['mean']),b)
            self.assertEqual(Fraction(*data['variance']),coefficient*(a*n)**2)
            for x in (-10,0,7):
                values=[v+a*x for v in data['outcomes_at_zero']]
                self.assertEqual(Fraction(sum(values),4),a*x+b)

    def test_checker_rejects_forged_variance_and_partial_completion(self):
        item=candidate('bad','opposed');data=measure(item);data['variance']=[0,1]
        with self.assertRaises(ValueError):validate_measure(item,data)
        item['check_limit']=2;data=measure(item);data.update(mean=[0,1],variance=[0,1])
        with self.assertRaises(ValueError):validate_measure(item,data)

    def test_catalog_rejects_removed_goal_or_theorem_changes(self):
        for change in ('missing-goal','other-theorem','extra-premises'):
            c=catalog_for('mechanism-change')
            if change=='missing-goal':del c['goal']['deadline']
            if change=='other-theorem':c['theorem']='any prose theorem'
            if change=='extra-premises':c['premises']=[]
            with self.assertRaises(ValueError):valid_catalog(c)

    def test_biased_candidate_cannot_borrow_tracking_from_another(self):
        c=catalog_for('mechanism-change');c['candidates']=[candidate('biased','shared',bias=1)]
        run,_,g,report=self.run_case(catalog=c)
        self.assertEqual(report['status'],'partial')
        self.assertEqual(self.actions(run),['screen'])
        self.assertEqual(self.nodes(g)['Q-biased-tracking']['answer_status'],'answered_no')

    def test_reviewer_rejects_early_success_extra_claim_and_dropped_premise(self):
        run=self.root/'review';seed(run)
        g=read_graph(run);p=ObstructionPolicy(run);view=self.view(g);plan=p.decide(view)
        action=plan.candidates[0]
        skill=Skill(action['skill'],action['operation'],'',{}, {},'')
        workspace=run/'artifacts'/'review';workspace.mkdir()
        good=ObstructionExecutor(p).execute(view,action,skill,workspace)
        base=ReviewContext('after',view,asdict(plan),skill,good)
        reviewer=ObstructionReviewer(p)
        self.assertEqual(reviewer.assess('justification','',base).decision,'admit')
        delta=copy.deepcopy(good.delta)
        delta['update_questions'].append(dict(id='Q0',reason='Pretend done',changes=dict(answer_status='answered_yes',answer_ids=['tracking-shared'])))
        bad=replace(good,delta=delta)
        self.assertEqual(reviewer.assess('question','',replace(base,result=bad)).decision,'revise')
        delta=copy.deepcopy(good.delta)
        next(j for j in delta['add_inferences'] if j['id']=='class-inference-retune')['premises'].remove('class-theorem')
        self.assertEqual(reviewer.assess('justification','',replace(base,result=replace(good,delta=delta))).decision,'revise')

    def test_pause_resume_with_real_policy_continues(self):
        run=self.root/'resume';seed(run);p=ObstructionPolicy(run)
        stop=[True]
        engine=Engine(run,p,ObstructionExecutor(p),ObstructionReviewer(p),completion_criteria=CRITERIA,
            limits=Limits(max_attempts=36,max_result_revisions=0),should_stop=lambda:stop[0])
        self.assertEqual(engine.run()['status'],'paused')
        stop[0]=False
        self.assertEqual(engine.run(resume=True)['status'],'complete')


if __name__=='__main__':unittest.main()
