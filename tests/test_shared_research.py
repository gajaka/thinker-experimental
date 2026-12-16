"""Shared scheduling is exercised with real checkers and hostile contracts."""
import copy
from dataclasses import asdict, replace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from examples.shared_research.study import CASES, adapter_for, build_engine, execute, seed
from examples.shared_research import reachability
from thinker.contracts import Limits, Result, ReviewContext, Skill, Stop, View
from thinker.obligations import Finding
from thinker.research import (Fact, Literal, Registry, ResearchExecutor, ResearchPlanner,
                              ResearchReviewer, digest, validate_study)
from thinker.store import read_graph


class SharedResearchTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)

    def setup_case(self,case='obligation-transfer'):
        run=self.root/str(len(list(self.root.iterdir())));seed(run,case)
        adapter=adapter_for(run,case);planner=ResearchPlanner(adapter,adapter.registry())
        g=read_graph(run);s,_=planner.snapshot(g)
        return run,planner,View(g,0,{},[],[],s.criteria)

    def actions(self,run):
        return [e['decision']['selected'] for e in json.loads((run/'engine.json').read_text())['events'] if e['kind']=='selected']

    def result(self,run,p,v):
        plan=p.decide(v);a=next(x for x in plan.candidates if x['id']==plan.selected)
        sk=Skill(a['skill'],a['operation'],'',{}, {}, '')
        workspace=run/'artifacts'/'unit-check';workspace.mkdir()
        result=ResearchExecutor(p).execute(v,a,sk,workspace)
        return plan,a,sk,result

    def test_all_domains_run_with_legacy_decisions_disabled(self):
        expected={'obligation-refuted':'partial','growth-refuted':'partial','sensor-incomplete':'partial','graph-separated':'partial'}
        with patch('thinker.obligations.ObligationPlanner.decide',side_effect=AssertionError('legacy planner')), \
             patch('thinker.question_growth.GrowthPolicy.decide',side_effect=AssertionError('legacy growth')), \
             patch('thinker.obstruction_selection.ObstructionPolicy.decide',side_effect=AssertionError('legacy sensor')):
            for case in CASES:
                with self.subTest(case=case):
                    run,_,_=self.setup_case(case)
                    self.assertEqual(execute(run,case)['status'],expected.get(case,'complete'))

    def test_new_domain_uses_existing_adapter_and_two_checked_steps(self):
        run,_,_=self.setup_case('graph-path')
        self.assertEqual(execute(run,'graph-path')['status'],'complete')
        self.assertEqual(self.actions(run),['check:short-search','check:full-search'])
        records=[n['research_step'] for n in read_graph(run)['nodes'] if 'research_step' in n]
        self.assertEqual(records[0]['outcome'],'inconclusive')
        self.assertEqual(records[0]['changed_facts'],{})
        self.assertEqual(records[1]['changed_facts']['R']['after'],'established')

    def test_graph_checker_rejects_bad_path_and_nonclosed_separator(self):
        _,p,v=self.setup_case('graph-path');s,_=p.snapshot(v.graph)
        procedure=p.adapter.knowledge(v.graph)[0].procedures['full-search']
        self.assertFalse(reachability.verify(procedure,v.graph,Finding('established',{'path':['s','t']})))
        self.assertFalse(reachability.verify(procedure,v.graph,Finding('refuted',{'closed_set':['s','a']})))
        with patch.object(reachability,'search',side_effect=AssertionError('checker must not search')):
            self.assertTrue(reachability.verify(procedure,v.graph,Finding('established',{'path':['s','a','b','t']})))

    def test_goal_routes_cannot_mix_different_candidates(self):
        _,p,v=self.setup_case();base,_=p.snapshot(v.graph)
        # A real initial observation supplies only this synthetic scheduling fact.
        yes=Fact('yes',{'scope':'test'},('known-A',));no=Fact('open',{'scope':'test'})
        study=replace(base,facts=(yes,no),operations=(),goal=((Literal('yes'),Literal('open')),(Literal('open'),Literal('yes'))))
        with patch.object(p.adapter,'snapshot',return_value=study):
            self.assertEqual(p.decide(replace(v,completion_criteria=study.criteria)).status,'partial')

    def test_control_receipt_cannot_be_a_goal(self):
        _,p,v=self.setup_case();s,_=p.snapshot(v.graph)
        with self.assertRaisesRegex(ValueError,'Control'):
            validate_study(replace(s,facts=(Fact('x',{'scope':'control'},control=True),),operations=(),goal=((Literal('x'),),)),v.graph)

    def test_missing_support_and_contradictory_preconditions_are_rejected(self):
        _,p,v=self.setup_case();s,_=p.snapshot(v.graph)
        with self.assertRaisesRegex(ValueError,'Unknown support'):
            validate_study(replace(s,facts=tuple(replace(f,positive=('missing',)) if f.id=='B' else f for f in s.facts)),v.graph)
        bad=replace(s.operations[0],requires=(Literal('A'),Literal('A',False)))
        with self.assertRaisesRegex(ValueError,'Contradictory preconditions'):
            validate_study(replace(s,operations=(bad,)),v.graph)

    def test_unknown_handler_is_ineligible_with_reason(self):
        _,p,v=self.setup_case();p.registry=Registry()
        self.assertTrue(all(not c['eligible'] for c in p.inspect(v)[2]))
        self.assertEqual(p.decide(v).status,'partial')

    def test_conflict_blocks_and_negative_requires_negative_support(self):
        _,p,v=self.setup_case();s,_=p.snapshot(v.graph)
        facts={f.id:f for f in s.facts}
        self.assertFalse(p.holds(Literal('A',False),facts))
        facts['A']=replace(facts['A'],negative=('known-A',))
        with patch.object(p.adapter,'snapshot',return_value=replace(s,facts=tuple(facts.values()))):
            self.assertEqual(p.decide(v).status,'blocked')

    def test_all_alternatives_and_unsatisfied_dependencies_are_visible(self):
        _,p,v=self.setup_case();plan=p.decide(v)
        derive=next(c for c in plan.candidates if c['id']=='derive:transfer')
        self.assertFalse(derive['eligible']);self.assertIn('H',derive['reason'])
        self.assertEqual(plan.selected,'check:check-equality')
        self.assertEqual(len(plan.candidates),3)

    def test_operation_order_does_not_select_a_different_action(self):
        _,p,v=self.setup_case();s,_=p.snapshot(v.graph);expected=p.decide(v).selected
        with patch.object(p.adapter,'snapshot',return_value=replace(s,operations=tuple(reversed(s.operations)))):
            self.assertEqual(p.decide(v).selected,expected)

    def test_stale_binding_and_altered_receipt_are_rejected(self):
        run,p,v=self.setup_case();plan,a,sk,result=self.result(run,p,v)
        stale=copy.deepcopy(a);stale['research_action']['key']='wrong'
        with self.assertRaisesRegex(ValueError,'Stale'):p.operation(v,stale)
        delta=copy.deepcopy(result.delta)
        next(n for n in delta['add_nodes'] if 'research_step' in n)['research_step']['outcome']='inconclusive'
        ctx=ReviewContext('after',v,asdict(plan),sk,replace(result,delta=delta))
        self.assertEqual(ResearchReviewer(p).assess('justification','',ctx).decision,'revise')

    def test_inconclusive_cannot_smuggle_a_positive_effect(self):
        run,p,v=self.setup_case();plan,a,sk,result=self.result(run,p,v)
        delta=copy.deepcopy(result.delta);delta['add_nodes']=[n for n in delta['add_nodes'] if 'research_step' not in n]
        with self.assertRaisesRegex(ValueError,'Unresolved execution'):
            p.wrap(v,a,replace(result,outcome='inconclusive',delta=delta))

    def test_undeclared_effect_goal_change_and_history_deletion_rejected(self):
        run,p,v=self.setup_case();s,_=p.snapshot(v.graph)
        # The domain handler still produces a valid equality proof, but its
        # operation contract falsely declares that it only resolves B.
        bad=replace(s,operations=tuple(replace(o,resolves=('B',)) if o.id=='check:check-equality' else o for o in s.operations))
        original=p.adapter.snapshot
        with patch.object(p.adapter,'snapshot',side_effect=lambda g:bad if g is v.graph else original(g)):
            plan=p.decide(v);a=next(c for c in plan.candidates if c['id']==plan.selected)
            op=next(o for o in bad.operations if o.id==a['id']);workspace=run/'artifacts'/'raw';workspace.mkdir()
            raw=p.registry.handlers[op.handler].execute(v,op,None,workspace)
            with self.assertRaisesRegex(ValueError,'Undeclared scientific effect'):p.wrap(v,a,raw)
        plan=p.decide(v);a=next(c for c in plan.candidates if c['id']==plan.selected)
        for changed,message in [(replace(s,criteria='Different goal'),'Changed research goal'),
              (replace(s,facts=tuple(replace(f,positive=()) if f.id=='A' else f for f in s.facts)),'Discarded established history')]:
            with patch.object(p.adapter,'snapshot',side_effect=lambda g: s if g is v.graph else changed):
                with self.assertRaisesRegex(ValueError,message):p.wrap(v,a,Result('progress','bad effect'))

    def test_tool_failure_keeps_no_claim_and_selects_fallback(self):
        run,p,v=self.setup_case();adapter=p.adapter;original=adapter.execute_obligation
        def broken(view,op,skill,workspace):
            if op.inputs['native']['ref']=='check-equality':raise RuntimeError('Unavailable tool')
            return original(view,op,skill,workspace)
        with patch.object(adapter,'execute_obligation',side_effect=broken):
            r=build_engine(run,adapter).run()
        self.assertEqual(r['status'],'complete')
        self.assertEqual(self.actions(run),['check:check-equality','check:check-target'])
        records=[n['research_step'] for n in read_graph(run)['nodes'] if 'research_step' in n]
        self.assertEqual(records[0]['outcome'],'tool_failure');self.assertEqual(records[0]['changed_facts'],{})

    def test_incomplete_check_is_not_repeated_or_promoted(self):
        run,_,_=self.setup_case('sensor-incomplete');r=execute(run,'sensor-incomplete')
        self.assertEqual(r['status'],'partial');self.assertEqual(self.actions(run),['screen','check:shared'])
        self.assertEqual(next(n for n in read_graph(run)['nodes'] if n['id']=='Q-shared-noise')['answer_status'],'open')

    def test_resume_recomputes_from_retained_evidence(self):
        run,p,_=self.setup_case('graph-path')
        stop=lambda:len([n for n in read_graph(run)['nodes'] if 'research_step' in n])>=1
        first=build_engine(run,p.adapter,should_stop=stop).run()
        self.assertEqual(first['status'],'paused')
        engine=build_engine(run,p.adapter)
        second=engine.run(resume=True)
        self.assertEqual(second['status'],'complete')
        self.assertEqual(self.actions(run),['check:short-search','check:full-search'])

    def test_completion_criterion_cannot_be_substituted(self):
        run,p,_=self.setup_case();execute(run,'obligation-transfer');g=read_graph(run)
        self.assertEqual(p.decide(View(g,0,{},[],[],'different criterion')).status,'partial')


if __name__=='__main__':unittest.main()
