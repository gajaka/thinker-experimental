"""Control-flow tests with deterministic in-process components, never a model.

The finite observation is a fixture, not a discovery benchmark. Assertions
exercise admission boundaries, failed execution, revision, stops and recovery.
"""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from thinker import Engine, Limits, Plan, Result, Review, Stop
from thinker.engine import EngineError
from thinker.store import graph, read_graph


def plan(skill='thinker-justification', operation='check_counterexample'):
    c=dict(id='inspect',action='Check parity ambiguity in the declared finite domain',
           skill=skill,operation=operation,targets=['Q0'],
           expected_gain='A checked witness or an explicit absence within the finite search',
           cost='Four inputs',reason='The small declared domain permits an exhaustive check',
           evidence_plan='Store the actual input pairs and observation')
    return Plan([c],c['id'],'Use the available finite checker; this is a control fixture.')


class Planner:
    def __init__(self, fn=None):
        self.views=[]
        self.fn=fn or (lambda v: plan() if v.graph['revision']==0 else Stop('partial','Finite reading completed; no broader claim.'))

    def decide(self, view):
        self.views.append(copy.deepcopy(view))
        return self.fn(view)


class Executor:
    def __init__(self):
        self.calls=0
        self.revisions=0
        self.skills=[]

    def execute(self, view, action, skill, workspace):
        self.calls+=1
        self.skills.append(skill)
        observations=[(a,b) for a in range(4) for b in range(a+1,4) if a%2==b%2]
        assert (0,2) in observations
        artifact=workspace/'observations.json'
        artifact.write_text(json.dumps({'domain':[0,1,2,3],'equal_parity_distinct_inputs':observations}))
        run=workspace.parents[2]
        common=dict(context='C0',origin='Deterministic engine-control test fixture')
        e=dict(common,id='E1',kind='evidence',title='Finite observation',content='Enumerated distinct inputs with equal parity',
               evidence_kind='experiment',locator='observations.json',
               artifact=dict(path=str(artifact.relative_to(run)),sha256=hashlib.sha256(artifact.read_bytes()).hexdigest()))
        c=dict(common,id='C1',kind='counterexample',title='Parity loses information on the declared four inputs',
               content='0 and 2 are distinct and have equal parity.',status='observed',evidence_ids=['E1'])
        return Result('negative_result','Found a checked finite witness.',dict(add_nodes=[e,c],update_questions=[
            dict(id='Q0',reason='The finite witness defeats injectivity on this domain.',
                 changes=dict(answer_status='answered_no',answer_ids=['C1']))]),['E1'])

    def revise(self, view, action, skill, result, feedback, workspace):
        self.revisions+=1
        return result


class Reviewer:
    def __init__(self, fn=None):
        self.calls=[]
        self.fn=fn

    def assess(self, rider, instructions, context):
        assert '# Thinker' in instructions
        self.calls.append((context.stage,rider))
        if self.fn:
            return self.fn(rider,context)
        return Review('admit','Fixture assessment for '+rider+': limited to the explicitly enumerated finite domain.')


class EngineTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.run=Path(self.tmp.name)/'run'
        graph.init(self.run,'Determine whether parity identifies the input on {0,1,2,3}.',
                   'Does equal parity imply equal input on {0,1,2,3}?',max_steps=8)
        self.planner=Planner();self.executor=Executor();self.reviewer=Reviewer()

    def engine(self, **kw):
        return Engine(self.run,self.planner,self.executor,self.reviewer,**kw)

    def state(self):
        return json.loads((self.run/'engine.json').read_text())

    def test_controls_real_execution_reviews_and_admission(self):
        report=self.engine().run()
        self.assertEqual(report['status'],'partial')
        self.assertEqual(report['accepted_steps'],1)
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(self.reviewer.calls,[(stage,r) for stage in ('before','after') for r in graph.RIDERS])
        self.assertEqual(self.executor.skills[0].receipt['operation'],'check_counterexample')
        self.assertEqual(hashlib.sha256(self.executor.skills[0].instructions.encode()).hexdigest(),self.executor.skills[0].receipt['sha256'])
        self.assertEqual(read_graph(self.run)['nodes'][1]['answer_status'],'answered_no')
        self.assertNotEqual(report['status'],'complete')

    def test_before_veto_prevents_execution_and_reaches_next_decision(self):
        self.reviewer=Reviewer(lambda r,c:Review('revise' if r=='assumptions' else 'admit','Need a specified domain before execution.'))
        self.planner=Planner(lambda v:plan() if not v.feedback else Stop('blocked','Domain clarification required.'))
        report=self.engine().run()
        self.assertEqual(report['status'],'blocked')
        self.assertEqual(self.executor.calls,0)
        self.assertEqual(report['graph_revision'],0)
        self.assertEqual(len(self.reviewer.calls),4)
        self.assertEqual(self.planner.views[-1].feedback[0]['stage'],'before')

    def test_after_veto_revises_result_without_repeating_execution(self):
        def assess(r,c):
            return Review('revise' if c.stage=='after' and r=='justification' and c.result.summary!='Revised scope.' else 'admit','Retain the finite scope.')
        self.reviewer=Reviewer(assess)
        def revise(v,a,s,result,feedback,w):
            self.executor.revisions+=1
            return Result(result.outcome,'Revised scope.',result.delta,result.evidence_ids)
        self.executor.revise=revise
        report=self.engine().run()
        self.assertEqual(report['graph_revision'],1)
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(self.executor.revisions,1)
        self.assertEqual(len([x for x in self.reviewer.calls if x[0]=='after']),8)

    def test_repeated_veto_has_bounded_revisions_and_no_commit(self):
        self.reviewer=Reviewer(lambda r,c:Review('revise' if c.stage=='after' and r=='question' else 'admit','Interpretation unresolved.'))
        report=self.engine(limits=Limits(max_attempts=1,max_result_revisions=2)).run()
        self.assertEqual(report['status'],'budget')
        self.assertEqual(report['graph_revision'],0)
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(self.executor.revisions,2)

    def test_unknown_skill_never_executes(self):
        self.planner=Planner(lambda v:plan('not-registered','invented'))
        report=self.engine(limits=Limits(max_attempts=1)).run()
        self.assertEqual(report['graph_revision'],0)
        self.assertEqual(self.executor.calls,0)
        self.assertFalse(self.reviewer.calls)
        self.assertIn('Unknown selected skill',self.state()['feedback'][0]['message'])

    def test_incompatible_skill_target_never_executes(self):
        def choose(v):
            p=plan();p.candidates[0]['targets']=['G0'];return p
        self.planner=Planner(choose)
        self.engine(limits=Limits(max_attempts=1)).run()
        self.assertEqual(self.executor.calls,0)
        self.assertIn('incompatible target',self.state()['feedback'][0]['message'])

    def test_structural_rejection_is_returned_for_revision(self):
        original=self.executor.execute
        def bad(*args):
            r=original(*args);r.delta['update_questions'][0]['changes']['meaning']='A different question';return r
        def fix(v,a,s,r,feedback,w):
            self.executor.revisions+=1
            self.assertIn('immutable',feedback[0]['message'])
            r.delta['update_questions'][0]['changes'].pop('meaning');return r
        self.executor.execute=bad;self.executor.revise=fix
        report=self.engine().run()
        self.assertEqual(report['graph_revision'],1)
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(self.executor.revisions,1)
        self.assertEqual(read_graph(self.run)['nodes'][1]['meaning'],'Does equal parity imply equal input on {0,1,2,3}?')

    def test_executor_cannot_supply_reviews_or_other_control_fields(self):
        self.executor.execute=lambda *args:Result('progress','Untrusted packet control',{'reviews':{}})
        report=self.engine(limits=Limits(max_attempts=1,max_result_revisions=0)).run()
        self.assertEqual(report['graph_revision'],0)
        self.assertIn('engine-controlled',self.state()['feedback'][0]['message'])

    def test_tool_failure_does_not_refute_question(self):
        def fail(*a):raise RuntimeError('Proof search tool unavailable')
        self.executor.execute=fail
        report=self.engine().run()
        g=read_graph(self.run)
        self.assertEqual(g['nodes'][1]['answer_status'],'open')
        self.assertEqual(g['skill_history'][0]['outcome'],'tool_failure')
        self.assertEqual(len(g['nodes']),2)
        self.assertEqual(report['status'],'partial')

    def test_supported_complete_requires_declared_criteria_and_four_reviews(self):
        self.planner=Planner(lambda v:plan() if v.graph['revision']==0 else Stop('complete','Finite witness establishes failure on the declared domain.',['C1']))
        report=self.engine(completion_criteria='Record a checked finite witness or a complete finite injectivity check.').run()
        self.assertEqual(report['status'],'complete')
        self.assertEqual([r for s,r in self.reviewer.calls if s=='completion'],list(graph.RIDERS))

    def test_question_status_is_not_completion_evidence(self):
        self.planner=Planner(lambda v:Stop('complete','The question looks answered.',['Q0']))
        report=self.engine(limits=Limits(max_attempts=1),completion_criteria='Require a checked result.').run()
        self.assertEqual(report['status'],'budget')
        self.assertIn('supported results',self.state()['feedback'][0]['message'])

    def test_no_criteria_cannot_claim_completion(self):
        self.planner=Planner(lambda v:Stop('complete','Finished.',['C1']))
        self.engine(limits=Limits(max_attempts=1)).run()
        self.assertIn('No declared completion criteria',self.state()['feedback'][0]['message'])

    def test_completion_review_can_refuse_goal_claim(self):
        self.planner=Planner(lambda v:plan() if v.graph['revision']==0 else Stop('complete','Finite witness found.',['C1']))
        self.reviewer=Reviewer(lambda r,c:Review('revise' if c.stage=='completion' and r=='insight' else 'admit','The larger goal is not established.'))
        report=self.engine(limits=Limits(max_attempts=2),completion_criteria='A broader construction, not merely a counterexample.').run()
        self.assertEqual(report['status'],'budget')
        self.assertEqual(report['graph_revision'],1)
        self.assertEqual(self.state()['feedback'][0]['stage'],'completion')

    def test_noop_cannot_reset_stagnation_by_claiming_progress(self):
        self.planner=Planner(lambda v:plan())
        self.executor.execute=lambda *a:Result('progress','No change',{'update_questions':[dict(id='Q0',reason='Retain existing value',changes={'work_status':'candidate'})]})
        report=self.engine(limits=Limits(max_unproductive_attempts=2)).run()
        self.assertEqual(report['status'],'stalled')
        self.assertEqual(report['attempts'],2)
        self.assertFalse(any(e.get('counted_progress') for e in self.state()['events'] if e['kind']=='accepted'))

    def test_rejections_count_toward_stagnation_and_attempt_budget(self):
        self.planner=Planner(lambda v:plan('unknown','unknown'))
        report=self.engine(limits=Limits(max_attempts=7,max_unproductive_attempts=2)).run()
        self.assertEqual(report['status'],'stalled')
        self.assertEqual(report['attempts'],2)

    def test_time_budget_is_checked_after_callback(self):
        clock=[0.0]
        def slow(v):clock[0]+=11;return plan()
        self.planner=Planner(slow)
        report=self.engine(limits=Limits(max_seconds=10),clock=lambda:clock[0]).run()
        self.assertEqual(report['status'],'budget')
        self.assertEqual(self.executor.calls,0)
        self.assertGreaterEqual(report['elapsed_seconds'],11)

    def test_cancellation_preserves_draft_without_admitting_it(self):
        cancel=[False];original=self.executor.execute
        def execute(*a):r=original(*a);cancel[0]=True;return r
        self.executor.execute=execute
        report=self.engine(should_stop=lambda:cancel[0]).run()
        self.assertEqual(report['status'],'paused')
        self.assertEqual(report['graph_revision'],0)
        self.assertIn('result',self.state()['pending'])
        self.assertEqual(self.executor.calls,1)

    def test_interrupt_does_not_automatically_repeat_execution(self):
        def interrupt(*a):self.executor.calls+=1;raise KeyboardInterrupt()
        self.executor.execute=interrupt
        with self.assertRaises(KeyboardInterrupt):self.engine().run()
        report=self.engine().run()
        self.assertEqual(report['status'],'interrupted')
        self.assertEqual(self.executor.calls,1)
        self.planner=Planner(lambda v:Stop('blocked','Inspect interrupted execution before another experiment.'))
        report=self.engine().run(resume=True)
        self.assertEqual(report['status'],'blocked')
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(report['attempts'],2)

    def test_committed_journal_survives_interrupt_during_export(self):
        with patch.object(graph,'export',side_effect=KeyboardInterrupt()):
            with self.assertRaises(KeyboardInterrupt):self.engine().run()
        self.assertEqual(read_graph(self.run)['revision'],1)
        report=self.engine().run()
        self.assertEqual(report['accepted_steps'],1)
        self.assertEqual(self.executor.calls,1)
        self.assertIsNone(self.state()['pending'])
        self.assertEqual(json.loads((self.run/'graph.json').read_text())['revision'],1)
        self.assertEqual(len([e for e in self.state()['events'] if e['kind']=='accepted']),1)

    def test_export_failure_after_commit_is_reconciled_without_reexecution(self):
        original=graph.export;calls=[0]
        def once(g,r):
            calls[0]+=1
            if calls[0]==1:raise OSError('Simulated export failure after journal commit')
            original(g,r)
        with patch.object(graph,'export',side_effect=once):report=self.engine().run()
        self.assertEqual(report['graph_revision'],1)
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(report['status'],'partial')
        self.assertTrue(any(e['kind']=='accepted' and e['recovered'] for e in self.state()['events']))

    def test_stale_graph_is_not_overwritten(self):
        external=[False]
        def assess(r,c):
            if c.stage=='after' and r=='justification' and not external[0]:
                g=read_graph(self.run);p=graph.packet_template(g)
                p['decision']=copy.deepcopy(c.proposal)
                p['reviews']={phase:{rr:dict(decision='admit',note='Fixture external review') for rr in graph.RIDERS} for phase in ('before','after')}
                p['execution']=dict(outcome='inconclusive',summary='Concurrent external record',evidence_ids=[],skill_use=c.skill.receipt)
                graph.apply(self.run,p);external[0]=True
            return Review('admit','Preserve current scope.')
        self.reviewer=Reviewer(assess)
        report=self.engine().run()
        self.assertEqual(report['graph_revision'],1)
        self.assertEqual(len(read_graph(self.run)['nodes']),2)
        self.assertEqual(self.executor.calls,1)
        self.assertEqual(report['accepted_steps'],0)
        self.assertTrue(any('Stale' in str(e) for e in self.state()['events']))

    def test_mutating_callback_snapshot_cannot_mutate_accepted_graph(self):
        def choose(v):
            v.graph['nodes'][1]['meaning']='MUTATED'
            return plan() if v.graph['revision']==0 else Stop('partial','Fixture done.')
        self.planner=Planner(choose)
        self.engine().run()
        self.assertNotEqual(read_graph(self.run)['nodes'][1]['meaning'],'MUTATED')

    def test_second_engine_is_refused_while_first_owns_run(self):
        def choose(v):
            with self.assertRaisesRegex(EngineError,'Another engine'):self.engine()
            return Stop('partial','Lock checked.')
        self.planner=Planner(choose)
        self.assertEqual(self.engine().run()['status'],'partial')

    def test_limits_cannot_be_reset_by_reopening_engine(self):
        self.engine(limits=Limits(max_attempts=1)).run()
        with self.assertRaisesRegex(EngineError,'immutable'):self.engine(limits=Limits(max_attempts=20))
        self.assertEqual(self.engine().run()['status'],'budget')

    def test_invalid_limits_rejected(self):
        with self.assertRaisesRegex(EngineError,'Invalid'):self.engine(limits=Limits(max_attempts=0))
        self.assertFalse((self.run/'engine.json').exists())

    def test_pending_unfinished_process_stops_before_another_callback(self):
        self.engine()
        state=self.state();state['status']='running';state['pending']={'phase':'executing','attempt':1}
        graph.write_json(self.run/'engine.json',state)
        report=self.engine().run()
        self.assertEqual(report['status'],'interrupted')
        self.assertFalse(self.planner.views)
        self.assertEqual(self.executor.calls,0)

    def test_new_question_can_drive_the_next_action(self):
        targets=[]
        def choose(v):
            if v.graph['revision']>=2:return Stop('partial','Both control steps recorded.')
            p=plan('thinker-question-frame','clarify')
            if any(n['id']=='Qchild' for n in v.graph['nodes']):
                p.candidates[0]['targets']=['Qchild']
            return p
        def execute(v,a,s,w):
            targets.append(a['targets'])
            if a['targets']==['Q0']:
                q=graph.question('Qchild','Which input domain is intended?')
                return Result('progress','A missing definition becomes a subquestion.',{'add_nodes':[q],'update_questions':[
                    dict(id='Q0',reason='The domain needs clarification.',changes={'composition':dict(mode='custom',children=['Qchild'],rule='Resolve the domain before interpreting the broader inquiry.')})]})
            return Result('progress','The new question is now active.',{'update_questions':[
                dict(id='Qchild',reason='Selected by the next decision from the updated graph.',changes={'work_status':'active'})]})
        self.planner=Planner(choose);self.executor.execute=execute
        report=self.engine().run()
        self.assertEqual(targets,[['Q0'],['Qchild']])
        self.assertEqual(report['accepted_steps'],2)
        self.assertIn('Qchild',report['open_questions'])

    def test_malformed_review_is_not_treated_as_admission(self):
        self.reviewer=Reviewer(lambda r,c:Review('agree','Wrong decision vocabulary.'))
        report=self.engine(limits=Limits(max_attempts=1)).run()
        self.assertEqual(report['accepted_steps'],0)
        self.assertEqual(self.executor.calls,0)

    def test_accepted_step_budget_stops_without_declaring_success(self):
        journal=graph.read(self.run/'journal.json');journal['max_steps']=1
        graph.write_json(self.run/'journal.json',journal)
        report=self.engine().run()
        self.assertEqual(report['status'],'budget')
        self.assertEqual(report['accepted_steps'],1)
        self.assertEqual(self.executor.calls,1)

    def test_no_callbacks_after_an_immediate_stop_request(self):
        report=self.engine(should_stop=lambda:True).run()
        self.assertEqual(report['status'],'paused')
        self.assertEqual(report['attempts'],0)
        self.assertFalse(self.planner.views)


if __name__=='__main__':unittest.main()
