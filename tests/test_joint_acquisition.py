"""Policy values, resource invariants, independent enumeration and engine admission."""
import copy
from dataclasses import asdict, replace
from fractions import Fraction as F
import json
from pathlib import Path
import random
import tempfile
import unittest

from thinker.acquisition import AcquisitionProblem, AcquisitionPlanner, AcquisitionState, StagedAcquisitionPlanner
from thinker.acquisition_research import AcquisitionResearchPlanner
from thinker.observation_design import Sensor
from thinker.contracts import View, Skill, ReviewContext
from thinker.research import ResearchExecutor, ResearchReviewer
from thinker.store import graph, read_graph
from examples.circuit_diagnosis import joint, joint_model, study
from examples.circuit_diagnosis.joint_oracle import oracle
from examples.decision_mdp.acquisition_fixture import cost_contrast as contrast


class AcquisitionTests(unittest.TestCase):
    def test_combined_cost_can_reject_cheapest_installation(self):
        p=contrast();a=AcquisitionPlanner(p).decide(p.initial,3);b=StagedAcquisitionPlanner(p).decide(p.initial,3)
        self.assertEqual((a.action,a.probability,a.cost),('install:direct',1,4))
        self.assertEqual((b.action,b.probability,b.cost),('install:cheap',1,5))
        self.assertEqual(oracle(p)(p.initial,3),(1,4))

    def test_installation_changes_only_capability_and_budget(self):
        p=contrast();s=p.transition(p.initial,'install:cheap','installed')
        self.assertEqual(s.candidates,p.initial.candidates)
        self.assertEqual(p.posterior(s),p.posterior(p.initial))
        self.assertEqual((s.installed,s.budget),(('cheap',),4))
        self.assertNotIn('install:cheap',p.actions(s))
        self.assertEqual(AcquisitionPlanner(p).decide(s,0).probability,0)

    def test_installation_requires_a_later_reading(self):
        p=contrast()
        for h in (0,1):
            d=AcquisitionPlanner(p).decide(p.initial,h)
            self.assertEqual((d.action,d.probability,d.cost),(None,0,0))
        self.assertEqual(AcquisitionPlanner(p).decide(p.initial,2).action,'install:direct')

    def test_queries_need_access_and_budget_and_reject_impossible_outputs(self):
        p=contrast()
        with self.assertRaises(ValueError):p.transition(p.initial,'probe:q0','["0"]')
        s=p.transition(p.initial,'install:direct','installed')
        with self.assertRaises(ValueError):p.transition(s,'probe:q0','["absent"]')
        s=replace(s,budget=F(1));self.assertFalse(any(a.startswith('probe:') for a in p.actions(s)))

    def test_nonuniform_prior_is_preserved_and_used(self):
        base={'q':{'a':'a','b':'b','c':'b'}}
        p=AcquisitionProblem(base,(),{'a':F(4,5),'b':F(1,10),'c':F(1,10)},1)
        d=AcquisitionPlanner(p).decide(p.initial,1)
        self.assertEqual(d.probability,F(4,5))
        s=p.transition(p.initial,'test:q','b')
        self.assertEqual(p.posterior(s),{'b':F(1,2),'c':F(1,2)})

    def test_no_access_or_budget_does_not_create_an_answer(self):
        p=contrast()
        for sensors,budget in [(tuple(replace(s,available=False) for s in p.sensors),5),(p.sensors,0)]:
            q=AcquisitionProblem(p.baseline,sensors,p.prior,budget,2)
            self.assertEqual(AcquisitionPlanner(q).decide(q.initial,5).action,None)

    def test_invalid_model_inputs_are_rejected(self):
        p=contrast()
        for kw in [dict(budget=0.5),dict(prior=dict.fromkeys(p.hypotheses,F(1,3))),dict(reading_cost=0),
                   dict(sensors=(replace(p.sensors[0],queries={}),)),dict(budget=True)]:
            args=dict(baseline=p.baseline,sensors=p.sensors,prior=p.prior,budget=5,reading_cost=2);args.update(kw)
            with self.assertRaises(ValueError):AcquisitionProblem(**args)

    def test_state_limit_is_failure_not_an_optimality_claim(self):
        p=contrast()
        with self.assertRaises(ValueError):AcquisitionPlanner(p,max_states=1).decide(p.initial,3)

    def test_random_models_match_independent_mask_recursion(self):
        rng=random.Random(48109)
        for _ in range(40):
            hs=tuple('h%d'%i for i in range(rng.randint(2,5)))
            raw={h:rng.randint(1,5) for h in hs};total=sum(raw.values())
            base={q:{h:str(rng.randrange(2)) for h in hs} for q in ('a','b')}
            sensors=tuple(Sensor('s%d'%i,F(rng.randrange(3)),rng.choice([True,True,False]),
                          {q:{h:rng.randrange(3) for h in hs} for q in base}) for i in range(rng.randrange(4)))
            p=AcquisitionProblem(base,sensors,{h:F(raw[h],total) for h in hs},rng.randrange(6))
            horizon=rng.randrange(5);d=AcquisitionPlanner(p).decide(p.initial,horizon)
            self.assertEqual((d.probability,d.cost),oracle(p)(p.initial,horizon))
            staged=StagedAcquisitionPlanner(p).decide(p.initial,horizon)
            self.assertGreaterEqual((d.probability,-d.cost),(staged.probability,-staged.cost))


class JointEngineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory(prefix='thinker-joint-tests-')
        cls.root=Path(cls.tmp.name)
        cls.p=joint_model.checked_problem(joint_model.config())
        cls.solver=AcquisitionPlanner(cls.p)
        cls.run_path=joint.seed(cls.root/'success')
        cls.summary=joint.execute(cls.run_path,'10/sa0',shared=(cls.p,cls.solver))

    @classmethod
    def tearDownClass(cls):cls.tmp.cleanup()

    def before(self, action):
        journal=json.loads((self.run_path/'journal.json').read_text())
        index=next(i for i,e in enumerate(journal['events']) if e['decision']['selected']==action)
        g=graph.replay(dict(journal,events=journal['events'][:index]),self.run_path)
        a=joint.Adapter(self.run_path,shared=(self.p,self.solver))
        p=AcquisitionResearchPlanner(a,a.registry(study.Circuit(a.bench,'10/sa0')));a.planner=p
        return a,p,View(g,index-1,{},[],[],joint.CRITERION)

    def test_default_ties_staged_and_graph_keeps_subquestions(self):
        d=StagedAcquisitionPlanner(self.p).decide(self.p.initial,5)
        self.assertEqual((d.probability,d.cost),(1,F(35,13)))
        self.assertEqual(self.summary['expected_cost'],'35/13')
        self.assertEqual(self.summary['actions'],['test:01110','install:10','probe:00000'])
        ns={n['id']:n for n in read_graph(self.run_path)['nodes']}
        self.assertEqual(ns['Q0']['answer_status'],'answered_conditionally')
        self.assertEqual(ns['Q0']['composition']['children'],['Q-physical','Q-acquire','Q-observe'])

    def test_plans_are_independent_of_simulator_hidden_fault(self):
        a,p,v=self.before('probe:00000')
        other=AcquisitionResearchPlanner(a,a.registry(study.Circuit(a.bench,'22/sa1')))
        self.assertEqual(p.decide(v),other.decide(v))
        self.assertEqual(a.state(v.graph)[0].candidates,('10/sa0','22/sa1'))
        self.assertEqual(a.snapshot(v.graph).facts[0].status,'open')

    def test_rehashed_forged_installation_record_is_rejected(self):
        a,p,v=self.before('install:10');plan=p.decide(v)
        action=next(c for c in plan.candidates if c['id']==plan.selected)
        skill=Skill(action['skill'],action['operation'],'',{}, {},'')
        workspace=self.run_path/'artifacts/forgery';workspace.mkdir()
        result=ResearchExecutor(p).execute(v,action,skill,workspace)
        context=ReviewContext('after',v,asdict(plan),skill,result);r=ResearchReviewer(p)
        self.assertEqual(r.assess('justification','',context).decision,'admit')
        wrong=copy.deepcopy(result);path=workspace/'acquisition.json';payload=json.loads(path.read_text())
        payload['value']['after']['candidates']=['10/sa0'];study.write_json(path,payload)
        ev=next(n for n in wrong.delta['add_nodes'] if n['kind']=='evidence');ev['artifact']['sha256']=study.sha(path)
        self.assertEqual(r.assess('justification','',replace(context,result=wrong)).decision,'revise')

    def test_low_budget_gain_is_present_without_probes(self):
        p=joint_model.checked_problem(joint_model.config(budget=2,horizon=2))
        d=AcquisitionPlanner(p).decide(p.initial,2);s=StagedAcquisitionPlanner(p).decide(p.initial,2)
        no=AcquisitionPlanner(p,('test',)).decide(p.initial,2)
        self.assertEqual((d.probability,s.probability),(F(7,13),F(6,13)))
        self.assertEqual((d.probability,d.cost),(no.probability,no.cost))

    def test_zero_horizon_engine_reports_partial_without_spending(self):
        run=joint.seed(self.root/'no-time',horizon=0)
        s=joint.execute(run,'10/sa0')
        self.assertEqual((s['engine']['status'],s['spent'],s['actions']),('partial','0',[]))


if __name__=='__main__':unittest.main()
