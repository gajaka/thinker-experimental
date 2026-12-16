import copy
from dataclasses import replace, asdict
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from thinker.catalogue_check import CatalogueOracle, canonical, request, state, CheckedResearchPlanner
from thinker.contracts import View, Result, Skill
from thinker.method_contract import check_effects
from thinker.obligations import Finding
from thinker.research import Fact, ResearchExecutor, ResearchPlanner, Literal
from thinker.store import read_graph
from examples.method_contracts import scheduling
from examples.method_contracts.study import engine
from examples.shared_research.study import CASES, seed as old_seed, adapter_for
from examples.goal_selection.cases import affine_request
from examples.goal_selection.study import seed as goal_seed, validate_source
from thinker.goal_analysis import GoalAnalysisAdapter


class MethodContractTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='thinker-contract-tests-');self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name);self.oracle=CatalogueOracle()

    def fixture(self):
        run=goal_seed(self.root/'base',affine_request());a=GoalAnalysisAdapter(run,validate_source)
        g=read_graph(run);p=ResearchPlanner(a,a.registry());s,_=p.snapshot(g)
        return run,a,p,s,View(g,0,{},[],[],s.criteria)

    def accepted(self,s,t,o,outcome):
        try:check_effects(s,t,o,outcome);python=True
        except ValueError:python=False
        lean=self.oracle.call(canonical(request(s,mode='effects',after=state(t),selected=o.id,outcome=outcome)))['accepted']
        self.assertEqual(python,lean);return python

    def test_existing_domains_use_same_parametric_gate(self):
        for name in CASES:
            with self.subTest(name=name):
                run=self.root/name;old_seed(run,name);a=adapter_for(run,name)
                r=engine(run,a).run()
                expected='partial' if name in ('obligation-refuted','growth-refuted','sensor-incomplete','graph-separated') else 'complete'
                self.assertEqual(r['status'],expected,r)
                records=[json.loads(l) for l in (run/'catalogue_checks.jsonl').read_text().splitlines()]
                self.assertTrue(any(x['input']['mode']=='effects' for x in records))

    def test_new_catalogue_changes_path_from_results(self):
        expected={'quick-witness':('complete','established',['check:capacity','check:quick']),
            'search-witness':('complete','established',['check:capacity','check:quick','check:full']),
            'capacity-refutation':('complete','refuted',['check:capacity']),
            'release-refutation':('complete','refuted',['check:capacity','check:quick','check:full']),
            'precedence-cycle':('complete','refuted',['check:capacity','check:quick','check:full']),
            'missing-full-method':('partial','open',['check:capacity','check:quick'])}
        for name,(problem,full) in scheduling.cases().items():
            with self.subTest(name=name):
                run=scheduling.seed(self.root/name,problem,full);a=scheduling.SchedulingAdapter(run);r=engine(run,a).run()
                st=json.loads((run/'engine.json').read_text())
                selected=[e['decision']['selected'] for e in st['events'] if e['kind']=='selected']
                self.assertEqual((r['status'],a.snapshot(read_graph(run)).facts[0].status,selected),expected[name])

    def test_protected_fact_and_goal_cannot_change(self):
        _,_,_,s,_=self.fixture();op=s.operations[0]
        wrong=replace(s,facts=tuple(replace(f,meaning={'changed':True}) if f.id=='region' else f for f in s.facts))
        self.assertFalse(self.accepted(s,wrong,op,'progress'))
        self.assertFalse(self.accepted(s,replace(s,criteria='A different question'),op,'progress'))

    def test_only_declared_effects_are_allowed(self):
        _,_,_,s,_=self.fixture();op=s.operations[0]
        good=replace(s,facts=(replace(s.facts[0],positive=('proof',)),)+s.facts[1:])
        self.assertTrue(self.accepted(s,good,op,'progress'))
        wrong=replace(s,facts=(s.facts[0],replace(s.facts[1],positive=('proof',)))+s.facts[2:])
        self.assertFalse(self.accepted(s,wrong,op,'progress'))
        self.assertFalse(self.accepted(s,good,op,'inconclusive'))
        self.assertFalse(self.accepted(s,good,op,'tool_failure'))

    def test_old_negative_evidence_cannot_disappear(self):
        _,_,_,s,_=self.fixture();op=s.operations[0]
        supported=replace(s,facts=(replace(s.facts[0],negative=('refutation',)),)+s.facts[1:])
        self.assertFalse(self.accepted(supported,s,op,'progress'))
        self.assertFalse(self.accepted(s,replace(s,facts=s.facts[1:]),op,'progress'))

    def test_expansion_requires_permission_and_open_facts(self):
        _,_,_,s,_=self.fixture();op=s.operations[0]
        new=Fact('new-question',{'meaning':'A new unresolved inquiry'})
        t=replace(s,facts=s.facts+(new,))
        self.assertFalse(self.accepted(s,t,op,'progress'))
        expand=replace(op,kind='expand');s=replace(s,operations=(expand,)+s.operations[1:]);t=replace(t,operations=s.operations)
        self.assertTrue(self.accepted(s,t,expand,'progress'))
        wrong=replace(t,facts=t.facts[:-1]+(replace(new,positive=('invented',)),))
        self.assertFalse(self.accepted(s,wrong,expand,'progress'))
        self.assertFalse(self.accepted(s,t,expand,'inconclusive'))

    def test_semantic_number_type_is_not_silently_changed(self):
        _,_,_,s,_=self.fixture();op=s.operations[0]
        s=replace(s,facts=(replace(s.facts[0],meaning={'value':1}),)+s.facts[1:])
        t=replace(s,facts=(replace(s.facts[0],meaning={'value':1.0}),)+s.facts[1:])
        self.assertFalse(self.accepted(s,t,op,'progress'))

    def test_unknown_outcome_is_rejected(self):
        _,_,_,s,_=self.fixture();op=replace(s.operations[0],outcomes={'progress':'Only this result'})
        s=replace(s,operations=(op,)+s.operations[1:])
        self.assertFalse(self.accepted(s,s,op,'negative_result'))

    def test_effect_oracle_veto_prevents_wrapping(self):
        run,a,_,s,v=self.fixture();p=CheckedResearchPlanner(a,a.registry())
        action=next(c for c in p.decide(v).candidates if c['id']=='check:source')
        workspace=run/'artifacts/raw';workspace.mkdir()
        _,_,op=p.operation(v,action);raw=p.registry.handlers[op.handler].execute(v,op,None,workspace)
        with patch.object(p.oracle,'call',return_value={'accepted':False}):
            with self.assertRaisesRegex(ValueError,'Lean rejected'):p.wrap(v,action,raw)

    def test_forged_schedule_and_incomplete_refutation_fail_independent_check(self):
        for name in ('search-witness','release-refutation'):
            problem,full=scheduling.cases()[name];run=scheduling.seed(self.root/name,problem,full);g=read_graph(run)
            proc=next(n for n in g['nodes'] if n['id']=='obligations')['obligation_catalog']['procedures'][-1]
            finding=scheduling.execute(proc,g)
            with patch.object(scheduling,'earliest',side_effect=AssertionError('must not reuse executor')):
                self.assertTrue(scheduling.verify(proc,g,finding))
                broken=copy.deepcopy(finding.payload)
                if 'schedule' in broken:broken['schedule'][0]['end']+=1
                else:broken['orders'].pop()
                self.assertFalse(scheduling.verify(proc,g,Finding(finding.verdict,broken)))

    def test_unavailable_or_renamed_methods_do_not_need_lean_changes(self):
        run,a,p,s,v=self.fixture()
        ops=tuple(replace(o,id='renamed-'+str(i)) for i,o in enumerate(reversed(s.operations)))
        changed=replace(s,operations=ops)
        with patch.object(a,'snapshot',return_value=changed):
            checked=CheckedResearchPlanner(a,a.registry());self.assertEqual(checked.decide(v).selected,p.decide(v).selected)
            with patch.object(checked.registry,'available',return_value=False):self.assertEqual(checked.decide(v).status,'partial')

    def test_invalid_wire_identity_fails_closed(self):
        _,_,_,s,_=self.fixture();payload=request(s)
        payload['before']['facts'].append(payload['before']['facts'][0])
        with self.assertRaisesRegex(ValueError,'Duplicate'):self.oracle.call(canonical(payload))

    def test_undeclared_scheduling_constraints_are_not_ignored(self):
        p,_=scheduling.cases()['quick-witness'];p['processors']=2
        with self.assertRaisesRegex(ValueError,'Unsupported scheduling'):scheduling.validate_problem(p)
        p.pop('processors');p['jobs'][0]['priority']='urgent'
        with self.assertRaisesRegex(ValueError,'Unsupported job'):scheduling.validate_problem(p)


if __name__=='__main__':unittest.main()
