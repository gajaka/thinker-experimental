"""Compare actual shared-planner decisions with the audited Lean reference.

This gate covers the fixed seven-method goal policy. It does not prove the
Python program, source interpretation, numerical handlers or filesystem code.
"""
from functools import lru_cache
import json
from pathlib import Path
import subprocess

from .contracts import Plan, Stop
from .goal_analysis import METHODS, GOALS
from .paper_analysis import sha
from .research import ResearchPlanner, digest, require

ROOT=Path(__file__).resolve().parents[1]
FACTS=tuple(m[0] for m in METHODS)
STATES={'open':0,'established':1,'refuted':2,'conflict':3}


class LeanPolicyOracle:
    def __init__(self, log=None):
        self.root=ROOT/'thinker-lean'
        self.binary=self.root/'.lake/build/bin/thinker_policy_oracle'
        report_path=self.root/'.build/verified/verification.json'
        require(report_path.is_file() and self.binary.is_file(),
                'Build and audit Lean first: cd thinker-lean && python3 scripts/verify.py')
        report=json.loads(report_path.read_text())
        require(report.get('status')=='PASS','Lean audit is not passing')
        require(all((self.root/p).is_file() and sha(self.root/p)==expected for p,expected in report['input_sha256'].items()),
                'Lean sources changed since the audit; rerun thinker-lean/scripts/verify.py')
        self.binary_hash=sha(self.binary)
        require(report.get('executables_sha256',{}).get('thinker_policy_oracle')==self.binary_hash,
                'Lean executable is not bound to the current audit')
        self.log=Path(log) if log else None

    @lru_cache(maxsize=256)
    def decide(self, goal, state, attempted, available):
        values=(goal,state,attempted,available)
        require(all(type(v) is int for v in values) and 0<=goal<3 and 0<=state<16384 and 0<=attempted<128 and 0<=available<128,'Invalid policy encoding')
        p=subprocess.run([str(self.binary)],input=' '.join(map(str,values))+'\n',text=True,capture_output=True,timeout=10)
        require(p.returncode==0 and p.stdout.strip().isdigit(),'Lean policy checker failed: '+p.stderr.strip())
        result=int(p.stdout.strip());require(0<=result<=9,'Invalid Lean policy result')
        if self.log:
            with self.log.open('a') as f:
                f.write(json.dumps(dict(input=list(values),decision=result,oracle_sha256=self.binary_hash),sort_keys=True)+'\n')
        return result


def encode(planner, view):
    study,facts,_=planner.inspect(view)
    require(tuple(facts)==FACTS and len(study.operations)==7,'Lean gate only supports the fixed seven-method catalogue')
    goal=planner.adapter.request['goal']['kind'];require(study.goal==GOALS[goal][1],'Unexpected goal contract')
    require(view.completion_criteria==study.criteria,'Completion scope differs from the checked policy')
    require(all(o.id=='check:'+m[0] and tuple(l.fact for l in o.requires)==m[3]
                and all(l.positive for l in o.requires) and o.kind=='check' and o.cost==m[4]
                and o.resolves==(m[0],) and not o.contributes for o,m in zip(study.operations,METHODS)),
            'Method catalogue differs from the checked policy')
    attempted_keys={n['research_step']['key'] for n in view.graph['nodes'] if 'research_step' in n
                    and n['research_step']['binding']['study']==study.identity}
    state=sum(STATES[facts[name].status]*4**i for i,name in enumerate(FACTS))
    attempted=sum(2**i for i,o in enumerate(study.operations) if digest(planner.binding(study,o,facts)) in attempted_keys)
    available=sum(2**i for i,o in enumerate(study.operations) if planner.registry.available(o))
    return ('select','nonempty','verify').index(goal),state,attempted,available


def decision_code(decision):
    if isinstance(decision,Plan):return FACTS.index(decision.selected.removeprefix('check:'))
    require(isinstance(decision,Stop) and decision.status in ('complete','partial','blocked'),'Unsupported stop in policy comparison')
    return {'complete':7,'partial':8,'blocked':9}[decision.status]


class CheckedGoalPlanner(ResearchPlanner):
    def __init__(self, adapter, registry):
        super().__init__(adapter,registry)
        self.oracle=LeanPolicyOracle(adapter.run/'policy_checks.jsonl')

    def decide(self, view):
        proposed=super().decide(view)
        if any(f.get('stage')!='resume' for f in view.feedback):
            # Reviewer veto is an outer control gate, outside the finite policy.
            require(isinstance(proposed,Stop) and proposed.status=='blocked','Review rejection was bypassed')
            return proposed
        expected=self.oracle.decide(*encode(self,view))
        require(decision_code(proposed)==expected,'Python / Lean policy disagreement; no step is authorized')
        return proposed
