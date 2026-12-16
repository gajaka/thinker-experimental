"""Executable Lean cross-checks for any finite shared-kernel method catalogue.

These compare selection and effect admission, not domain evidence truth. Skills,
handler correctness, encoding and Python execution still need separate review.
"""
from dataclasses import asdict
from functools import lru_cache
import json
from pathlib import Path
import subprocess

from .contracts import Plan, Stop
from .paper_analysis import sha
from .research import ResearchPlanner, digest, preview, require

ROOT=Path(__file__).resolve().parents[1]


def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)


def state(study):
    return dict(scope=canonical(dict(identity=study.identity,criteria=study.criteria,
        goal=[[asdict(l) for l in r] for r in study.goal])),
        facts=[dict(id=f.id,meaning=canonical(f.meaning),control=f.control,
                    positive=list(f.positive),negative=list(f.negative)) for f in study.facts])


def method(op):
    return dict(id=op.id,requires=[asdict(l) for l in op.requires],writes=list(op.resolves),
                contributes=list(op.contributes),kind=op.kind,cost=op.cost,outcomes=list(op.outcomes))


def request(study, **overrides):
    value=dict(mode='choose',before=state(study),after=state(study),methods=[method(o) for o in study.operations],
        selected='',outcome='',routes=[[asdict(l) for l in r] for r in study.goal],
        attempted=[],available=[],criteriaMatches=True,rejected=False)
    value.update(overrides);return value


class CatalogueOracle:
    def __init__(self, log=None):
        root=ROOT/'thinker-lean';self.binary=root/'.lake/build/bin/thinker_catalogue_oracle'
        p=root/'.build/verified/verification.json'
        require(p.is_file() and self.binary.is_file(),'Build and audit Lean first: cd thinker-lean && python3 scripts/verify.py')
        report=json.loads(p.read_text());require(report.get('status')=='PASS','Lean audit is not passing')
        require(all((root/p).is_file() and sha(root/p)==h for p,h in report['input_sha256'].items()),'Lean sources changed since the audit')
        self.binary_hash=sha(self.binary)
        require(report.get('executables_sha256',{}).get('thinker_catalogue_oracle')==self.binary_hash,'Lean catalogue executable differs from its audit')
        self.log=Path(log) if log else None

    @lru_cache(maxsize=256)
    def call(self, payload):
        p=subprocess.run([str(self.binary)],input=payload+'\n',text=True,capture_output=True,timeout=15)
        require(p.returncode==0,'Lean catalogue checker failed: '+p.stderr.strip())
        value=json.loads(p.stdout)
        if self.log:
            with self.log.open('a') as f:
                f.write(canonical(dict(input=json.loads(payload),result=value,oracle_sha256=self.binary_hash))+'\n')
        return value


def selection_input(planner,view):
    study,facts,_=planner.inspect(view)
    keys={n['research_step']['key'] for n in view.graph['nodes'] if 'research_step' in n
          and n['research_step']['binding']['study']==study.identity}
    return request(study,attempted=[o.id for o in study.operations if digest(planner.binding(study,o,facts)) in keys],
        available=[o.id for o in study.operations if planner.registry.available(o)],
        criteriaMatches=view.completion_criteria==study.criteria,
        rejected=any(f.get('stage')!='resume' for f in view.feedback))


def decision_value(decision):
    if isinstance(decision,Plan):return dict(status='step',selected=decision.selected)
    require(isinstance(decision,Stop),'Unsupported planner result')
    return dict(status=decision.status)


class CheckedResearchPlanner(ResearchPlanner):
    """Same shared planning logic, plus independent executable policy/effect gates."""
    def __init__(self,adapter,registry,log=None):
        super().__init__(adapter,registry)
        self.oracle=CatalogueOracle(log)

    def decide(self,view):
        proposed=super().decide(view)
        actual=self.oracle.call(canonical(selection_input(self,view)))
        require(actual==decision_value(proposed),'Python / Lean catalogue selection disagreement; no step is authorized')
        return proposed

    def wrap(self,view,action,result):
        wrapped=super().wrap(view,action,result)
        before,_,op=self.operation(view,action)
        after,_=self.snapshot(preview(view.graph,result.delta))
        payload=request(before,mode='effects',after=state(after),selected=op.id,outcome=result.outcome)
        require(self.oracle.call(canonical(payload))=={'accepted':True},'Lean rejected the declared method effects')
        return wrapped
