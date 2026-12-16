"""Authored transfer study: finite, single-machine scheduling with release times.

Three new methods, one declared question, no scheduling logic in the planner.
Search produces a witness or complete order table; another validator checks it.
This is a transparent transfer experiment, not an independent blind evaluation.
"""
from dataclasses import replace
import itertools
import json
from pathlib import Path

from thinker.obligations import Finding, Method
from thinker.paper_analysis import sha
from thinker.research import Literal, require
from thinker.research_adapters import ObligationAdapter
from thinker.store import graph


def validate_problem(p):
    require(isinstance(p,dict) and set(p)=={'kind','deadline','jobs'},'Unsupported scheduling fields')
    require(p['kind']=='finite-schedule' and type(p['deadline']) is int and p['deadline']>=0,'Invalid scheduling domain')
    jobs=p['jobs'];require(isinstance(jobs,list) and 1<=len(jobs)<=6,'This checker supports one to six jobs')
    require(all(isinstance(j,dict) and set(j)=={'id','duration','release','after'} for j in jobs),'Unsupported job fields')
    names=[j['id'] for j in jobs];require(len(set(names))==len(names),'Duplicate job')
    for j in jobs:
        require(isinstance(j['id'],str) and j['id'] and type(j['duration']) is int and j['duration']>0,'Invalid duration')
        require(type(j['release']) is int and j['release']>=0,'Invalid release')
        require(isinstance(j['after'],list) and all(isinstance(d,str) for d in j['after']),'Precedence must be a list of job identifiers')
        require(set(j['after'])<=set(names),'Unknown precedence endpoint')
    return p


def problem(procedure,g):
    p=validate_problem(procedure['spec']['problem'])
    claim=next(n for n in g['nodes'] if n['id']==procedure['claim'])
    require(claim['predicate']==p,'Wrong scheduling problem')
    return p


def earliest(p,order):
    """Executor's earliest-start construction for a declared job order."""
    jobs={j['id']:j for j in p['jobs']};time=0;done=set();schedule=[]
    for name in order:
        j=jobs[name]
        if not set(j['after'])<=done:return None
        start=max(time,j['release']);time=start+j['duration'];done.add(name)
        schedule.append(dict(job=name,start=start,end=time))
    return schedule


def execute(procedure,g):
    p=problem(procedure,g);mode=procedure['spec']['mode'];names=sorted(j['id'] for j in p['jobs'])
    if mode=='capacity':
        total=sum(j['duration'] for j in p['jobs'])
        return Finding('refuted' if total>p['deadline'] else 'inconclusive',dict(total_duration=total))
    orders=[tuple(names)] if mode=='quick' else itertools.permutations(names)
    rows=[]
    for order in orders:
        schedule=earliest(p,order)
        if schedule is not None and schedule[-1]['end']<=p['deadline']:
            return Finding('established',dict(schedule=schedule))
        rows.append(dict(order=list(order),finish=schedule[-1]['end'] if schedule else None))
    return Finding('inconclusive' if mode=='quick' else 'refuted',dict(orders=rows))


def verify(procedure,g,finding):
    """Validate witnesses/bounds without calling the executor or earliest()."""
    try:
        p=problem(procedure,g);jobs={j['id']:j for j in p['jobs']};data=finding.payload
        if finding.verdict=='established':
            rows=data['schedule']
            if len(rows)!=len(jobs) or {r['job'] for r in rows}!=set(jobs):return False
            done=set();previous=0
            for r in rows:
                j=jobs[r['job']]
                if type(r['start']) is not int or type(r['end']) is not int:return False
                if r['start']<max(previous,j['release']) or r['end']!=r['start']+j['duration']:return False
                if not set(j['after'])<=done:return False
                done.add(j['id']);previous=r['end']
            return previous<=p['deadline']
        if 'total_duration' in data:
            total=sum(j['duration'] for j in jobs.values())
            return data==dict(total_duration=total) and finding.verdict==('refuted' if total>p['deadline'] else 'inconclusive')
        if finding.verdict=='inconclusive':return procedure['spec']['mode']=='quick' and isinstance(data.get('orders'),list)
        if finding.verdict!='refuted' or procedure['spec']['mode']!='full':return False
        rows=data['orders'];expected=set(itertools.permutations(sorted(jobs)))
        if len(rows)!=len(expected) or {tuple(r['order']) for r in rows}!=expected:return False
        for row in rows:
            order=row['order'];positions={v:i for i,v in enumerate(order)}
            legal=all(positions[d]<positions[n] for n in order for d in jobs[n]['after'])
            if not legal:
                if row['finish'] is not None:return False
                continue
            # Independent closed form for earliest finish of this order.
            durations=[jobs[n]['duration'] for n in order]
            finish=max([sum(durations)]+[jobs[n]['release']+sum(durations[i:]) for i,n in enumerate(order)])
            if row['finish']!=finish or finish<=p['deadline']:return False
        return True
    except (ValueError,KeyError,TypeError,StopIteration):return False


class SchedulingAdapter(ObligationAdapter):
    def __init__(self,run):super().__init__(run,{'finite-schedule-v1':Method(execute,verify)})

    def snapshot(self,g):
        s=super().snapshot(g)
        # Inquiry completion explicitly permits either a witness or a refutation.
        return replace(s,criteria='Decide finite schedule feasibility with checked evidence.',
                       goal=((Literal('feasible'),),(Literal('feasible',False),)))


def seed(run,p,include_full=True):
    run=Path(run).resolve();validate_problem(p)
    g=graph.init(run,'Decide the supplied finite scheduling problem.',
        'Can all jobs finish by the deadline under release and precedence constraints?',max_steps=12)
    q=graph.question('QS','Is a feasible job order available?',purpose='Resolve this exact scheduling inquiry.')
    q.update(meaning='An order has an earliest-start schedule finishing by the common deadline.',
        answer_contract='A legal schedule, an impossible capacity bound, or a checked table covering every order.')
    entries=[('capacity',1),('quick',2)]+([('full',4)] if include_full else [])
    catalog=dict(version=1,target='feasible',questions={'feasible':'QS'},givens=[],rules=[],
        procedures=[dict(id=name,claim='feasible',requires=[],cost=cost,method='finite-schedule-v1',
                         spec=dict(problem=p,mode=name)) for name,cost in entries])
    path=run/'artifacts/schedule-input.json';path.write_text(json.dumps(p,indent=2)+'\n')
    common=dict(context='C0',origin='Authored finite scheduling input; no answer or execution order supplied')
    ev=dict(common,id='schedule-input',kind='evidence',title='Scheduling data',content=json.dumps(p,sort_keys=True),
        evidence_kind='source',locator='artifacts/schedule-input.json',artifact=dict(path='artifacts/schedule-input.json',sha256=sha(path)))
    nodes=[q,ev,dict(common,id='feasible',kind='claim',title='A feasible order exists',content=q['meaning'],
        status='candidate',evidence_ids=[],predicate=p),dict(common,id='obligations',kind='construction',
        title='Finite scheduling method catalogue',content='Bound, quick construction, and optional complete search.',obligation_catalog=catalog)]
    a=dict(id='setup',action='Record problem and method contracts',skill='thinker-insight',operation='construct',targets=['Q0'],
        expected_gain='Make the supplied finite inquiry executable.',cost='Host preparation',reason='Separate data and methods from selection.',evidence_plan='Retain exact input.')
    packet=graph.packet_template(g)
    packet.update(decision=dict(candidates=[a],selected=a['id'],reason=a['reason']),
        reviews={stage:{r:dict(decision='admit',note='Declared input and methods only; no scientific answer.') for r in graph.RIDERS} for stage in ('before','after')},
        execution=dict(outcome='progress',summary='Recorded scheduling input.',evidence_ids=[ev['id']],skill_use=graph.skill_receipt(g,'thinker-insight','construct')),
        add_nodes=nodes,update_questions=[dict(id='Q0',reason='Scope the finite inquiry.',changes=dict(composition=dict(mode='custom',children=['QS'],rule='A checked positive or negative feasibility answer resolves this inquiry.')))])
    graph.apply(run,packet);return run


def cases():
    def job(id,duration,release=0,after=()):return dict(id=id,duration=duration,release=release,after=list(after))
    def p(deadline,jobs):return dict(kind='finite-schedule',deadline=deadline,jobs=jobs)
    return {
        'quick-witness':(p(5,[job('a',2),job('b',3)]),True),
        'search-witness':(p(6,[job('a',1,5),job('b',5)]),True),
        'capacity-refutation':(p(4,[job('a',2),job('b',3)]),True),
        'release-refutation':(p(5,[job('a',1,5),job('b',2)]),True),
        'precedence-cycle':(p(6,[job('a',1,after=['b']),job('b',1,after=['a'])]),True),
        'missing-full-method':(p(6,[job('a',1,5),job('b',5)]),False),
    }
