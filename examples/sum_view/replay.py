#!/usr/bin/env python3
"""Authored protocol demonstration with an actually executed finite experiment.

This is a replay fixture, not an autonomous research/discovery benchmark.
"""
import argparse
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('thinker_graph', ROOT/'.agents/skills/thinker/scripts/graph.py')
engine = importlib.util.module_from_spec(spec)
spec.loader.exec_module(engine)


def node(ident, kind, title, content=None, **fields):
    return dict(id=ident,kind=kind,title=title,content=content or title,
                context='C0',origin='Authored demonstration; see examples/sum_view/replay.py',**fields)


def base_packet(g, action, gain, before, after, summary, outcome='progress', targets=None,
                skill=None, operation=None):
    p=engine.packet_template(g)
    p['decision']=dict(candidates=[dict(id='A',action=action,targets=targets or ['Q0'],
          expected_gain=gain,cost='Small local finite computation or explicit argument',
          reason='This addresses the next unresolved dependency in this prepared demonstration.',
          evidence_plan='Record definitions, exact integer observations or the argument used.')],
          selected='A',reason='A single next action is used in this authored replay; no autonomous ranking is claimed.')
    p['reviews']={phase:{r:dict(decision='admit',note=notes[r]) for r in engine.RIDERS}
                  for phase,notes in [('before',before),('after',after)]}
    p['execution']=dict(outcome=outcome,summary=summary,evidence_ids=[])
    if g.get('protocol_version',1)==2:
        p['decision']['candidates'][0].update(skill=skill,operation=operation)
        p['execution']['skill_use']=engine.skill_receipt(g,skill,operation)
    return p


def start(run,max_steps=3):
    return engine.init(run,'Determine which information is sufficient for the proposed update.',
       'Can the sum view reproduce both the current output and the next observed sum on the four initial states?',
       max_steps=max_steps)


def decomposition(g):
    p=base_packet(g,'Specify and decompose the inquiry','Separate output sufficiency from transition sufficiency.',
        dict(question='The parent asks about two different sufficiency obligations.',
             assumptions='Specify four integer initial states, q(a,b)=a+b, N=q and T(a,b)=(a+b,b).',
             insight='Separating the obligations can reveal that they have different answers.',
             justification='This action records definitions and questions, not a scientific result.'),
        dict(question='Q1 asks current-output sufficiency; Q2 asks next-view sufficiency.',
             assumptions='All questions refer to the same four initial states and exact integer rule.',
             insight='The parent now has a rule requiring both sufficiency properties.',
             justification='The definitions support creating inquiries; neither child is answered yet.'),
        'Defined the model and recorded two required subquestions.',
        skill='thinker-question',operation='decompose')
    model=node('M1','construction','Finite sum-view model',
       'Initial states D={(0,0),(0,1),(1,0),(1,1)}. q(a,b)=N(a,b)=a+b. T(a,b)=(a+b,b). Only the initial states are constrained to D.')
    q1=engine.question('Q1','Does equal q imply equal current N for every pair in D?',purpose='Establish current-output sufficiency.')
    q2=engine.question('Q2','Does equal q imply equal q after T for every pair in D?',purpose='Establish whether a deterministic reduced update can exist.')
    for q in (q1,q2):
        q['origin']='Decomposition of Q0 in the authored demonstration'
        q['answer_contract']='Check every pair of the four specified initial states; retain a witness if the implication fails.'
        q['expected_insight']='Determine whether this particular observation loses information needed for this task.'
        q['interest']=dict(level='high',reason='Required component of the parent inquiry.',revisit_when='The observation, output or update changes.')
    p['add_nodes']=[model,q1,q2]
    p['update_questions']=[dict(id='Q0',reason='Separate the two necessary obligations.',changes=dict(
       work_status='active',interest=dict(level='high',reason='This directly tests the proposed loss of state information.',
       revisit_when='The proposed view or update changes.'),composition=dict(mode='all',children=['Q1','Q2'],
       rule='Both properties are needed for a positive answer; failure of either gives a negative answer.')))]
    return p


def evidence(run,ident,name,data,kind,locator):
    folder=run/'artifacts';folder.mkdir(exist_ok=True)
    path=folder/name
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    return node(ident,'evidence',name,evidence_kind=kind,locator=locator,
                artifact=dict(path=str(path.relative_to(run)),sha256=engine.digest(path)))


def observation(g,run):
    states=[(a,b) for a in (0,1) for b in (0,1)]
    rows=[dict(state=list(s),view=sum(s),output=sum(s),next_view=s[0]+2*s[1]) for s in states]
    comparisons=[(a,b) for a in rows for b in rows if a['view']==b['view']]
    witnesses=[dict(left=a,right=b) for a,b in comparisons if a['next_view']!=b['next_view']]
    result=dict(domain=[list(s) for s in states],rows=rows,
                current_sufficient=all(a['output']==b['output'] for a,b in comparisons),
                next_sufficient=not witnesses,witnesses=witnesses,
                scope='Exhaustive integer evaluation on the four initial states; not a formal proof checker.')
    assert result['current_sufficient'] and witnesses
    ev=evidence(run,'E1','finite-observations.json',result,'experiment','All rows and same-view pair comparisons in this file.')
    p=base_packet(g,'Enumerate the stated finite domain','Obtain separately checkable answers and any witness.',
        dict(question='Q1 and Q2 have finite, explicit pairwise acceptance criteria.',
             assumptions='Use the unchanged definitions M1 and exact Python integers.',
             insight='Enumeration can distinguish current sufficiency from next-step sufficiency.',
             justification='Save all rows and concrete failing pairs; scope conclusions to D.'),
        dict(question='Q1 is positive; Q2 is negative within the stated finite domain.',
             assumptions='The witness states (0,1) and (1,0) both belong to D.',
             insight='Both have view 1 but next views 2 and 1, exposing information loss.',
             justification='The saved integer observations support these finite results; no floating-point or external prover claim.'),
        'Enumerated four initial states and found the explicit same-view, different-successor witness.',
        outcome='negative_result',targets=['Q1','Q2'],skill='thinker-insight',operation='experiment')
    p['add_nodes']=[ev,
       node('U1','insight','The current output is determined by q on D.',status='observed',evidence_ids=['E1']),
       node('X1','counterexample','States (0,1) and (1,0) share view 1 but have next views 2 and 1.',status='observed',evidence_ids=['E1'])]
    p['execution']['evidence_ids']=['E1']
    p['update_questions']=[dict(id=q,reason='Exact finite observations discharge this criterion.',
        changes=dict(answer_status=status,answer_ids=[answer]))
        for q,status,answer in [('Q1','answered_yes','U1'),('Q2','answered_no','X1')]]
    return p


def consequence(g,run):
    argument={
       'premise':'X1 records q(0,1)=q(1,0)=1 and different next views.',
       'derivation':'A deterministic reduced step f would need both f(1)=2 and f(1)=1. Since 2 differs from 1, such f cannot match both states.',
       'composition':'Q0 needs current and next-view sufficiency. The latter fails, so the joint request has a negative answer.',
       'scope':'The specified view, update and initial domain only; a larger view is a new open inquiry.'}
    ev=evidence(run,'E2','derivation.json',argument,'derivation','Explicit argument recorded in derivation and composition fields.')
    p=base_packet(g,'Derive the obstruction and open a candidate extension',
        'Explain why the witness rules out a reduced function and identify a next inquiry.',
        dict(question='Resolve the composite question and consider what retaining more information might change.',
             assumptions='Use the observed witness and deterministic function semantics in the M1 context.',
             insight='A consequence can follow from a counterexample without inserting an artificial intermediate question.',
             justification='Record the function contradiction and the parent composition argument explicitly.'),
        dict(question='Q0 is answered negatively; Q3 remains open with a changed observation.',
             assumptions='The obstruction is scoped to q and M1, not all possible views.',
             insight='The witness yields an impossibility consequence and motivates retaining b.',
             justification='Joint inference records retain their premises and written argument; this is not a fresh Lean proof.'),
        'Recorded the impossibility argument, resolved Q0 negatively and opened Q3.',
        skill='thinker-insight',operation='derive')
    q3=engine.question('Q3','Would retaining both a+b and b determine the next view?',purpose='Explore an enlarged view after the obstruction.')
    q3['origin']='New inquiry motivated by U2'
    q3['answer_contract']='Construct and justify a reduced update for the enlarged view on the same initial domain.'
    q3['interest']=dict(level='high',reason='The witness differs in b, which suggests a targeted enlargement.',revisit_when='A reduced rule is constructed or the model changes.')
    p['add_nodes']=[ev,
        node('U2','insight','No deterministic reduced step on the sum alone matches T on D.',status='derived',evidence_ids=['E1','E2']),
        node('U3','insight','The original sum view cannot satisfy both requested obligations.',status='derived',evidence_ids=['E1','E2']),q3]
    p['add_inferences']=[
        dict(id='J1',premise_mode='all',premises=['M1','X1'],conclusions=['U2'],evidence_ids=['E2'],rule=argument['derivation']),
        dict(id='J2',premise_mode='all',premises=['U1','U2'],conclusions=['U3'],evidence_ids=['E2'],rule=argument['composition'])]
    p['add_relations']=[dict(id='R1',source='U2',type='opens',target='Q3',reason='The witness motivates asking what extra information suffices.')]
    p['update_questions']=[dict(id='Q0',reason='Both children are resolved and the composition rule gives a negative answer.',
        changes=dict(answer_status='answered_no',answer_ids=['U3'],interest=dict(level='medium',
          reason='The obstruction is resolved and reusable; immediate exploration moves to Q3.',
          revisit_when='The initial domain, observation or update changes.')))]
    p['execution']['evidence_ids']=['E2']
    return p


def run_demo(run):
    g=start(run)
    for make in (lambda:decomposition(g),lambda:observation(g,run),lambda:consequence(g,run)):
        p=make();g=engine.apply(run,p)
    print(engine.render(g),end='')
    return g


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path)
    args=p.parse_args()
    run_demo(args.out.resolve())
