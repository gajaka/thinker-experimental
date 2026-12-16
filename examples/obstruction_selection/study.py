"""A controlled next-step test inspired by Molecular Filters, not its simulation."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path: sys.path.insert(0,str(ROOT))
from thinker import Engine, Limits
from thinker.obstruction_selection import (SCHEMA, CONTEXT, CRITERIA, LEAN_SOURCE,
    FORMAL_THEOREM, ObstructionPolicy, ObstructionExecutor, ObstructionReviewer, valid_catalog)
from thinker.store import graph, read_graph


def candidate(ident, coupling='independent', gain=1, bias=0, amplitude=1, delay=1, cost=1, check_limit=4):
    return dict(id=ident,model=dict(coupling=coupling,gain=gain,bias=bias,amplitude=amplitude,delay=delay),
                cost=cost,check_limit=check_limit)


CASES = ('mechanism-change','failed-escape','incomplete','no-admissible',
         'premise-absent','looser-goal','renamed-and-reordered')


def catalog_for(scenario):
    items=[candidate('retune'),candidate('silence',gain=0),
           candidate('slow-shared','shared',delay=4),candidate('shared','shared',delay=2,cost=3)]
    goal=dict(noise_cap=1,deadline=3)
    if scenario=='failed-escape': items.append(candidate('opposed','opposed',cost=2))
    if scenario=='incomplete': items[-1]['check_limit']=2
    if scenario=='no-admissible': items.pop()
    if scenario=='premise-absent': items[0]['model']['amplitude']=0
    if scenario=='looser-goal': goal['noise_cap']=2
    if scenario=='renamed-and-reordered':
        items.reverse()
        for i,item in enumerate(items): item['id']='candidate-'+str(i)
    return valid_catalog(dict(schema=SCHEMA,goal=goal,candidates=items,theorem=FORMAL_THEOREM))


def seed(run, scenario='mechanism-change', catalog=None):
    c=copy.deepcopy(catalog or catalog_for(scenario));valid_catalog(c)
    g=graph.init(run,CRITERIA,
        'Does a registered four-outcome sensor preserve every integer signal in expectation, '
        'meet noise cap %s and delay limit %s?' % (c['goal']['noise_cap'],c['goal']['deadline']),max_steps=40)
    common=dict(context=CONTEXT,origin='Authored exact sensor benchmark; no completed answer graph supplied')
    lean=ROOT/'thinker-lean'
    report=json.loads((lean/'.build/verified/verification.json').read_text())
    assert report['status']=='PASS'
    # Bind the recorded formal check to ALL its current inputs, not just a title.
    for path,sha in report['input_sha256'].items():
        assert hashlib.sha256((lean/path).read_bytes()).hexdigest()==sha, 'Stale Lean report: '+path
    proof=dict(schema=SCHEMA,theorem=FORMAL_THEOREM,source=(lean/LEAN_SOURCE).read_text(),
        verification=report,axioms=json.loads((lean/'.build/verified/axioms.json').read_text()))
    nodes=[]
    for ident,body in [('input-evidence',c),('formal-evidence',proof)]:
        path=run/'artifacts'/(ident+'.json')
        path.write_text(json.dumps(body,indent=2,sort_keys=True)+'\n')
        nodes.append(dict(common,id=ident,kind='evidence',title=ident,
            content='Immutable input catalog.' if ident=='input-evidence' else
                    'Freshly checked Lean model snapshot; Python correspondence remains a tested boundary.',
            evidence_kind='source' if ident=='input-evidence' else 'checker',locator=path.name,
            artifact=dict(path=str(path.relative_to(run)),sha256=hashlib.sha256(path.read_bytes()).hexdigest())))
    nodes.extend([
        dict(common,id='study',kind='construction',title='Explicit sensor language and unchanged composite goal',
             content='Y(x)=a*(x+n*(epsilon1-epsilon2))+b. Four equiprobable outcomes; '
                     'integer x,a,b; natural amplitude n and declared delay. Tracking, noise and delay are required together.',
             selection_catalog=c),
        dict(common,id='class-theorem',kind='claim',title='Scoped obstruction for an entire class',
             content='Independent coupling AND gain=1 AND amplitude>=1 AND cap<2 imply failure of the noise goal. '
                     'The converse is not asserted. Changes to these premises require a fresh applicability check.',
             status='formal_record',evidence_ids=['formal-evidence']),
        dict(common,id='moment-theorems',kind='claim',title='Exact mean, centered output and variance identities',
             content='The audited first_moment, centered_output, second_moment and tracks_iff theorems '
                     'bind four equiprobable outcomes to symbolic moments for every integer signal.',
             status='formal_record',evidence_ids=['formal-evidence'])])
    children=[]
    for item in c['candidates']:
        ident=item['id'];qid='Q-'+ident;children.append(qid)
        nodes.append(dict(common,id='M-'+ident,kind='construction',title='Candidate '+ident,
            content=json.dumps(item['model'],sort_keys=True),model=item['model']))
        q=graph.question(qid,'Does '+ident+' meet all three requirements?',purpose='Find one complete solution, not separate partial successes.')
        q.update(origin=common['origin'],meaning='The exact candidate '+ident+' satisfies the unchanged conjunction.',
            answer_contract='All three true for this same model, or one justified violated requirement.',
            composition=dict(mode='custom',children=['Q-'+ident+'-'+k for k in ('tracking','noise','delay')],
                rule='Success needs all three positive judgments for this candidate. A single false conjunct refutes this candidate; unresolved conjuncts remain open.'))
        nodes.append(q)
        for key,meaning in [('tracking','For all integer x, E[Y(x)] = x.'),
                            ('noise','For all integer x, Var(Y(x)) <= '+str(c['goal']['noise_cap'])+'.'),
                            ('delay','Declared delay <= '+str(c['goal']['deadline'])+'.')]:
            sub=graph.question('Q-'+ident+'-'+key,ident+': '+key+'?',purpose='Discharge one required conjunct for the same candidate.')
            sub.update(origin=common['origin'],meaning=meaning+' Candidate: '+ident+'.',
                answer_contract='A scoped algebraic derivation or complete exact probability calculation; partial enumeration stays open.')
            nodes.append(sub)
    packet=graph.packet_template(g)
    action=dict(id='setup',action='Record the goal, mechanisms and checked obstruction schema',skill='thinker-insight',
        operation='construct',targets=['Q0'],expected_gain='Supply a controlled problem with unresolved candidate answers.',
        cost='Authored setup',reason='Separate prepared inputs from decisions made by the engine.',
        evidence_plan='Freeze models, goal, theorem identity and actual Lean check artifacts.')
    packet.update(decision=dict(candidates=[action],selected='setup',reason=action['reason']),
        reviews={stage:{r:dict(decision='admit',note='Explicit exact model; all candidate questions open; prepared mechanisms and costs, no scientific-discovery claim.')
                       for r in graph.RIDERS} for stage in ('before','after')},
        execution=dict(outcome='progress',summary='Recorded input only; no candidate selected or answered.',
            evidence_ids=['input-evidence','formal-evidence'],skill_use=graph.skill_receipt(g,'thinker-insight','construct')),
        add_nodes=nodes,update_questions=[dict(id='Q0',reason='Expose candidates and their shared requirement structure.',
            changes=dict(composition=dict(mode='custom',children=children,
                rule='One candidate must satisfy all three requirements. Separate successes cannot be mixed; exhausted checks do not refute all possible mechanisms.')))])
    graph.apply(run,packet)
    return run


def execute(run, limits=None, should_stop=None):
    p=ObstructionPolicy(run)
    engine=Engine(run,p,ObstructionExecutor(p),ObstructionReviewer(p),completion_criteria=CRITERIA,
        limits=limits or Limits(max_attempts=36,max_result_revisions=0),should_stop=should_stop)
    return engine.run()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',required=True,type=Path);ap.add_argument('--scenario',choices=CASES,default=CASES[0])
    args=ap.parse_args();run=args.out.resolve();seed(run,args.scenario)
    report=execute(run)
    print(json.dumps(dict(status=report['status'],reason=report['reason'],run=str(run)),indent=2))


if __name__=='__main__':main()
