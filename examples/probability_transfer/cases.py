"""New authored diagnostic inputs; no calibration/c17 fixtures are imported."""
from copy import deepcopy
from fractions import Fraction as F
import random


def diagnostic():
    worlds = ['power', 'cable', 'detector']
    exps = [dict(id='screen', cost=1, outcomes=['power', 'unclear']),
            dict(id='isolate', cost=2, outcomes=list(worlds))]
    models = []
    for name, prior, detection in [('workshop_A', ['1/2','1/3','1/6'], F(2,3)),
                                    ('workshop_B', ['1/5','3/10','1/2'], F(1,2))]:
        models.append(dict(id=name, prior=dict(zip(worlds,prior)), likelihood={
            'screen':{w:{'power':str(detection if w=='power' else 0),
                         'unclear':str(1-detection if w=='power' else 1)} for w in worlds},
            'isolate':{w:{z:int(z==w) for z in worlds} for w in worlds}}))
    problem = dict(version=2,horizon=2,budget='3',
        observation_semantics='independent_given_world_and_fixed_model',
        question='Which of the three hardware faults is present?',
        loss_unit='declared diagnostic cost units',
        assumptions=['Authored finite test model; not measured hardware data.',
            'Exactly one of power, cable or detector is faulty and stays fixed.',
            'A positive power screen is conclusive; an unclear screen is not.',
            'The isolation test distinguishes all three faults exactly.',
            'Readings are conditionally independent given the world and fixed model.'],
        worlds=worlds,answers=list(worlds),loss={a:{w:int(a!=w)*10 for w in worlds} for a in worlds},
        experiments=exps,models=models,
        research=dict(goal='Determine the faulty component while recording the work needed.',
                      target_question='Which component is faulty?',
                      purposes={'screen':'Try a cheap conclusive power diagnosis.',
                                'isolate':'Resolve the remaining uncertainty.'}))
    policy = dict(kind='observe',experiment='screen',branches={
        'power':dict(kind='answer',answer='power'),
        'unclear':dict(kind='observe',experiment='isolate',branches={
            w:dict(kind='answer',answer=w) for w in worlds})})
    target = dict(meaning=problem['research']['target_question'],
        answer_by_world={w:w for w in worlds},possible={m['id']:{
            'screen':{w:['power','unclear'] if w=='power' else ['unclear'] for w in worlds},
            'isolate':{w:[w] for w in worlds}} for m in models})
    return dict(problem=problem,policy=policy,target=target)


def renamed(request):
    """Change labels and every storage order without changing the experiment."""
    p = request['problem']; t = request['target']
    worlds = {w:f'world::{i} λ' for i,w in enumerate(p['worlds'])}
    actions = {q['id']:f'measure "{i}"' for i,q in enumerate(p['experiments'])}
    outcomes = {z:f'outcome::{i} Ω' for i,z in enumerate(sorted({z for q in p['experiments'] for z in q['outcomes']}))}
    models = {m['id']:f'model::{i}' for i,m in enumerate(p['models'])}
    answers = {a:f'recommend::{i}' for i,a in enumerate(p['answers'])}
    targets = {a:f'target::{i}' for i,a in enumerate(sorted(set(t['answer_by_world'].values())))}
    new = deepcopy(request); np = new['problem']; nt = new['target']
    np['worlds'] = [worlds[w] for w in reversed(p['worlds'])]
    np['answers'] = [answers[a] for a in reversed(p['answers'])]
    np['loss'] = {answers[a]:{worlds[w]:v for w,v in row.items()} for a,row in p['loss'].items()}
    np['experiments'] = [dict(id=actions[q['id']],cost=q['cost'],outcomes=[outcomes[z] for z in reversed(q['outcomes'])]) for q in reversed(p['experiments'])]
    np['models'] = [dict(id=models[m['id']],prior={worlds[w]:v for w,v in m['prior'].items()},
        likelihood={actions[q]:{worlds[w]:{outcomes[z]:v for z,v in row.items()} for w,row in rows.items()} for q,rows in m['likelihood'].items()}) for m in reversed(p['models'])]
    np['research']['purposes'] = {actions[q]:why for q,why in p['research']['purposes'].items()}
    nt['answer_by_world'] = {worlds[w]:targets[a] for w,a in t['answer_by_world'].items()}
    nt['possible'] = {models[m]:{actions[q]:{worlds[w]:[outcomes[z] for z in zs] for w,zs in rows.items()} for q,rows in exps.items()} for m,exps in t['possible'].items()}
    def transform(node):
        if node['kind']=='answer':return dict(kind='answer',answer=answers[node['answer']])
        return dict(kind='observe',experiment=actions[node['experiment']],
                    branches={outcomes[z]:transform(child) for z,child in reversed(list(node['branches'].items()))})
    new['policy'] = transform(request['policy'])
    return new,dict(worlds=worlds,actions=actions,outcomes=outcomes,models=models,answers=answers,targets=targets)


def cases():
    base = diagnostic(); permutation,labels = renamed(base)
    coarse = deepcopy(base)
    coarse['target']['meaning'] = 'Does the unit require hardware service?'
    coarse['target']['answer_by_world'] = {w:'service_required' for w in base['problem']['worlds']}
    return dict(diagnostic=base,renamed=permutation,coarse_target=coarse),labels


def family(seed=741923,count=24):
    """Fixed-seed parameter controls, including zero prior/likelihood boundaries."""
    rng = random.Random(seed); rows = []
    for i in range(count):
        request = diagnostic()
        for j,m in enumerate(request['problem']['models']):
            weights = [rng.randint(1,9) for _ in range(3)]
            if i%6==0:weights[(i+j)%3]=0
            m['prior'] = {w:str(F(v,sum(weights))) for w,v in zip(request['problem']['worlds'],weights)}
            d = F(0) if i%6==1 else F(1) if i%6==2 else F(rng.randint(1,8),9)
            m['likelihood']['screen']['power'] = {'power':str(d),'unclear':str(1-d)}
        rows.append(request)
    return rows
