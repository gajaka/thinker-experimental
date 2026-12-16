"""Two existing studies and a prior-zero adversarial control; no fitted models."""
from examples.sequence_value.cases import problem
from examples.circuit_diagnosis import probe
from examples.circuit_diagnosis.observations import signals, fault_tuple
from thinker.sequence_value import evaluate


def noisy():
    p=problem()
    target=dict(meaning=p['research']['target_question'],answer_by_world={'fast':'yes','slow':'no'},
        possible={m['id']:{q['id']:{w:list(q['outcomes']) for w in p['worlds']} for q in p['experiments']} for m in p['models']})
    return dict(problem=p,policy=evaluate(p)['optimal_policies'][0]['policy'],target=target)


def circuit_pair():
    circuit,_,provenance=probe.load();worlds=['10/sa0','22/sa1'];q='read_wire10_at_00000'
    observed={w:str(signals(circuit,(0,0,0,0,0),fault_tuple(w))['10']) for w in worlds}
    assert observed=={'10/sa0':'0','22/sa1':'1'}
    p=dict(version=2,horizon=1,budget='1',observation_semantics='independent_given_world_and_fixed_model',
        question='Does a wire-10 read resolve the remaining c17 fault pair?',loss_unit='declared diagnostic units',
        assumptions=['c17 BENCH circuit from the existing source-bound study.',
            'The two remaining candidates are supplied; this is not a rerun of the initial diagnosis.',
            'Exact non-invasive internal access; a uniform prior is declared, not measured.',
            'One fault and the model remain fixed during the reading.'],
        worlds=worlds,answers=worlds,loss={a:{w:0 if a==w else 10 for w in worlds} for a in worlds},
        experiments=[dict(id=q,cost=1,outcomes=['0','1'])],
        models=[dict(id='exact_c17',prior={w:'1/2' for w in worlds},likelihood={q:{w:{z:int(z==observed[w]) for z in ('0','1')} for w in worlds}})],
        research=dict(goal='Determine the physical fault under the declared probe capability.',
            target_question='Which of the two remaining physical faults is present?',purposes={q:'Separate the two output-indistinguishable faults.'}))
    target=dict(meaning=p['research']['target_question'],answer_by_world={w:w for w in worlds},
        possible={'exact_c17':{q:{w:[observed[w]] for w in worlds}}})
    policy=dict(kind='observe',experiment=q,branches={observed[w]:dict(kind='answer',answer=w) for w in worlds})
    return dict(problem=p,policy=policy,target=target),provenance


def zero_prior():
    request=noisy();p=request['problem']
    for m in p['models']:m['prior']={'fast':1,'slow':0}
    request['policy']=dict(kind='answer',answer='deploy_candidate')
    return request


def mixed():
    """Exact reading or erasure: some terminal branches remain unresolved."""
    r=noisy();p=r['problem'];q='read';worlds=p['worlds']
    p['horizon']=1;p['budget']='1'
    p['experiments']=[dict(id=q,cost=1,outcomes=['pass','fail','erasure'])]
    p['models']=[dict(id='erasure_model',prior={w:'1/2' for w in worlds},likelihood={q:{
        'fast':{'pass':'1/2','fail':0,'erasure':'1/2'},
        'slow':{'pass':0,'fail':'1/2','erasure':'1/2'}}})]
    p['research']['purposes']={q:'Attempt an exact read; an erasure carries no target information.'}
    p['assumptions']=['Authored erasure control, not an instrument measurement.','Exact non-erasure readings; the world remains fixed.']
    r['policy']=dict(kind='observe',experiment=q,branches={z:dict(kind='answer',answer='keep_alternative' if z=='fail' else 'deploy_candidate') for z in ('pass','fail','erasure')})
    r['target']['possible']={'erasure_model':{q:{'fast':['pass','erasure'],'slow':['fail','erasure']}}}
    return r


def cases():
    circuit,source=circuit_pair()
    return dict(noisy=noisy(),exact_probe=circuit,zero_prior=zero_prior(),mixed=mixed()),source
