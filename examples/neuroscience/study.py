"""Recompute spike-count and timing policies on the two published example cells."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import hashlib
import urllib.request

import numpy as np
from scipy.io import loadmat

from examples.neuroscience_refinement.decoders import SPECS, features, logits, train_select, self_check
from examples.neuroscience_zeta.oracle import enumerate_risks,compare,score
from examples.step_value.study import execute as value_execute
from examples.probability_bridge.study import execute as proof_execute
from examples.probability_transfer.oracle import oracle as path_oracle,compare_export
from thinker.probability_research import seed as proof_seed
from thinker.probability_bridge import compile_policy
from thinker.step_value_research import seed as value_seed
from thinker.paper_analysis import sha
from thinker.store import graph,read_graph
from thinker.workspace import ROOT,runtime_manifest

WORLDS=['baseline','stimulus']
OUTCOMES=['0','1','2','3plus']


def controls(problem):
    neutral = deepcopy(problem)
    for m in neutral['models']:
        for q in neutral['experiments']:
            a = q['id']; d = m['likelihood'][a]
            pooled = {z:str((F(d['baseline'][z])+F(d['stimulus'][z]))/2) for z in q['outcomes']}
            m['likelihood'][a] = {w:dict(pooled) for w in problem['worlds']}
    expensive = deepcopy(problem)
    for q in expensive['experiments']:q['cost'] = 1
    missing = deepcopy(problem); missing['models'] = []
    return dict(published_data=problem, label_neutral=neutral, expensive=expensive, no_model=missing)


def bridge_request(problem, action, response):
    p = deepcopy(problem); p.update(version=2,budget=next(q['cost'] for q in p['experiments'] if q['id']==action),
        observation_semantics='independent_given_world_and_fixed_model',
        research=dict(goal='Audit the selected neural observation policy under its fitted models.',
            target_question='Was this masked spike-count observation drawn from a stimulus or baseline epoch?',
            purposes={action:'Acquire the training-selected count summary and issue a conditional epoch recommendation.'}))
    p['experiments'] = [q for q in p['experiments'] if q['id']==action]
    for m in p['models']: m['likelihood'] = {action:m['likelihood'][action]}
    p['assumptions'].append('Only the selected observation is retained: the sequence interface independence tag is vacuous.')
    policy = dict(kind='observe',experiment=action,
                  branches={z:dict(kind='answer',answer=a) for z,a in response.items()})
    target = dict(meaning=p['research']['target_question'],answer_by_world={w:w for w in p['worlds']},
        possible={m['id']:{action:{w:list(p['experiments'][0]['outcomes']) for w in p['worlds']}} for m in p['models']})
    return dict(problem=p,policy=policy,target=target)


def compare_analysis(expected, actual):
    for model, evidence in expected.items():
        for goal, stats in evidence['analysis'].items():
            assert stats['expected_steps'] == actual[model][goal]['expected_steps']
            assert stats['survival']['2'] == actual[model][goal]['initial_survival']


def problem(rows,actions,blocks):
    models=[]
    for index,(start,stop) in enumerate(blocks):
        block=rows[start:stop];likelihood={}
        for a in actions:
            likelihood[a['id']]={w:{z:str(F(1+sum(r['values'][a['id']][w]==z for r in block),len(block)+4))
                                      for z in a['outcomes']} for w in WORLDS}
        models.append(dict(id=f'block_{index}',prior={w:'1/2' for w in WORLDS},likelihood=likelihood))
    return dict(version=1,horizon=1,
        question='Which frozen count or timing decoder improves epoch classification after charging observation cost?',
        loss_unit='Balanced error plus observation seconds/5',
        assumptions=['One author-selected LP recording; fitted models are not population confidence bounds.',
            'Temporal decoder fitting uses only trials0:384; action selection/calibration uses384:576; test576:960.',
            'Original-method reference uses first576 trials; historical cluster13 test is reused exploratory data.',
            'Costs, windows, regularization grid and quantization boundaries were frozen before counts were read.',
            'The four-category learned score is a further lossy compression; refinement theorem is about the raw timing vector.',
            'Only one observation is acquired. Epoch classification is not a causal or responsiveness proof.'],
        worlds=WORLDS,answers=WORLDS,loss={a:{w:int(a!=w) for w in WORLDS} for a in WORLDS},
        experiments=actions,models=models)


def retained_policies(value):
    if not value['recommended']:
        return [dict(action=None,policy={z:value['baseline_answers'][0] for z in OUTCOMES},cost='0')]
    return [dict(action=a,policy=p['policy']) for a in value['recommended']
            for p in value['experiments'][a]['optimal_policies']]


def evaluate_holdout(rows,value,costs):
    result={}
    for a,details in value['experiments'].items():
        result[a]=[dict(policy=p['policy'],**score(rows,a,p['policy'],costs[a])) for p in details['optimal_policies']]
    return result


def bootstrap(chosen,reference,n=10000):
    # Resample whole trials with both epochs paired, using circular20-trial blocks.
    rng=np.random.default_rng(20261110);a=np.asarray(chosen,dtype=float)/2;b=np.asarray(reference,dtype=float)/2
    assert len(a)==len(b)==384
    starts=rng.integers(0,len(a),size=(n,20))
    indices=((starts[:,:,None]+np.arange(20)[None,None,:])%len(a)).reshape(n,-1)[:,:len(a)]
    estimates=a[indices].mean(axis=1);gain=(b-a)[indices].mean(axis=1)
    return dict(replicates=n,block_trials=20,seed=20261110,
        error_interval=np.quantile(estimates,[.025,.975]).tolist(),
        paired_error_improvement_interval=np.quantile(gain,[.025,.975]).tolist(),
        interpretation='Descriptive moving-block interval under local stationarity and block-length adequacy; not distribution-free or independent-animal inference.')


def selected_score(value,evaluation,rows):
    if not value['recommended']:
        return dict(action='no_measurement',policy={z:value['baseline_answers'][0] for z in OUTCOMES},
                    balanced_error='1/2',total_risk='1/2',paired_trial_errors=[1]*len(rows))
    a=sorted(value['recommended'])[0]
    # Explicit serialization convention only; every tie remains in evaluation.
    return dict(action=a,**evaluation[a][0])


# Montijn et al., zetapy commit 4c2a68b. Keep third-party data outside Git.
URL = ("https://raw.githubusercontent.com/Herseninstituut/zetapy/"
       "4c2a68bc15b01b8799173560f6c73dc081ddfc40/zetapy/ExampleDataZetaTest.mat")
DIGEST = "af93a1887e8afcdfe9a6d212dc6c928fede46d31b184d91288f4f862dfddc59f"


def source_file(path, fetch=False):
    if fetch and not path.exists():
        with urllib.request.urlopen(URL, timeout=45) as handle:
            data = handle.read(134878)
        if hashlib.sha256(data).hexdigest() != DIGEST:
            raise ValueError("Unexpected recording. No file saved.")
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as handle:
            handle.write(data)
    if not path.is_file() or sha(path) != DIGEST:
        raise ValueError("Use --fetch or pass the pinned ExampleDataZetaTest.mat via --data")
    return path


def run(out, data, *, proof=False):
    if not __debug__:
        raise RuntimeError("Run without -O so all checks remain enabled")
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    manifest = dict(url=URL, sha256=DIGEST)
    runtime = runtime_manifest()
    implementation = {str(p.relative_to(ROOT)):sha(p) for folder in (
        'neuroscience', 'neuroscience_refinement', 'neuroscience_zeta', 'step_value',
        'probability_bridge', 'probability_transfer') for p in (ROOT/'examples'/folder).glob('*.py')}
    graph.write_json(out/'protocol.json',dict(source=manifest,runtime=runtime,
        implementation_sha256=implementation, check_policy=proof, trials=960,
        split=[384,576,960], actions=SPECS,
        scope="Retrospective rerun on two cells from one recording. No independent validation."))
    graph.write_json(out/'decoder-check.json',self_check())
    raw=loadmat(source_file(data),simplify_cells=True)
    assert sorted(int(n['Cluster']) for n in raw['sNeuron']) == [13,18]
    on=np.asarray(raw['sStim']['StimOnTime']);off=np.asarray(raw['sStim']['StimOffTime'])
    assert len(on)==960 and np.isfinite(on).all() and np.all(np.diff(on)>0)
    assert np.all(off-on>=.25) and np.all(on[1:]-off[:-1]>=.25)
    verify_policy = proof
    results={};all_runs=[]
    for neuron in raw['sNeuron']:
        cluster=int(neuron['Cluster']);name=f'cluster_{cluster}';dest=out/name;dest.mkdir()
        assert neuron['KilosortGood'] and neuron['NonStationarity']<=.5
        spikes=np.asarray(neuron['SpikeTimes']);assert np.all(np.diff(spikes)>=0) and np.isfinite(spikes).all()
        assert spikes[0]<on[0]-.25 and spikes[-1]>on[-1]+.25
        model_records={};observations={};bin_data={};actions=[]
        for action,width,bins,learned in SPECS:
            x=features(spikes,on,width,bins);bin_data[action]=x.tolist()
            if learned:
                decoder=train_select(x[:384]);model_records[action]=decoder
                values=np.digitize(logits(decoder,x.reshape(-1,bins)),[-np.log(3),0.,np.log(3)]).reshape(len(on),2)
            else:values=np.minimum(x[:,:,0],3)
            observations[action]=values
            actions.append(dict(id=action,cost=str(F(str(width))/5),outcomes=OUTCOMES))
        rows=[dict(trial=i,values={a:{w:OUTCOMES[int(v[i,j])] for j,w in enumerate(WORLDS)}
                                  for a,v in observations.items()}) for i in range(len(on))]
        graph.write_json(dest/'decoders.json',model_records);graph.write_json(dest/'observations.json',rows)
        graph.write_json(dest/'raw-bins.json',bin_data)
        graph.write_json(dest/'source.json',dict(manifest=manifest,neuron={k:v for k,v in neuron.items() if k!='SpikeTimes'},
            spikes=len(spikes),scope='Previously inspected cell; exploratory' if cluster==13 else 'Second cell from same historical recording'))
        p=problem(rows,actions,[(384,480),(480,576)])
        clipped=[a for a in actions if a['id'].startswith('clipped')]
        refs=dict(matched_clipped=problem(rows,clipped,[(384,480),(480,576)]),
                  original_method=problem(rows,clipped,[(0,288),(288,576)]))
        values={}
        for mode,item in dict(refined=p,**refs).items():
            graph.write_json(dest/(mode+'-input.json'),item)
            result=value_execute(value_seed(dest/mode,item));values[mode]=result['valuation']
            assert result['engine']['status']=='complete';compare(result['valuation'],enumerate_risks(item))
            all_runs.append(str((dest/mode).relative_to(out)))
            print(name,mode,result['valuation']['recommended'],flush=True)
        # Freeze all three choices before evaluating any test label predictions.
        graph.write_json(dest/'frozen-decisions.json',values)
        costs={a['id']:a['cost'] for a in actions}
        evaluations={mode:evaluate_holdout(rows[576:],v,costs) for mode,v in values.items()}
        selected={mode:selected_score(v,evaluations[mode],rows[576:]) for mode,v in values.items()}
        ci=bootstrap(selected['refined']['paired_trial_errors'],selected['original_method']['paired_trial_errors'])
        graph.write_json(dest/'holdout-evaluation.json',evaluations)
        controls_result={}
        for control in ('label_neutral','expensive','no_model'):
            result=value_execute(value_seed(dest/control,controls(p)[control]));controls_result[control]=result['valuation']
            assert not result['valuation']['recommended']
            assert result['engine']['status'] == ('partial' if control == 'no_model' else 'complete')
            all_runs.append(str((dest/control).relative_to(out)))
        graph.write_json(dest/'controls.json',controls_result)
        proof=None
        if verify_policy and values['refined']['recommended']:
            s=selected['refined'];request=bridge_request(p,s['action'],s['policy'])
            graph.write_json(dest/'selected-policy.json',request)
            expected=path_oracle(request);count=compare_export(expected,compile_policy(**request))
            proof=proof_execute(proof_seed(dest/'selected-policy-proof',request))
            compare_analysis(expected,proof['result']['analysis']);all_runs.append(str((dest/'selected-policy-proof').relative_to(out)))
            proof=dict(generated_declarations=len(proof['result']['proof']['generated_theorems']),transition_entries=count,
                       questions=proof['questions'],analysis=proof['result']['analysis'])
        result=dict(selected=selected,intervals=ci,proof=proof,
            below_45_percent=F(selected['refined']['balanced_error'])<F(45,100),
            beats_original_method=F(selected['refined']['balanced_error'])<F(selected['original_method']['balanced_error']),
            difference_is_descriptively_supported=ci['paired_error_improvement_interval'][0]>0,
            scope='exploratory_previous_cell' if cluster==13 else 'second_cell_same_recording')
        graph.write_json(dest/'result.json',result);results[name]=result
        print(name,'error',selected['refined']['balanced_error'],'reference',selected['original_method']['balanced_error'],
              'intervals',ci['error_interval'],ci['paired_error_improvement_interval'],flush=True)
    assert runtime_manifest()==runtime
    assert all(sha(ROOT/p)==h for p,h in implementation.items())
    assert sha(data)==DIGEST
    for name in all_runs:graph.validate_graph(read_graph(out/name),out/name)
    report=dict(status='PASS',cells=results,actual_engine_runs=all_runs,unchanged_runtime_files=len(runtime),
                protocol_sha256=sha(out/'protocol.json'))
    graph.write_json(out/'verification.json',report)
    (out/'RUNS.md').write_text('# Timing refinement: actual runs\n\n'+
        '\n'.join(f'- [{name}]({name}/GRAPH.txt)' for name in all_runs)+'\n')
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--data", type=Path, default=ROOT/".build/data/ExampleDataZetaTest.mat")
    parser.add_argument("--fetch", action="store_true", help="Download the pinned 135 KB public recording if missing")
    parser.add_argument("--proof", action="store_true", help="Also check the chosen finite policy with PPGraph and Lean")
    args = parser.parse_args()
    run(args.out, source_file(args.data, args.fetch), proof=args.proof)
