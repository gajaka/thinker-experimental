"""New-input transfer test with a frozen engine and independent path oracle."""
import argparse
from copy import deepcopy
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import shutil

from .cases import cases, family
from .oracle import oracle, compare_export, history_key
from examples.probability_bridge.study import execute
from thinker.probability_research import seed
from thinker.probability_bridge import compile_policy, analyze, validate_chain
from thinker.probability_proof import lean_source, verifier
from thinker.workspace import runtime_manifest, ROOT
from thinker.store import graph, read_graph
from thinker.paper_analysis import sha


def compare_analysis(expected, actual):
    for model,e in expected.items():
        for goal,stats in e['analysis'].items():
            assert stats['expected_steps']==actual[model][goal]['expected_steps']
            assert stats['survival']['2']==actual[model][goal]['initial_survival']


def mutations(exported):
    result = {}
    def edit(name):
        e = deepcopy(exported); result[name] = e
        return e['chains']['workshop_A']
    c = edit('stochastic_wrong_branch_weights')
    i = next(i for i,s in enumerate(c['states']) if history_key(s['history'])==(('screen','unclear'),))
    children = [j for j,s in enumerate(c['states']) if len(s['history'])==2]
    c['transition'][i] = ['1/3' if j in children else '0' for j in range(len(c['states']))]
    c = edit('normalized_wrong_posterior')
    c['states'][i]['belief']['retained']['workshop_A']['posterior'] = {'power':'1/2','cable':'1/4','detector':'1/4'}
    c = edit('wrong_terminal_recommendation')
    c['states'][children[0]]['continuation']['answer'] = 'cable'
    c = edit('unsupported_logical_exclusion')
    c['states'][i]['logical_candidates'] = [p for p in c['states'][i]['logical_candidates'] if p[1]!='detector']
    return result


def reject_mutation(name,exported,expected,out):
    out.mkdir(parents=True)
    for c in exported['chains'].values():validate_chain(c)
    computed = {m:{g:analyze(c,g) for g in ('finished','resolved')} for m,c in exported['chains'].items()}
    compare_analysis(expected,computed)  # All four corruptions keep the mean/tail answers.
    try:compare_export(expected,exported)
    except AssertionError as error: oracle_message = str(error) or 'Source/export mismatch'
    else:raise AssertionError('Independent oracle accepted corruption: '+name)
    graph.write_json(out/'model.json',exported)
    source = lean_source(exported); path = out/'Certificate.lean'; path.write_text(source)
    try:verifier().run_lean(path)
    except RuntimeError as error: log = str(error)
    else:raise AssertionError('Lean accepted corruption: '+name)
    (out/'lean.log').write_text(log)
    # A missing import, resource limit or unrelated type error is not a successful
    # negative test. Require an error within the intended semantic obligation.
    target = {'stochastic_wrong_branch_weights':'C0_translation',
              'normalized_wrong_posterior':'C0_E0_belief_meaning',
              'wrong_terminal_recommendation':'C0_operational_meaning',
              'unsupported_logical_exclusion':'C0_logical_meaning'}[name]
    lines = source.splitlines(); first = next(i+1 for i,s in enumerate(lines) if s.startswith('theorem '+target+' '))
    last = next((i+1 for i in range(first,len(lines)) if lines[i].startswith(('theorem ','def ','end '))),len(lines)+1)
    locations = [int(n) for n in re.findall(r':(\d+):\d+: error:',log)]
    assert any(first<=n<last for n in locations),(target,log)
    assert 'Tactic `decide`' in log
    assert not any(x in log for x in ('maximum recursion depth','maximum number of heartbeats','unknown module','failed to synthesize'))
    report = dict(status='EXPECTED_REJECTION',oracle=oracle_message,ordinary_matrix_checks='PASS',
        unchanged_mean_and_tail_answers=True,failed_semantic_obligation=target,
        source_sha256=sha(path),log_sha256=sha(out/'lean.log'),model_sha256=sha(out/'model.json'))
    graph.write_json(out/'result.json',report)
    return report


def run(out):
    out = Path(out).resolve()
    if out.exists():raise ValueError('Use a fresh output directory')
    out.mkdir(parents=True)
    requests,labels = cases(); variants = family()
    # Freeze the existing engine before observing any test outcome.
    runtime = runtime_manifest()
    implementation = {**runtime,**{str(p.relative_to(ROOT)):sha(p) for p in Path(__file__).parent.glob('*.py')},
        'examples/probability_bridge/study.py':sha(ROOT/'examples/probability_bridge/study.py')}
    expected = {name:oracle(r) for name,r in requests.items()}
    family_expected = [oracle(r) for r in variants]
    # Hand-derived expectations, independent of both the compiler and path oracle.
    for model,mean,cost in [('workshop_A','5/3','7/3'),('workshop_B','19/10','14/5')]:
        e = expected['diagnostic'][model]
        assert e['analysis']['finished']['expected_steps']==e['analysis']['resolved']['expected_steps']==mean
        assert e['expected_cost']==cost
        assert expected['coarse_target'][model]['analysis']['resolved']['expected_steps']=='0'
        assert expected['renamed'][labels['models'][model]]['analysis']==e['analysis']
    unclear = next(s for s in expected['diagnostic']['workshop_A']['states'] if history_key(s['history'])==(('screen','unclear'),))
    assert unclear['beliefs']['workshop_A']['posterior']=={'power':'1/4','cable':'1/2','detector':'1/4'}
    assert unclear['beliefs']['workshop_B']['posterior']=={'power':'1/9','cable':'1/3','detector':'5/9'}
    protocol = dict(prepared_utc=datetime.now(timezone.utc).isoformat(),requests=requests,labels=labels,
        expected=expected,parameter_family=dict(seed=741923,requests=variants,expected=family_expected),
        runtime_sha256=runtime,implementation_sha256=implementation,
        bridge_verification_sha256=sha(ROOT/'thinker-lean/probability/.build/verified/verification.json'),
        scope='Authored new input with an independently implemented finite-universe oracle. Unchanged runtime; no physical measurement or independent human review.')
    graph.write_json(out/'protocol.json',protocol)
    for name,h in implementation.items():
        target = out/'implementation'/name;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/name,target);assert sha(target)==h
    shutil.copyfile(ROOT/'thinker-lean/probability/.build/verified/verification.json',out/'bridge-verification.json')
    summaries = {}; exports = {}; cells = 0
    for name,request in requests.items():
        run_dir = seed(out/name,request); summary = execute(run_dir)
        exported_graph = read_graph(run_dir)
        evidence = next(n for n in exported_graph['nodes'] if n['id']=='probability-check')
        exported = json.loads((run_dir/evidence['artifact']['path']).with_name('model.json').read_text())
        cells += compare_export(expected[name],exported)
        compare_analysis(expected[name],summary['result']['analysis'])
        assert summary['questions']['Q-translation']=='answered_conditionally'
        exports[name] = exported
        summaries[name] = dict(status='PASS',analysis=summary['result']['analysis'],
            oracle_expected_cost={m:e['expected_cost'] for m,e in expected[name].items()},
            generated_declarations=len(summary['result']['proof']['generated_theorems']),summary_sha256=sha(run_dir/'summary.json'))
        print(name,'PASS', {m:r['resolved']['expected_steps'] for m,r in summary['result']['analysis'].items()},flush=True)
    rows = []
    for i,(request,expectation) in enumerate(zip(variants,family_expected)):
        e = compile_policy(**request); cells += compare_export(expectation,e)
        a = {m:{g:analyze(c,g) for g in ('finished','resolved')} for m,c in e['chains'].items()}
        compare_analysis(expectation,a)
        rows.append(dict(case=i,status='PASS',state_counts={m:len(c['states']) for m,c in e['chains'].items()},analysis=a))
    graph.write_json(out/'parameter-family.json',dict(status='PASS',cases=rows,
        scope='24 independent oracle/compiler comparisons; these family variants do not have fresh Lean replay.'))
    negative = {}
    for name,exported in mutations(exports['diagnostic']).items():
        negative[name] = reject_mutation(name,exported,expected['diagnostic'],out/'negative'/name)
        print(name,'REJECTED by oracle and Lean',flush=True)
    assert runtime==runtime_manifest()
    assert all(sha(ROOT/name)==h for name,h in implementation.items())
    assert sha(ROOT/'thinker-lean/probability/.build/verified/verification.json')==protocol['bridge_verification_sha256']
    report = dict(status='PASS',actual_engine_runs=summaries,negative_controls=negative,
        parameter_variants=len(rows),exact_transition_entries_compared=cells,
        runtime_files_unchanged=len(runtime),protocol_sha256=sha(out/'protocol.json'),
        scope=protocol['scope'])
    graph.write_json(out/'verification.json',report)
    (out/'RUNS.md').write_text('# Independent observation-model transfer test\n\n'
        'Three new inputs run through the unchanged Thinker engine with fresh Lean checking. '
        'An independently implemented path oracle supplies the expected tables and outcomes.\n\n'
        '| Case | Graph | Result |\n|---|---|---|\n'+''.join(
            f'| {name} | [ASCII graph]({name}/GRAPH.txt) | [Result]({name}/summary.json) |\n' for name in requests)+
        '\n[Protocol and preregistered expectations](protocol.json) · [Verification](verification.json)\n\n'
        'The 24 parameter variants have oracle comparisons; four corruptions have recorded Lean rejection. '
        'These are authored diagnostic models, not hardware measurements.\n')
    print('PASS:',len(runtime),'runtime files unchanged;',cells,'exact transition comparisons',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
