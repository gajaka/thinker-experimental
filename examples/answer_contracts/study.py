"""Exercise both answer skills through existing validated domain handlers."""
import argparse
import json
from pathlib import Path
import shutil

from examples.circuit_diagnosis import study as circuit, extension
from examples.sequence_value.cases import problem
from examples.sequence_value.study import TapeObserver, execute
from thinker.sequence_research import seed
from thinker.workspace import runtime_manifest, ROOT
from thinker.paper_analysis import sha
from thinker.store import graph, read_graph


def run_all(out):
    out=Path(out).resolve()
    if out.exists():raise ValueError('Use a fresh output directory')
    out.mkdir(parents=True)
    runtime=runtime_manifest()
    paths={**runtime,**{str(p.relative_to(ROOT)):sha(p) for d in ('circuit_diagnosis','sequence_value','answer_contracts') for p in (ROOT/'examples'/d).glob('*.py')}}
    protocol=dict(runtime_sha256=runtime,implementation_sha256=paths,
        cases=['exact_output','exact_probe','unresolved_probe','uncertain_decision'],
        scope='Existing deterministic and noisy controls, new explicit skill routing. No new optimizer, theorem or hardware measurement.')
    graph.write_json(out/'protocol.json',protocol)
    for name in paths:
        dest=out/'implementation'/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/name,dest)
    runs={}
    run=circuit.seed(out/'exact_output',policy='complete')
    runs['exact_output']=circuit.execute(run,'healthy')
    run=extension.seed(out/'exact_probe')
    runs['exact_probe']=extension.execute(run,'10/sa0')
    run=extension.seed(out/'unresolved_probe',available=[])
    runs['unresolved_probe']=extension.execute(run,'10/sa0')
    run=seed(out/'uncertain_decision',problem())
    observer=TapeObserver(dict(calibrate='A',probe_A='pass'))
    runs['uncertain_decision']=execute(run,observer)
    assert runs['exact_output']['remaining']==['healthy']
    assert runs['exact_probe']['remaining']==['10/sa0']
    assert runs['unresolved_probe']['remaining']==['10/sa0','22/sa1']
    assert runs['unresolved_probe']['engine']['status']=='partial'
    assert runs['uncertain_decision']['target_status']=='partial'
    assert runs['uncertain_decision']['records']['decision']['conditional_loss_by_model']=={'A_reliable':'1','B_reliable':'5'}
    summary={}
    for name,result in runs.items():
        run=out/name;g=read_graph(run);graph.validate_graph(g,run)
        used=[(s['skill'],s['operation']) for s in g['skill_history']]
        required=('thinker-decide-under-uncertainty','recommend') if name=='uncertain_decision' else ('thinker-establish-answer','establish')
        assert required in used
        summary[name]=dict(engine_status=result['engine']['status'],skills=used,
            question_status={n['id']:n['answer_status'] for n in g['nodes'] if n['kind']=='question'},
            summary_sha256=sha(run/'summary.json'))
    assert runtime==runtime_manifest()
    assert all(sha(ROOT/name)==h for name,h in paths.items())
    graph.write_json(out/'verification.json',dict(status='PASS',runs=summary,scope=protocol['scope']))
    lines=['# Exact answers and decisions with residual risk','',protocol['scope'],'',
        '| Case | Engine status | Graph |','|---|---|---|']
    lines += [f"| {name} | {result['engine_status']} | [ASCII]({name}/GRAPH.txt) |" for name,result in summary.items()]
    (out/'RUNS.md').write_text('\n'.join(lines)+'\n')
    print(json.dumps({name:r['engine_status'] for name,r in summary.items()},indent=2))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--out',type=Path,required=True)
    run_all(parser.parse_args().out)
