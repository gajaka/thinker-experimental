#!/usr/bin/env python3
"""Build the pinned, isolated Lean environment for the optional PPGraph bridge."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PPG = HERE / '.lake/packages/PPGraph'
PIN = '03ffc2dd94fcdd5914e7dc184444a988d682a042'


def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def verify_checkout():
    if not (PPG/'.git').exists():
        raise RuntimeError('Run python3 -B thinker-lean/probability/verify.py to build the pinned dependency')
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=PPG,text=True).strip() != PIN:
        raise RuntimeError('PPGraph revision differs from the reviewed pin')
    # Pin the audit itself to the dependency commit, even in a dirty checkout.
    report=json.loads(subprocess.check_output(
        ['git', 'show', PIN + ':reports/PPGRAPH_AXIOM_AUDIT.json'], cwd=PPG))
    # The audit's source map checks uncommitted edits as well as the Git revision.
    sources=report['source_sha256']
    for name,h in sources.items():
        if sha(PPG/name)!=h: raise RuntimeError('Changed PPGraph proof input: '+name)
    return sources


def environment():
    sources=verify_checkout()
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=HERE,text=True).strip()
    absolute=[str((HERE/p).resolve()) if not Path(p).is_absolute() else p for p in paths.split(os.pathsep)]
    lean=subprocess.check_output(['lake','env','which','lean'],cwd=HERE,text=True).strip()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(HERE/'.build'),*absolute]))
    return lean,env,sources


def run_lean(source, output=None):
    lean,env,_=environment()
    args=[lean,'-DwarningAsError=true']
    if output: args+=['-o',str(output)]
    args.append(str(Path(source).resolve()))
    result=subprocess.run(args,cwd=HERE,env=env,text=True,capture_output=True,timeout=180)
    if result.returncode: raise RuntimeError(result.stdout+result.stderr)
    return result.stdout+result.stderr


def build():
    (HERE/'.build').mkdir(exist_ok=True)
    if PPG.exists():
        verify_checkout()
    dependencies=subprocess.run(['lake','build','PPGraph.Finite.Lumping.Basic','PPGraph.Repair.ObservableKernel'],
        cwd=HERE,text=True,capture_output=True,timeout=1200)
    (HERE/'.build/dependencies.log').write_text(dependencies.stdout+dependencies.stderr)
    if dependencies.returncode: raise RuntimeError('Dependency build failed; see .build/dependencies.log')
    output=run_lean(HERE/'ThinkerProbability.lean',HERE/'.build/ThinkerProbability.olean')
    output+=run_lean(HERE/'Examples.lean',HERE/'.build/Examples.olean')
    output+=run_lean(HERE/'ObservationSemantics.lean',HERE/'.build/ObservationSemantics.olean')
    (HERE/'.build/build.log').write_text(output)
    return output


def main():
    results=HERE/'.build/verified';results.mkdir(parents=True,exist_ok=True)
    (results/'verification.json').write_text(json.dumps(dict(status='RUNNING'))+'\n')
    try:
        build()
        output=run_lean(HERE/'Audit.lean')
        (results/'audit.log').write_text(output)
        audit=json.loads(next(line.removeprefix('THINKER_PROBABILITY_AUDIT ') for line in output.splitlines() if line.startswith('THINKER_PROBABILITY_AUDIT ')))
        _,_,sources=environment()
        report=dict(status='PASS',audit=audit,
            lean_version=subprocess.check_output(['lake','env','lean','--version'],cwd=HERE,text=True).strip(),
            ppgraph_revision=PIN,ppgraph_source_sha256=sources,
            input_sha256={str(p.relative_to(HERE)):sha(p) for p in [HERE/'ThinkerProbability.lean',HERE/'Examples.lean',HERE/'ObservationSemantics.lean',HERE/'Audit.lean',HERE/'lean-toolchain',HERE/'lakefile.lean',HERE/'lake-manifest.json',Path(__file__)]},
            olean_sha256=sha(HERE/'.build/ThinkerProbability.olean'),
            objects_sha256={p.name:sha(p) for p in (HERE/'.build').glob('*.olean')},
            scope='Lean finite-model bridge, independent observation semantics and transitive theorem axioms. Per-export translation validation is separate. No universal Python compiler or physical model verification.')
        (results/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
        print('PASS: probability bridge;',audit['theorem_declarations'],'theorems audited')
    except Exception as exc:
        (results/'verification.json').write_text(json.dumps(dict(status='FAIL',error=str(exc)),indent=2)+'\n')
        raise


if __name__=='__main__':main()
