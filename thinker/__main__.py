"""Thinker's local project interface. Run with python3 -m thinker --help."""
import argparse
import json
from pathlib import Path
import signal
import sys

from .workspace import Workspace
from .store import graph, read_graph


def read_json(path):return json.loads(Path(path).expanduser().read_text())


def main(argv=None):
    ap=argparse.ArgumentParser(prog='python3 -m thinker',description='Local, versioned research sessions with evidence and optional Lean policy checking.')
    sub=ap.add_subparsers(dest='command',required=True)
    p=sub.add_parser('paper',help='Read a paper with a Thinker-invoked semantic model; no prepared question contract')
    p.add_argument('source');p.add_argument('--out',required=True)
    p.add_argument('--focus',default='');p.add_argument('--model')
    p.add_argument('--codex',default='codex');p.add_argument('--model-timeout',type=int,default=240)
    p.add_argument('--backend',choices=('codex','mlx'),default='codex')
    p.add_argument('--local-model',help='Verified local snapshot for the MLX backend')
    p.add_argument('--adapter',help='Locally trained MLX adapter with a training receipt')
    p.add_argument('--local-max-context',type=int,default=16384)
    p.add_argument('--local-max-tokens',type=int,default=4096)
    p.add_argument('--citations',choices=('spans','quotes'),default='spans')
    p=sub.add_parser('init',help='Create an empty local project');p.add_argument('path');p.add_argument('--name',required=True)
    for command in ('new','list','show','run','resume','fork','graph','export'):
        p=sub.add_parser(command);p.add_argument('--project',required=True)
        if command not in ('new','list'):p.add_argument('session')
        if command=='new':
            p.add_argument('--request',required=True);p.add_argument('--sources',help='Captured bundle containing contract.json and sources/ for an original-paper request')
            p.add_argument('--label',default='');p.add_argument('--policy-check',choices=('lean','python'),default='lean')
        if command in ('run','resume'):p.add_argument('--steps',type=int,help='Pause after this many newly accepted steps')
        if command=='fork':
            p.add_argument('--request');p.add_argument('--policy');p.add_argument('--goal',choices=('select','nonempty','verify'))
            p.add_argument('--reason',required=True);p.add_argument('--label',default='')
            p.add_argument('--policy-check',choices=('lean','python'))
        if command=='export':p.add_argument('--out',required=True)
    args=ap.parse_args(argv)
    try:
        if args.command=='paper':
            from .paper_model import CodexModel
            from .paper_entry import run_paper
            if args.backend=='mlx':
                if not args.local_model or args.model:
                    raise ValueError('MLX requires --local-model; --model selects a Codex model')
                from .learning.local_model import MLXModel
                backend=MLXModel(args.local_model,adapter=args.adapter,timeout=args.model_timeout,
                                 max_context=args.local_max_context,max_tokens=args.local_max_tokens)
            else:
                if args.local_model or args.adapter or args.local_max_context!=16384 or args.local_max_tokens!=4096:
                    raise ValueError('--local-model and --adapter require --backend mlx')
                backend=CodexModel(args.codex,args.model,args.model_timeout)
            result=run_paper(args.source,args.out,backend,args.focus,citation_mode=args.citations)
        elif args.command=='init':
            w=Workspace.create(args.path,args.name);result=dict(project=w.project,path=str(w.root))
        else:
            w=Workspace(args.project)
            if args.command=='new':result=w.new(read_json(args.request),source_root=args.sources,label=args.label,policy_check=args.policy_check)
            elif args.command=='list':result=w.list()
            elif args.command=='show':result=w.show(args.session)
            elif args.command=='graph':
                p,_=w.metadata(args.session)
                sys.stdout.write(graph.render(read_graph(p)));return 0
            elif args.command in ('run','resume'):
                cancelled=[False];old=signal.getsignal(signal.SIGINT)
                signal.signal(signal.SIGINT,lambda *_:cancelled.__setitem__(0,True))
                try:result=w.run(args.session,resume=args.command=='resume',steps=args.steps,should_stop=lambda:cancelled[0])
                finally:signal.signal(signal.SIGINT,old)
            elif args.command=='fork':result=w.fork(args.session,request=read_json(args.request) if args.request else None,
                policy=read_json(args.policy) if args.policy else None,goal=args.goal,reason=args.reason,label=args.label,policy_check=args.policy_check)
            else:result=w.export(args.session,args.out)
        print(json.dumps(result,indent=2,sort_keys=True));return 0
    except (ValueError,OSError,KeyError,TypeError,ZeroDivisionError) as exc:
        print('thinker: '+str(exc),file=sys.stderr);return 2


if __name__=='__main__':raise SystemExit(main())
