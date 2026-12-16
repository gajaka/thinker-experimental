"""Local research projects and immutable session versions.

The graph journal remains the authority for accepted research changes. This
module owns project/session creation, provenance, explicit resume and branching.
It is a local, trusted single-user application, not a multi-tenant service.
"""
from contextlib import contextmanager
import copy
from datetime import datetime, timezone
from fractions import Fraction
import fcntl
import json
from pathlib import Path
import re
import shutil
import uuid

from . import sessions
from .goal_analysis import GOALS
from .paper_analysis import sha
from .research import require
from .store import graph, read_graph

ROOT=Path(__file__).resolve().parents[1]
FORMAT=1


def now(): return datetime.now(timezone.utc).isoformat()


def runtime_manifest():
    files=list((ROOT/'thinker').rglob('*.py'))
    # A skill's behavior includes its helpers and references, not only SKILL.md.
    # Existing sessions retain their old manifests; a changed runtime requires
    # a new session version rather than rewriting historical evidence.
    files += [p for p in (ROOT/'.agents/skills').rglob('*') if p.is_file()
              and p.suffix in {'.py', '.md', '.json', '.yaml', '.yml'}
              and '__pycache__' not in p.parts]
    files += list((ROOT/'thinker-lean').glob('*.lean'))
    files += list((ROOT/'thinker-lean/ThinkerLean').glob('*.lean'))
    files += [ROOT/'thinker-lean'/p for p in ('lakefile.toml','lake-manifest.json','lean-toolchain','scripts/verify.py')]
    # Optional Mathlib/PPGraph layer is separate from the Std-only core. Capture
    # its sources, never compiled caches or generated per-run certificates.
    files += list((ROOT/'thinker-lean/probability').glob('*.lean'))
    files += list((ROOT/'thinker-lean/probability').glob('*.py'))
    files += [ROOT/'thinker-lean/probability'/p for p in
              ('lakefile.lean', 'lake-manifest.json', 'lean-toolchain')]
    return {str(p.relative_to(ROOT)):sha(p) for p in sorted(files)}


def validate_request(request):
    require(isinstance(request,dict) and request.get('version')==1,'Request version must be 1')
    require(set(request)=={'version','origin','data','goal'},'Request needs exactly version, origin, data and goal')
    origin=request['origin'];require(isinstance(origin,dict),'Origin must be an object')
    require(origin.get('kind') in ('original-paper','authored-control','declared-input'),'Unsupported input provenance')
    require(origin.get('kind')=='original-paper' or bool(origin.get('description')),'Describe the origin of declared inputs')
    g=request['goal'];d=request['data']
    require(isinstance(g,dict) and g.get('kind') in GOALS,'Choose goal select, nonempty or verify')
    require(set(g)<={'kind','property','policy'} and isinstance(g.get('property'),str),'Invalid goal fields')
    require(isinstance(d,dict) and set(d)=={'domain','properties','anchor_x','rows','metric_directions','binding'},'Invalid data fields')
    require(isinstance(d['domain'],dict) and bool(d['domain']),'A declared coordinate domain is required')
    for name,bounds in d['domain'].items():
        require(isinstance(name,str) and bool(name) and isinstance(bounds,list) and len(bounds)==2,'Invalid coordinate interval')
        require(Fraction(bounds[0])<=Fraction(bounds[1]),'The base domain contains a reversed interval')
    Fraction(d['anchor_x'])
    require(isinstance(d['properties'],dict) and g['property'] in d['properties'],'Requested property is not defined')
    require(isinstance(d['rows'],list) and all(isinstance(r,dict) for r in d['rows']),'Rows must be objects')
    require(isinstance(d['metric_directions'],dict) and all(v in ('min','max') for v in d['metric_directions'].values()),'Metric directions must be min or max')
    require(d['binding'] is None or isinstance(d['binding'],dict),'Binding must be null or an object')
    require(g.get('policy') is None or isinstance(g['policy'],dict),'Policy must be null or an object')
    # Each numerical method still checks its own precise supported language.
    return request


class Workspace:
    def __init__(self, root):
        self.root=Path(root).expanduser().resolve()
        self.path=self.root/'project.json'
        require(self.path.is_file(),'Initialize a project first with: python3 -m thinker init PATH')
        self.project=json.loads(self.path.read_text())
        require(self.project.get('format')==FORMAT,'Unsupported project format')

    @classmethod
    def create(cls, root, name):
        root=Path(root).expanduser().resolve()
        require(isinstance(name,str) and bool(name.strip()),'Project name is required')
        root.mkdir(parents=True,exist_ok=True)
        require(not any(root.iterdir()),'Initialize an empty directory; existing content is preserved')
        (root/'sessions').mkdir()
        graph.write_json(root/'project.json',dict(format=FORMAT,id=str(uuid.uuid4()),name=name,created_at=now()))
        return cls(root)

    @contextmanager
    def lock(self):
        with (self.root/'.project.lock').open('a') as f:
            try:fcntl.flock(f.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
            except BlockingIOError:raise ValueError('Another operation is updating this project')
            try:yield
            finally:fcntl.flock(f.fileno(),fcntl.LOCK_UN)

    def path_for(self, ident):
        require(isinstance(ident,str) and re.fullmatch(r's-[a-f0-9]{12}',ident),'Invalid session ID')
        p=(self.root/'sessions'/ident).resolve()
        require(p.is_relative_to(self.root/'sessions') and p.is_dir(),'Session not found')
        return p

    def metadata(self, ident, current_runtime=False):
        p=self.path_for(ident);m=json.loads((p/'session.json').read_text())
        require(m.get('format')==FORMAT and m.get('id')==ident,'Invalid session metadata')
        require(sha(p/'artifacts/request.json')==m['request_sha256'],'Session input changed; create a branch instead')
        if current_runtime:
            require(m['runtime_sha256']==runtime_manifest(),'Runtime changed since this session was created; fork a new session to use the new version')
            if m['policy_check']=='lean':
                from .policy_check import LeanPolicyOracle
                require(m['policy_checker_sha256']==LeanPolicyOracle().binary_hash,
                        'Lean checker build changed; fork a new session to use it')
        return p,m

    def new(self, request, *, label='', source_root=None, policy_check='lean', parent=None, reason=''):
        validate_request(request)
        require(policy_check in ('lean','python'),'Policy check must be lean or python')
        oracle=None
        if policy_check=='lean':
            from .policy_check import LeanPolicyOracle
            oracle=LeanPolicyOracle()  # Fail before creating anything if audit/binary is missing.
        with self.lock():
            lineage=None
            if parent:
                old,meta=self.metadata(parent)
                # An active writer must not race with capturing the parent boundary.
                from .engine import engine_lock
                with engine_lock(old):
                    journal=json.loads((old/'journal.json').read_text());read_graph(old)
                    lineage=dict(id=parent,request_sha256=meta['request_sha256'],journal_sha256=sha(old/'journal.json'),revision=len(journal['events']),reason=reason)
                require(bool(reason.strip()),'A branch needs a reason for changing the request')
            ident='s-'+uuid.uuid4().hex[:12];stage=self.root/'sessions'/('.creating-'+ident)
            destination=self.root/'sessions'/ident
            try:
                sessions.seed(stage,request,source_root=source_root)
                sessions.validate_source(request,stage)
                meta=dict(format=FORMAT,id=ident,label=label or request['goal']['kind'],created_at=now(),
                    request_sha256=sha(stage/'artifacts/request.json'),runtime_sha256=runtime_manifest(),
                    policy_check=policy_check,policy_checker_sha256=oracle.binary_hash if oracle else None,parent=lineage)
                graph.write_json(stage/'session.json',meta)
                stage.rename(destination)
            except BaseException:
                if stage.exists():shutil.rmtree(stage)
                raise
        return self.show(ident)

    def show(self, ident):
        p,m=self.metadata(ident);g=read_graph(p)
        state=json.loads((p/'engine.json').read_text()) if (p/'engine.json').exists() else {}
        request=json.loads((p/'artifacts/request.json').read_text())
        checks=[json.loads(line) for line in (p/'policy_checks.jsonl').read_text().splitlines()] if (p/'policy_checks.jsonl').exists() else []
        return dict(session=m,goal=request['goal'],status=state.get('status','ready'),reason=state.get('reason','Ready to run.'),
            revision=g['revision'],selected=[e['decision']['selected'] for e in state.get('events',[]) if e['kind']=='selected'],
            open_questions=[dict(id=n['id'],title=n['title'],work_status=n['work_status']) for n in g['nodes'] if n['kind']=='question' and not graph.resolved(n['answer_status'])],
            policy_comparisons=len(checks),graph=str(p/'GRAPH.txt'),scope='Structured-input research workbench; model interpretation and checker correspondence remain explicit obligations.')

    def list(self):
        return [self.show(p.name) for p in sorted((self.root/'sessions').glob('s-*')) if p.is_dir()]

    def run(self, ident, *, resume=False, steps=None, should_stop=None):
        p,m=self.metadata(ident,current_runtime=True)
        # Source and request changes cannot be smuggled into continuation.
        request=json.loads((p/'artifacts/request.json').read_text());sessions.validate_source(request,p)
        result=sessions.execute(p,resume=resume,steps=steps,verified=m['policy_check']=='lean',should_stop=should_stop)
        return dict(result=result,session=self.show(ident))

    def fork(self, ident, *, request=None, policy=None, goal=None, reason, label='', policy_check=None):
        p,m=self.metadata(ident)
        value=json.loads((p/'artifacts/request.json').read_text()) if request is None else copy.deepcopy(request)
        if policy is not None:value['goal']['policy']=policy
        if goal is not None:value['goal']['kind']=goal
        return self.new(value,label=label,source_root=p/'artifacts',policy_check=policy_check or m['policy_check'],parent=ident,reason=reason)

    def export(self, ident, destination):
        p,m=self.metadata(ident);destination=Path(destination).expanduser().resolve()
        require(not destination.exists(),'Export destination must be new')
        require(not destination.is_relative_to(self.root),'Export outside the project to keep session storage separate')
        from .engine import engine_lock
        with engine_lock(p):
            read_graph(p)
            # Full evidence remains verifiable offline. No scripts are executed on export.
            stage=destination.with_name('.export-'+uuid.uuid4().hex)
            try:
                shutil.copytree(p,stage,ignore=shutil.ignore_patterns('.engine.lock','.lock'))
                files={str(f.relative_to(stage)):sha(f) for f in sorted(stage.rglob('*')) if f.is_file()}
                graph.write_json(stage/'export_manifest.json',dict(format=1,session=ident,created_at=now(),files_sha256=files,
                    scope='Self-contained session evidence; referenced source content is included.'))
                require(not destination.exists(),'Export destination appeared during export')
                stage.rename(destination)
            except BaseException:
                if stage.exists():shutil.rmtree(stage)
                raise
        return dict(destination=str(destination),files=len(files),session=ident)
