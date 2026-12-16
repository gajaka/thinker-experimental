"""Repository-local session creation and execution, independent of example scripts."""
import copy
import json
from pathlib import Path
import shutil
from . import Engine, Limits
from .goal_analysis import GoalAnalysisAdapter, GOALS, METHODS, MEANINGS, QUESTIONS
from .paper_analysis import PaperAnalysisAdapter, sha
from .research import ResearchPlanner, ResearchExecutor, ResearchReviewer, digest, require
from .store import graph, read_graph


def copy_source_bundle(source_root, destination):
    source_root=Path(source_root).resolve();destination=Path(destination)
    contract=source_root/'contract.json'
    data=json.loads(contract.read_text())
    paths=[]
    for name,expected in data['source_hashes'].items():
        relative=Path(name)
        require(not relative.is_absolute() and '..' not in relative.parts, 'Invalid source artifact path')
        path=(source_root/'sources'/relative).resolve()
        require(path.is_relative_to(source_root/'sources') and path.is_file() and sha(path)==expected,'Source artifact mismatch: '+name)
        paths.append((relative,path))
    destination.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(contract,destination/'contract.json')
    for name,path in paths:
        target=destination/'sources'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(path,target)


def data_from_paper(contract):
    return {**{k: copy.deepcopy(contract[k]) for k in
               ('domain', 'properties', 'anchor_x', 'rows', 'metric_directions')}, 'binding': None}


def validate_source(request, run):
    if request['origin']['kind'] == 'original-paper':
        path = run/'artifacts/contract.json'
        require(sha(path) == request['origin']['contract_sha256'], 'Original contract mismatch')
        c = json.loads(path.read_text())
        require(request['data'] == data_from_paper(c), 'Original data were changed; declare a new authored input instead')
        checked = PaperAnalysisAdapter(run).sources()
        return dict(origin=request['origin'], checked=checked,
                    policy_scope='Any selection policy is an explicit experimental input, not attributed to the paper.')
    require(request['origin']['kind'] in ('authored-control', 'declared-input') and request['origin'].get('description'), 'Undeclared input origin')
    return dict(origin=request['origin'], data_sha256=digest(request['data']),
                scope='User-declared structured input; external measurement and semantic correspondence are not independently established.')


def seed(run, request, source_root=None):
    run = Path(run).resolve()
    require(not run.exists() or not any(run.iterdir()), 'Use a fresh run directory')
    kind = request['goal']['kind']; require(kind in GOALS, 'Unsupported goal')
    g = graph.init(run, GOALS[kind][0], GOALS[kind][0], max_steps=16)
    if request['origin']['kind'] == 'original-paper':
        require(source_root is not None, 'Original-paper input requires its captured source bundle')
        source_root = Path(source_root).resolve()
        copy_source_bundle(source_root, run/'artifacts')
    path = run/'artifacts/request.json'; path.write_text(json.dumps(request, indent=2, sort_keys=True)+'\n')
    common = dict(context='C0', origin='Host-supplied typed input and requested goal')
    ev = dict(common, id='input-evidence', kind='evidence', title='Versioned problem input',
              content='Input meanings, source scope and policy are supplied assumptions; no outcomes or selected sequence are supplied.',
              evidence_kind='source', locator='artifacts/request.json', artifact=dict(path='artifacts/request.json', sha256=sha(path)))
    nodes = [ev, dict(common, id='goal-input', kind='construction', title='Typed input and goal',
        content=json.dumps(request, sort_keys=True), request=request, evidence_ids=[ev['id']])]
    relations = []
    relevant = {literal.fact for route in GOALS[kind][1] for literal in route}
    while True:
        expanded = relevant | {d for name, _, _, deps, _, _ in METHODS if name in relevant for d in deps}
        if expanded == relevant: break
        relevant = expanded
    for name, skill, operation, deps, cost, control in METHODS:
        q = graph.question('Q-'+name, QUESTIONS[name], purpose='Resolve this dependency only when the current goal needs it.')
        q.update(origin='Reusable operation contract', answer_contract=MEANINGS[name]+' A negative or missing result must retain its scope.',
                 work_status='active' if name in relevant else 'deferred',
                 interest=dict(level='high' if name in relevant else 'low', reason='Required by the declared goal dependencies.' if name in relevant else 'No current goal dependency requires this check.', revisit_when='The requested goal or available methods change.'))
        if deps:
            q['composition']=dict(mode='custom', children=['Q-'+d for d in deps], rule='These are method prerequisites, not sufficient answers to this question; the selected check must still execute.')
        nodes.append(q)
        for dep in deps:
            relations.append(dict(id='dep-'+name+'-'+dep, source=q['id'], type='depends_on', target='Q-'+dep,
                                  reason='The method requires an established positive result for this dependency.'))
    children = {'select':['Q-choice'], 'nonempty':['Q-region'], 'verify':['Q-region','Q-universal']}[kind]
    # The input goal defines the answer contract; method dependencies are shared.
    action = dict(id='goal-input-setup', action='Retain input, goal and the shared capability questions',
        skill='thinker-insight', operation='construct', targets=['Q0'], expected_gain='Executable obligations without precomputed answers.',
        cost='Host preparation', reason='The language-to-model mapping is explicit input.', evidence_plan='Capture the input and source identities.')
    packet = graph.packet_template(g)
    packet.update(decision=dict(candidates=[action], selected=action['id'], reason=action['reason']),
        reviews={stage:{r:dict(decision='admit', note='Typed input only; no scientific answer or per-case action sequence supplied.') for r in graph.RIDERS} for stage in ('before','after')},
        execution=dict(outcome='progress', summary='Shared methods and typed problem captured.', evidence_ids=[ev['id']],
                       skill_use=graph.skill_receipt(g,'thinker-insight','construct')),
        add_nodes=nodes, add_relations=relations,
        update_questions=[dict(id='Q0', reason='Decompose the declared goal; generic method dependencies determine the remaining work.',
            changes=dict(interest=dict(level='high', reason='This is the explicitly requested goal.', revisit_when='The user changes the research objective.'), composition=dict(mode='custom', children=children,
                rule='Use the declared goal routes; universal verification additionally requires a nonempty region. A negative availability result is not a negative theorem.')))])
    graph.apply(run, packet)
    return run


def build_engine(run, adapter, *, verified=False, should_stop=None):
    registry=adapter.registry()
    if verified:
        from .policy_check import CheckedGoalPlanner
        planner=CheckedGoalPlanner(adapter,registry)
    else:
        planner=ResearchPlanner(adapter,registry)
    study,_=planner.snapshot(read_graph(Path(run)))
    return Engine(run,planner,ResearchExecutor(planner),ResearchReviewer(planner),
        completion_criteria=study.criteria,limits=Limits(max_attempts=24,max_result_revisions=0),should_stop=should_stop)


def summarize(run, report):
    run=Path(run).resolve();adapter=GoalAnalysisAdapter(run,validate_source);g=read_graph(run)
    events=json.loads((run/'engine.json').read_text())['events']
    summary=dict(engine=report,input_data_sha256=digest(adapter.request['data']),goal=adapter.request['goal'],
        methods_sha256=digest(METHODS),selected=[e['decision']['selected'] for e in events if e['kind']=='selected'],
        checks={k:n['goal_check'] for k,n in adapter.records(g).items()},
        questions={n['id']:n['answer_status'] for n in g['nodes'] if n['kind']=='question'},
        scope='Actual shared planner execution over supplied typed inputs. No autonomous source interpretation or learned interestingness.')
    graph.write_json(run/'summary.json',summary)
    return summary


def execute(run, *, resume=False, steps=None, verified=False, should_stop=None):
    run=Path(run).resolve();adapter=GoalAnalysisAdapter(run,validate_source)
    require(steps is None or type(steps) is int and steps>0,'Step limit must be positive')
    engine=build_engine(run,adapter,verified=verified)
    start=sum(e['kind']=='accepted' for e in engine.state['events'])
    engine.should_stop=lambda: bool(should_stop and should_stop()) or (steps is not None and
        sum(e['kind']=='accepted' for e in engine.state['events'])-start>=steps)
    return summarize(run,engine.run(resume=resume))
