"""Invoke probability certificates as an existing establish-answer skill."""
import json
from pathlib import Path

from .contracts import Result
from .research import Fact, Literal, Operation, Study, Handler, Registry, digest, require
from .paper_analysis import sha
from .store import graph
from .workspace import runtime_manifest
from .probability_bridge import compile_policy, analyze
from .probability_proof import lean_source, replay

CRITERIA = 'Check completion and exact-resolution guarantees of the committed policy under each fixed model.'


def seed(run, request):
    require(set(request)=={'problem','policy','target'},'Expected problem, policy and explicit logical target')
    compile_policy(**request)
    run=Path(run).resolve();require(not run.exists() or not any(run.iterdir()),'Use a fresh run directory')
    g=graph.init(run,CRITERIA,'What does this research policy actually guarantee?',max_steps=4)
    path=run/'artifacts/probability-input.json';graph.write_json(path,request)
    runtime=run/'artifacts/runtime.json';graph.write_json(runtime,runtime_manifest())
    common=dict(context='C0',origin='Declared finite model')
    ev=dict(common,id='probability-source',kind='evidence',title='Bound model, policy and logical support',
        content='The observation probabilities, logical exclusions and target interpretation are explicit assumptions.',
        evidence_kind='source',locator=str(path.relative_to(run)),artifact=dict(path=str(path.relative_to(run)),sha256=sha(path)))
    source=dict(common,id='probability-input',kind='construction',title='Policy verification contract',
        content=CRITERIA,request=request,runtime_sha256=sha(runtime),evidence_ids=[ev['id']])
    questions=[graph.question('Q-translation','Does the exported chain implement the declared observations and policy?',purpose='Check the translation against independent Lean history semantics, including logical support.'),
        graph.question('Q-finish','When does the episode finish?',purpose='Bound work without claiming the scientific answer is true.'),
        graph.question('Q-resolve','Can we certify the expected time to exact target resolution?',purpose='Separate target determination from recommendation and stopping; retain incomplete mean claims.'),
        graph.question('Q-world',request['target']['meaning'],purpose='The underlying question requires actual evidence; analyzing a policy does not execute it.')]
    action=dict(id='bind-probability-model',action='Bind the policy and two distinct goal predicates',
        skill='thinker-insight',operation='construct',targets=['Q0'],expected_gain='Make a precise proof obligation.',
        cost='Input preparation',reason='Completion and resolution have different contracts.',evidence_plan='Immutable source, policy and logical-support tables.')
    packet=graph.packet_template(g)
    packet.update(decision=dict(candidates=[action],selected=action['id'],reason=action['reason']),
        reviews={stage:{r:dict(decision='admit',note='Declared model only; probability certificates do not validate the physical assumptions.') for r in graph.RIDERS} for stage in ('before','after')},
        execution=dict(outcome='progress',summary='Bound the model and distinct questions.',evidence_ids=[ev['id']],skill_use=graph.skill_receipt(g,'thinker-insight','construct')),
        add_nodes=[ev,source,*questions],update_questions=[dict(id='Q0',reason='Separate performance questions from the physical answer.',changes=dict(composition=dict(mode='custom',children=[q['id'] for q in questions],rule='The analysis can finish while the factual question remains open.')))])
    graph.apply(run,packet);return run


class ProbabilityAdapter:
    def __init__(self,run):self.run=Path(run).resolve();self._checked={}

    def request(self,g):
        ns={n['id']:n for n in g['nodes']};path=self.run/'artifacts/probability-input.json'
        request=json.loads(path.read_text());runtime=self.run/'artifacts/runtime.json'
        require(sha(path)==ns['probability-source']['artifact']['sha256'] and request==ns['probability-input']['request'],'Changed probability input')
        require(sha(runtime)==ns['probability-input']['runtime_sha256'] and json.loads(runtime.read_text())==runtime_manifest(),'Runtime changed; use a new run')
        return request

    def snapshot(self,g):
        identity=digest(self.request(g));support=tuple(n['id'] for n in g['nodes'] if n.get('probability_certificate')==identity)
        fact=Fact('checked',dict(input=identity,meaning=CRITERIA),support)
        op=Operation('check-policy','Check the policy with the Lean probability bridge',
            'thinker-establish-answer','establish',('Q0',),'probability',dict(input_sha256=identity),
            (),('checked',),(),'check',1,'Distinguish finite session work from exact target resolution.',
            'Validate each export against source observation semantics, then check rational certificates in Lean; keep physical interpretation separate.',
            dict(progress='Retain checked model guarantees.',tool_failure='Retain missing proof without claiming success.'))
        return Study('probability:'+identity,CRITERIA,((Literal('checked'),),),(fact,),(op,))

    def result(self,value,path):
        relative=str(path.relative_to(self.run));common=dict(context='C0',origin='Executed Lean probability bridge')
        ev=dict(common,id='probability-check',kind='evidence',title='Fresh Lean check and exact finite models',
            content='Kernel-checked per-export correspondence with the declared observation model and policy, followed by probability certificates. Physical interpretation and primitive input encoding remain outside the proof.',
            evidence_kind='checker',locator=relative,artifact=dict(path=relative,sha256=sha(path)))
        claim=dict(common,id='probability-result',kind='claim',title='What the committed policy guarantees',
            content=json.dumps(value['analysis'],sort_keys=True),status='formal_record',
            evidence_ids=[ev['id']],probability_certificate=value['request_sha256'])
        insight=dict(common,id='probability-insight',kind='insight',title='Next research obligation',
            content=value['next_obligation'],status='derived',evidence_ids=[ev['id']])
        unresolved=any(v['resolved']['expected_steps']=='not_certified' for v in value['analysis'].values())
        return Result('progress',CRITERIA,dict(add_nodes=[ev,claim,insight],
            add_inferences=[dict(id='probability-inference',premise_mode='all',premises=['probability-input'],
                conclusions=[claim['id']],evidence_ids=[ev['id']],rule='Validate source-to-table correspondence, then instantiate checked mean, tail or closed-bad theorems under the declared realization law.'),
                dict(id='probability-insight-inference',premise_mode='all',premises=[claim['id']],conclusions=[insight['id']],evidence_ids=[ev['id']],rule='State the remaining experimental or modeling obligation without changing the target.')],
            add_relations=[dict(id='probability-next',source=insight['id'],target='Q-world',type='motivates',reason='The model result guides further work; it does not supply a physical observation.')],
            update_questions=[dict(id=q,reason='Retain the exact checked conclusions and any incomplete mean claim.',changes=dict(answer_status='partial' if q=='Q-resolve' and unresolved else 'answered_conditionally',answer_ids=[claim['id']])) for q in ('Q0','Q-translation','Q-finish','Q-resolve')] +
                [dict(id='Q-world',reason='No observation was made by this verification operation.',changes=dict(answer_status='partial',answer_ids=[claim['id']]))]),[ev['id']])

    def execute(self,view,op,skill,workspace):
        request=self.request(view.graph);exported=compile_policy(**request)
        graph.write_json(workspace/'model.json',exported)
        receipt=replay(exported,workspace)
        analysis={m:{g:analyze(c,g) for g in ('finished','resolved')} for m,c in exported['chains'].items()}
        resolved=all(r['resolved']['finite_mean'] is not None for r in analysis.values())
        value=dict(request_sha256=digest(request),model_sha256=sha(workspace/'model.json'),analysis=analysis,proof=receipt,
            next_obligation='Execute the declared exact observation and validate its physical assumptions.' if resolved else
                'The current policy leaves logical alternatives. Investigate a separating observation or explicitly choose a risk-based answer contract; preserve the original exact question.')
        path=workspace/'probability-result.json';graph.write_json(path,value)
        self._checked[str(path.resolve())]=json.loads(json.dumps(value))
        return self.result(value,path)

    def validate(self,view,op,result):
        require(op in self.snapshot(view.graph).operations,'Unbound probability operation')
        evs=[n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence'];require(len(evs)==1,'Missing evidence')
        path=(self.run/evs[0]['artifact']['path']).resolve();require(path.is_relative_to(self.run) and path.is_file(),'Invalid evidence path')
        value=json.loads(path.read_text());require(self._checked.get(str(path))==value,'No matching fresh proof execution')
        exported=compile_policy(**self.request(view.graph));folder=path.parent
        require(json.loads((folder/'model.json').read_text())==exported and sha(folder/'model.json')==value['model_sha256'],'Changed model export')
        require((folder/'Certificate.lean').read_text()==lean_source(exported) and sha(folder/'Certificate.lean')==value['proof']['source_sha256'],'Changed proof source')
        require(sha(folder/'lean.log')==value['proof']['log_sha256'],'Changed checker log')
        require(result==self.result(value,path),'Unsupported graph effect')

    def registry(self):
        r=Registry();r.register('probability',Handler((('thinker-establish-answer','establish'),),self.execute,self.validate));return r
