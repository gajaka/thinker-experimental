"""Execute a committed contingent research policy through the shared engine.

The observation service is an external callback. Planning receives only the
declared problem and accepted history. The callbacks remain trusted Python,
not a sandbox or a proof of noninterference.
"""
import json
from fractions import Fraction
from pathlib import Path

from .contracts import Result
from .paper_analysis import sha
from .research import Fact, Literal, Operation, Study, Handler, Registry, digest, require
from .sequence_value import validate, evaluate, myopic_policy, score, follow, update
from .store import graph
from .workspace import runtime_manifest

CRITERIA = 'Execute the admitted observation policy and retain its conditional decision, residual uncertainty and next-research implications.'
OUTCOMES = dict(progress='Retain the scoped result and justified next operation.',
                inconclusive='Retain the unresolved modeling obligation.',tool_failure='Retain failure without scientific support.')


def seed(run, problem, policy_mode='two_step'):
    validate(problem); require(policy_mode in ('two_step','myopic'),'Unknown policy mode')
    run=Path(run).resolve();require(not run.exists() or not any(run.iterdir()),'Use a fresh run directory')
    g=graph.init(run,CRITERIA,problem['question'],max_steps=8)
    path=run/'artifacts/sequence-input.json'
    request=dict(problem=problem,policy_mode=policy_mode)
    graph.write_json(path,request);graph.write_json(run/'artifacts/runtime.json',runtime_manifest())
    common=dict(context='C0',origin='Declared research model')
    ev=dict(common,id='sequence-input-evidence',kind='evidence',title='Research purpose and finite model',
        content='Explicit assumptions and policy class, not learned probabilities.',evidence_kind='source',
        locator=str(path.relative_to(run)),artifact=dict(path=str(path.relative_to(run)),sha256=sha(path)))
    source=dict(common,id='sequence-input',kind='construction',title='Research question and observation contracts',
        content=problem['research']['goal'],request=request,evidence_ids=[ev['id']],
        runtime_sha256=sha(run/'artifacts/runtime.json'))
    questions=[graph.question('Q-target',problem['research']['target_question'],purpose=problem['research']['goal'])]
    for q,purpose in problem['research']['purposes'].items():
        question=graph.question('Q-'+q,purpose,purpose='Clarify whether this observation can advance the target inquiry.')
        question.update(work_status='deferred',interest=dict(level='unknown',reason='Candidate research direction; its conditional value has not yet been computed.',revisit_when='A justified plan or observation makes this direction relevant.'))
        questions.append(question)
    action=dict(id='retain-sequence-input',action='Retain the research goal and available inquiries',skill='thinker-insight',
        operation='construct',targets=['Q0'],expected_gain='Bind proposed observations to research purpose.',cost='Host input preparation',
        reason='The goal, probabilities, costs and candidate investigations are supplied explicitly.',evidence_plan='Version inputs before planning.')
    packet=graph.packet_template(g)
    packet.update(decision=dict(candidates=[action],selected=action['id'],reason=action['reason']),
        reviews={s:{r:dict(decision='admit',note='Authored finite research contract; terminal decisions will retain uncertainty.') for r in graph.RIDERS} for s in ('before','after')},
        execution=dict(outcome='progress',summary='Retained the goal, subquestions and method assumptions.',evidence_ids=[ev['id']],skill_use=graph.skill_receipt(g,'thinker-insight','construct')),
        add_nodes=[ev,source,*questions],
        update_questions=[dict(id='Q0',reason='Retain candidate directions without requiring every direction to be used.',changes=dict(
            composition=dict(mode='custom',children=[q['id'] for q in questions],rule='Investigate the selected policy branches; the target answer retains its residual uncertainty.'),
            interest=dict(level='high',reason='This inquiry serves the declared research goal.',revisit_when='Evidence changes the available models or research objective.')))])
    graph.apply(run,packet);return run


class SequenceAdapter:
    def __init__(self,run,observe=None,verify_observation=None):
        self.run=Path(run).resolve();self.observe=observe;self.verify_observation=verify_observation;self._computed=None

    def request(self,g):
        nodes={n['id']:n for n in g['nodes']};source=nodes['sequence-input']
        path=self.run/'artifacts/sequence-input.json';request=json.loads(path.read_text())
        require(sha(path)==nodes['sequence-input-evidence']['artifact']['sha256'] and request==source['request'],'Changed sequence input')
        runtime=self.run/'artifacts/runtime.json'
        require(sha(runtime)==source['runtime_sha256'] and json.loads(runtime.read_text())==runtime_manifest(),'Runtime changed; start a new versioned run')
        return request

    def state(self,g):
        request=self.request(g);tagged=[n for n in g['nodes'] if 'sequence_record' in n]
        records={n['sequence_record']['slot']:n for n in tagged}
        require(len(records)==len(tagged) and set(records)<={'plan','obs0','obs1','decision'},'Duplicate or unknown research result slot')
        require('obs1' not in records or 'obs0' in records,'Observation history is not a prefix')
        history=[]
        for i in range(2):
            if 'obs'+str(i) in records:history.append(records['obs'+str(i)]['sequence_record']['value']['observation'])
        require(len(history)==len([k for k in records if k.startswith('obs')]),'Invalid observation ordering')
        node,state=None,None
        if 'plan' in records:
            policy=records['plan']['sequence_record']['value']['selected_policy']
            node,state=follow(request['problem'],policy,history)
        return request,records,history,node,state

    def plan(self,request):
        if self._computed is None:
            p=request['problem'];opt=evaluate(p)
            if opt['status']!='computed':self._computed=opt
            else:
                policy=opt['optimal_policies'][0]['policy'] if request['policy_mode']=='two_step' else myopic_policy(p)
                self._computed=dict(optimum=opt,selected_policy=policy,selected_score=score(p,policy),
                    mode=request['policy_mode'],status='computed',
                    interpretation='Conditional value is one component of research relevance; the purpose and evidence remain explicit.')
        return self._computed

    def snapshot(self,g):
        request,records,history,node,state=self.state(g);identity=digest(request)
        facts=tuple(Fact(k,dict(input=identity,meaning=meaning), (records[k]['id'],) if k in records else ())
            for k,meaning in [('plan','A bounded common policy is justified under the declared models.'),
                ('obs0','The first admitted observation and its model-conditional interpretation are recorded.'),
                ('obs1','The second admitted observation and its model-conditional interpretation are recorded.'),
                ('decision','A terminal policy decision is recorded with residual uncertainty and research scope.')])
        ops=[]
        if 'plan' not in records:
            kind,slot,skill,operation,target='plan','plan','thinker-evaluate-step','plan_sequence','Q0'
            prerequisites=()
        elif 'decision' not in records:
            prerequisites=(Literal('plan'),)+tuple(Literal('obs'+str(i)) for i in range(len(history)))
            if node['kind']=='observe':
                kind,slot,skill,operation,target='observe','obs'+str(len(history)),'thinker-insight','experiment','Q-'+node['experiment']
            else:kind,slot,skill,operation,target='decide','decision','thinker-decide-under-uncertainty','recommend','Q-target'
        else:return Study('sequence:'+identity,CRITERIA,((Literal('decision'),),),facts,())
        ops.append(Operation(kind+':'+slot,{'plan':'Plan a contingent research sequence','observe':'Execute the next justified observation','decide':'Record the conditional answer and remaining uncertainty'}[kind],
            skill,operation,(target,),'sequence',dict(kind=kind,slot=slot,history=history,input_sha256=identity),
            prerequisites,(slot,),('decision',) if slot!='decision' else (), 'check' if kind=='observe' else 'derive',1,
            'Record what the result changes and which research direction it supports.',
            'Bind the input, committed policy, observed receipt and exact model conditioning; preserve the target meaning.',OUTCOMES))
        return Study('sequence:'+identity,CRITERIA,((Literal('decision'),),),facts,tuple(ops))

    def value(self,g,op,receipt=None):
        request,records,history,node,state=self.state(g);p=request['problem'];kind=op.inputs['kind']
        if kind=='plan':return self.plan(request)
        if kind=='observe':
            payload=dict(input_sha256=digest(request),experiment=node['experiment'],history=history)
            require(isinstance(receipt,dict) and set(receipt)=={'request_sha256','experiment','outcome','origin'},'Invalid observation receipt')
            require(receipt['request_sha256']==digest(payload) and receipt['experiment']==node['experiment'],'Unbound observation receipt')
            require(self.verify_observation is not None,'No observation verifier registered')
            self.verify_observation(payload,receipt)
            observation=dict(experiment=receipt['experiment'],outcome=receipt['outcome'])
            nxt,updated=follow(p,records['plan']['sequence_record']['value']['selected_policy'],history+[observation])
            return dict(observation=observation,receipt=receipt,state=updated,next=nxt,
                research_effect=dict(purpose=p['research']['purposes'][node['experiment']],
                    changed='An observation selects a justified continuation of the common research policy.',
                    next_direction=p['research']['purposes'][nxt['experiment']] if nxt['kind']=='observe' else 'Record a conditional answer and its unresolved uncertainty.',
                    retained_models=list(updated['retained']),excluded_models=updated['excluded']))
        require(node['kind']=='answer','Policy has not reached an answer')
        risks={m:str(sum(Fraction(prob)*Fraction(p['loss'][node['answer']][w])
            for w,prob in model['posterior'].items())) for m,model in state['retained'].items()}
        return dict(answer=node['answer'],history=history,state=state,conditional_loss_by_model=risks,
            research_effect='This episode provides a conditional decision. The broader research question retains its model and reliability obligations.',
            scope='An executed policy decision is not proof that the selected answer is true.')

    def result(self,op,value,path):
        relative=str(path.resolve().relative_to(self.run));slot=op.inputs['slot'];kind=op.inputs['kind'];ident='sequence-'+slot
        ev=dict(id=ident+'-evidence',kind='evidence',context='C0',origin='Executed research procedure',title='Evidence for '+slot,
            content='Exact input, policy and result binding.',evidence_kind='experiment' if kind=='observe' else 'derivation',
            locator=relative,artifact=dict(path=relative,sha256=sha(path)))
        if value.get('status')=='incomplete':return Result('inconclusive',value['reason'],dict(add_nodes=[ev]),[ev['id']])
        claim=dict(id=ident,kind='claim',context='C0',origin='Executed bounded research workflow',title='Research result: '+slot,
            content=json.dumps(value,sort_keys=True),status='derived',evidence_ids=[ev['id']],sequence_record=dict(slot=slot,value=value))
        premises=['sequence-input']+(['sequence-plan'] if kind!='plan' else [])+['sequence-obs'+str(i) for i in range(len(op.inputs['history']))]
        inf=dict(id=ident+'-inference',premise_mode='all',premises=premises,conclusions=[ident],evidence_ids=[ev['id']],
            rule='Apply the explicit model and policy to the checked observation receipt; retain conditional scope.')
        nodes=[ev,claim];inferences=[inf];relations=[];updates=[]
        nxt=value['selected_policy'] if kind=='plan' else value.get('next')
        if kind=='observe':
            insight=dict(id=ident+'-insight',kind='insight',context='C0',origin='Observation consequence',
                title='What this observation changes',content=json.dumps(value['research_effect'],sort_keys=True),status='derived',evidence_ids=[ev['id']])
            nodes.append(insight);inferences.append(dict(id=ident+'-insight-rule',premise_mode='all',premises=[ident],conclusions=[insight['id']],evidence_ids=[ev['id']],rule='Describe the selected continuation and retained model uncertainty without turning likelihood into truth.'))
            updates.append(dict(id=op.targets[0],reason='Recorded the observation and its limited interpretation.',changes=dict(answer_status='answered_conditionally',answer_ids=[ident])))
        if nxt and nxt['kind']=='observe':
            target='Q-'+nxt['experiment']
            updates.append(dict(id=target,reason='The accepted policy makes this inquiry the next research direction.',changes=dict(work_status='active',interest=dict(level='high',reason='This branch contributes to the declared two-step decision objective.',revisit_when='The policy assumptions or evidence change.'))))
            relations.append(dict(id=ident+'-next',source=ident+'-insight' if kind=='observe' else ident,type='motivates',target=target,reason='This conditional result selects the next inquiry; it does not establish its answer.'))
        if kind=='decide':
            updates.extend([dict(id='Q0',reason='The planned episode is complete within its declared scope.',changes=dict(answer_status='answered_conditionally',answer_ids=[ident])),
                dict(id='Q-target',reason='A conditional answer is available, with residual error and modeling obligations.',changes=dict(answer_status='partial',answer_ids=[ident]))])
        return Result('progress','Retained '+slot+' with research purpose and evidence.',dict(add_nodes=nodes,add_inferences=inferences,add_relations=relations,update_questions=updates),[ev['id']])

    def execute(self,view,op,skill,workspace):
        receipt=None
        if op.inputs['kind']=='observe':
            request,_,history,node,_=self.state(view.graph)
            require(self.observe is not None,'No observation executor registered')
            receipt=self.observe(dict(input_sha256=digest(request),experiment=node['experiment'],history=history))
        value=self.value(view.graph,op,receipt);path=workspace/'sequence-result.json';graph.write_json(path,value)
        return self.result(op,value,path)

    def validate(self,view,op,result):
        require(op in self.snapshot(view.graph).operations,'Unbound sequence operation')
        evs=[n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence'];require(len(evs)==1,'Missing evidence')
        path=(self.run/evs[0]['artifact']['path']).resolve();require(path.is_relative_to(self.run) and path.is_file(),'Invalid evidence path')
        recorded=json.loads(path.read_text());value=self.value(view.graph,op,recorded.get('receipt'))
        require(recorded==value and result==self.result(op,value,path),'Changed observation, policy or graph result')

    def registry(self):
        r=Registry();r.register('sequence',Handler((('thinker-evaluate-step','plan_sequence'),('thinker-insight','experiment'),('thinker-decide-under-uncertainty','recommend')),self.execute,self.validate));return r
