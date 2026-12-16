"""Expose existing models/checkers to the shared kernel, without choosing work.

Legacy policy entrypoints are deliberately never called. Their domain state,
canonical evidence builders and validators remain useful skill implementations.
"""
import copy
from dataclasses import asdict
import json

from .research import OUTCOMES, Fact, Literal, Operation, Study, Handler, Registry, require, digest
from .obligations import Knowledge, ObligationExecutor, ObligationReviewer
from .question_growth import GrowthPolicy, trigger_for, read_artifact, ORDER_METHOD
from .obstruction_selection import ObstructionPolicy, ObstructionExecutor, CRITERIA

class ObligationAdapter:
    def __init__(self, run, methods, catalog='obligations', growth=False, check_limit=None):
        self.run=run.resolve();self.root=catalog;self.methods=dict(methods)
        self.growth=GrowthPolicy(catalog,run,check_limit=check_limit) if growth else None
        if growth:self.methods['finite-order-v1']=ORDER_METHOD

    def knowledge(self,g):
        return self.growth.state(g) if self.growth else (Knowledge(g,self.root),False)

    def snapshot(self,g):
        root=Knowledge(g,self.root);k,expanded=self.knowledge(g)
        facts=[];ops=[]
        for ident in k.questions:
            n=k.nodes[ident]
            facts.append(Fact(ident,dict(context=k.context,predicate=n.get('predicate'),statement=n['content']),
                tuple(sorted(k.supports.get(ident,{}).get('established',[]))),
                tuple(sorted(k.supports.get(ident,{}).get('refuted',[])))))
        for kind,entries in [('derive',k.rules),('check',k.procedures)]:
            for entry in entries.values():
                claim=entry['conclusion'] if kind=='derive' else entry['claim']
                requirements=entry['premises'] if kind=='derive' else entry['requires']
                premises={p:k.proof(p) for p in requirements if k.status(p)=='established'}
                native=dict(catalog=k.catalog_id,catalog_hash=k.hash,kind=kind,ref=entry['id'],claim=claim,
                    premises=premises,cost=0 if kind=='derive' else entry['cost'])
                ops.append(Operation(kind+':'+entry['id'],kind.title()+' '+claim+' using '+entry['id'],
                    'thinker-insight' if kind=='derive' else 'thinker-justification',
                    'derive' if kind=='derive' else 'attempt_proof',(k.questions[claim],),
                    'obligation-evidence',dict(native=native),tuple(Literal(p) for p in requirements),
                    (claim,),(),kind,native['cost'],'Resolve the exact scoped obligation '+claim+'.',
                    'Validate the exact procedure evidence or every joint inference premise.',OUTCOMES))
        if self.growth:
            markers=[n for n in g['nodes'] if n.get('question_growth',{}).get('root')==self.root]
            facts.append(Fact('expansion-done',dict(context=root.context,root=self.root,meaning='One template-expansion episode recorded.'),
                tuple(n['id'] for n in markers),(),True))
            basis=None if expanded else trigger_for(root,self.run)
            if basis:
                ops.append(Operation('explore:'+digest(basis)[:16],
                    'Open a target-relevant question from the checked failed premise',
                    'thinker-question-explore','open_from_insight',(basis['trigger_support'],),
                    'question-expansion',dict(basis=basis),
                    (Literal(basis['old_claim'],False),Literal(basis['known_claim'])),
                    ('expansion-done',),(k.target,),'expand',1,
                    'Assess declared relation templates and expose an unproved alternative route.',
                    'Retain the witness, alternatives, exact goal, original refutation and open-at-creation status.',OUTCOMES))
        return Study('obligations:'+root.hash,k.criteria,((Literal(k.target),),),tuple(facts),tuple(ops))

    def registry(self):
        r=Registry()
        r.register('obligation-evidence',Handler((('thinker-insight','derive'),('thinker-justification','attempt_proof')),
                   self.execute_obligation,self.validate_obligation))
        if self.growth:r.register('question-expansion',Handler((('thinker-question-explore','open_from_insight'),),
                   self.execute_expansion,self.validate_expansion))
        return r

    def execute_obligation(self,view,op,skill,workspace):
        native=op.inputs['native']
        return ObligationExecutor(native['catalog'],self.methods).execute(view,{'obligation_action':native},skill,workspace)

    def validate_obligation(self,view,op,result):
        native=op.inputs['native'];k=Knowledge(view.graph,native['catalog'])
        # Evidence-only validation; the legacy reviewer/planner's decision is NOT used.
        ObligationReviewer(k.catalog_id,self.methods,self.run)._check_result(
            k,{'obligation_action':native},result,'justification',view.graph)

    def execute_expansion(self,view,op,skill,workspace):
        root=Knowledge(view.graph,self.root);basis=op.inputs['basis'];path=workspace/'question-growth.json'
        path.write_text(json.dumps(self.growth.record(root,basis),indent=2,sort_keys=True)+'\n')
        return self.growth.result(view.graph,basis,path)

    def validate_expansion(self,view,op,result):
        evidence=[n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence']
        require(len(evidence)==1,'Missing expansion evidence')
        data,path=read_artifact(self.run,evidence[0]);root=Knowledge(view.graph,self.root)
        require(data==self.growth.record(root,op.inputs['basis']),'Changed expansion basis')
        require(result==self.growth.result(view.graph,op.inputs['basis'],path),'Unsupported expansion effects')


class SensorAdapter:
    def __init__(self,run):self.domain=ObstructionPolicy(run)

    def snapshot(self,g):
        c,screened,attempts=self.domain.state(g);nodes={n['id']:n for n in g['nodes']}
        facts=[];ops=[];routes=[]
        facts.append(Fact('screened',dict(study=digest(c),meaning='Preservation and class hypotheses inspected.'),
                          ('screening',) if screened else (),(),True))
        allclaims=['screened']
        for item in c['candidates']:
            ident=item['id'];claims=[]
            for property in ('tracking','noise','delay'):
                qid='Q-'+ident+'-'+property;q=nodes[qid];claims.append(qid);allclaims.append(qid)
                facts.append(Fact(qid,dict(context=q['context'],meaning=q['meaning'],model=item['model']),
                    tuple(q['answer_ids']) if q['answer_status']=='answered_yes' else (),
                    tuple(q['answer_ids']) if q['answer_status']=='answered_no' else ()))
            routes.append(tuple(Literal(x) for x in claims))
            ops.append(Operation('check:'+ident,'Check the exact noise obligation of '+ident,
                'thinker-insight','experiment',(claims[1],),'sensor-evidence',
                dict(kind='check',candidate=ident,catalog_hash=digest(c)),
                (Literal('screened'),Literal(claims[0]),Literal(claims[2])),(claims[1],),(),'check',item['cost'],
                'Resolve noise for this candidate while retaining the other required properties.',
                'Complete four-outcome rational calculation; a prefix is inconclusive.',OUTCOMES))
        ops.append(Operation('screen','Inspect class hypotheses and preservation obligations',
            'thinker-assumptions','inspect_preservation',('study',),'sensor-evidence',
            dict(kind='screen',catalog_hash=digest(c)),(),tuple(allclaims),(),'derive',0,
            'Establish cheap conditions and identify a proved obstruction without previewing eligible noise outcomes.',
            'Recompute all obstruction premises and preserve the unchanged composite goal.',OUTCOMES))
        return Study('sensors:'+digest(c),CRITERIA,tuple(routes),tuple(facts),tuple(ops))

    def registry(self):
        r=Registry();r.register('sensor-evidence',Handler((('thinker-insight','experiment'),
            ('thinker-assumptions','inspect_preservation')),self.execute,self.validate));return r

    def execute(self,view,op,skill,workspace):
        return ObstructionExecutor(self.domain).execute(view,dict(selection_action=op.inputs),skill,workspace)

    def validate(self,view,op,result):
        c,_,_=self.domain.state(view.graph)
        evidence=[n for n in result.delta.get('add_nodes',[]) if n['kind']=='evidence']
        require(len(evidence)==1,'Missing sensor evidence')
        record,path=self.domain.artifact(evidence[0])
        if op.inputs['kind']=='screen':
            require(record==self.domain.screen_record(c),'Changed screening record')
            wanted=self.domain.screen_result(c,path)
        else:
            ident=op.inputs['candidate'];item=next(x for x in c['candidates'] if x['id']==ident)
            require(record['candidate']==ident and record['catalog_hash']==digest(c)
                    and record['model_hash']==digest(item['model']),'Wrong measurement binding')
            wanted=self.domain.check_result(c,item,path,record['measurement'])
        require(result==wanted,'Changed sensor effects or conclusion')
