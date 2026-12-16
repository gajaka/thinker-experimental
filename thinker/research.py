"""Domain-independent research selection and admission over explicit contracts.

Adapters expose facts and operations; registered handlers execute and validate
domain evidence. They cannot select the next action or decide completion here.
This kernel implements a declared heuristic, not general scientific judgment.
"""
import copy
from dataclasses import asdict, dataclass, field
import hashlib
import json

from .contracts import Plan, Result, Review, Stop


OUTCOMES=dict(progress='Retain scoped support or newly opened obligations; recompute the frontier.',
              negative_result='Retain the validated refutation; block only routes needing the refuted literal.',
              inconclusive='Keep the question open and retain the attempted contract.',
              tool_failure='Retain the diagnostic without a scientific judgment.')


def require(ok, message):
    if not ok: raise ValueError(message)


def digest(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()


@dataclass(frozen=True)
class Literal:
    fact: str
    positive: bool = True


@dataclass(frozen=True)
class Fact:
    id: str
    meaning: dict
    positive: tuple = ()
    negative: tuple = ()
    control: bool = False

    @property
    def status(self):
        return 'conflict' if self.positive and self.negative else 'established' if self.positive else 'refuted' if self.negative else 'open'

    def supports(self, positive=True):
        return self.positive if positive else self.negative


@dataclass(frozen=True)
class Operation:
    id: str
    title: str
    skill: str
    operation: str
    targets: tuple
    handler: str
    inputs: dict
    requires: tuple
    resolves: tuple
    contributes: tuple
    kind: str                 # derive, expand, check
    cost: int
    expected_insight: str
    evidence_contract: str
    outcomes: dict


@dataclass(frozen=True)
class Study:
    identity: str
    criteria: str
    goal: tuple               # OR of routes, each an AND of explicit literals
    facts: tuple
    operations: tuple


@dataclass(frozen=True)
class Handler:
    skills: tuple             # allowed (skill, operation) pairs
    execute: object           # (view, Operation, loaded Skill, workspace) -> Result
    validate: object          # (view, Operation, Result) -> None or raises


class Registry:
    def __init__(self): self.handlers={}

    def register(self, name, handler):
        require(name not in self.handlers and isinstance(handler,Handler),'Duplicate or invalid handler')
        require(handler.skills and callable(handler.execute) and callable(handler.validate),'Incomplete handler')
        self.handlers[name]=handler

    def available(self, op):
        return op.handler in self.handlers and (op.skill,op.operation) in self.handlers[op.handler].skills


def validate_study(study, graph):
    require(isinstance(study,Study) and study.identity and study.criteria,'Missing study identity or criteria')
    facts={f.id:f for f in study.facts};nodes={n['id']:n for n in graph['nodes']}
    require(len(facts)==len(study.facts),'Duplicate fact identity')
    require(study.goal and all(route for route in study.goal),'Empty goal or vacuous completion route')
    def literal(lit):
        require(isinstance(lit,Literal) and type(lit.positive) is bool and lit.fact in facts,'Unbound literal')
    for route in study.goal:
        for lit in route:literal(lit)
        require(not any(facts[l.fact].control for l in route),'Control receipts cannot complete a scientific goal')
        require(len(set(route))==len(route),'Duplicate goal literal')
        require(not any(Literal(l.fact,not l.positive) in route for l in route),'Contradictory goal route')
    for f in study.facts:
        require(f.id and isinstance(f.meaning,dict) and f.meaning,'Missing exact fact meaning')
        for support in f.positive+f.negative:
            require(support in nodes,'Unknown support')
            n=nodes[support]
            allowed={'claim','insight','invariant','counterexample'}|({'construction'} if f.control else set())
            require(n['kind'] in allowed and n.get('evidence_ids'),'Unsupported judgment')
            if n['kind']!='construction': require(n.get('status') in {'observed','derived','formal_record'},'Unestablished support')
    ids=set()
    skills={s['name']:s for s in graph['skills']}
    for op in study.operations:
        require(isinstance(op,Operation) and op.id and op.id not in ids,'Duplicate/invalid operation');ids.add(op.id)
        require(op.kind in {'derive','expand','check'} and type(op.cost) is int and op.cost>=0,'Invalid operation kind/cost')
        require(op.skill in skills and op.operation in skills[op.skill]['operations'],'Unregistered skill operation')
        allowed=skills[op.skill]['operations'][op.operation]['targets']
        require(op.targets and all(t in nodes and nodes[t]['kind'] in allowed for t in op.targets),'Invalid skill targets')
        require(op.handler and isinstance(op.inputs,dict),'Missing executable handler/input contract')
        require(op.resolves or op.contributes,'Operation has no declared research purpose')
        require(set(op.resolves+op.contributes)<=set(facts),'Unknown effect or relevance target')
        for lit in op.requires:literal(lit)
        require(len(set(op.requires))==len(op.requires),'Duplicate precondition')
        require(not any(Literal(l.fact,not l.positive) in op.requires for l in op.requires),'Contradictory preconditions')
        require(op.expected_insight and op.evidence_contract and op.outcomes,'Missing insight/evidence/outcome contract')
        require(set(op.outcomes)<={'progress','negative_result','inconclusive','tool_failure'},'Unknown outcome')
    return facts


def preview(graph, delta):
    """Private projection for semantic checks; never writes an accepted journal."""
    require(set(delta)<={'add_contexts','add_nodes','add_relations','add_inferences','update_questions'},'Unexpected graph mutation')
    g=copy.deepcopy(graph)
    for field in ('contexts','nodes','relations','inferences'):g[field].extend(copy.deepcopy(delta.get('add_'+field,[])))
    require(len({n['id'] for n in g['nodes']})==len(g['nodes']),'Overwritten node')
    nodes={n['id']:n for n in g['nodes']};old={n['id']:n for n in graph['nodes']}
    changed=set()
    for update in delta.get('update_questions',[]):
        ident=update['id'];keys=set(update['changes'])
        require(ident in old and old[ident]['kind']=='question' and ident not in changed,'Invalid question update')
        require(keys<={'work_status','answer_status','answer_ids','interest','composition'},'Changed question meaning')
        changed.add(ident);nodes[ident].update(copy.deepcopy(update['changes']))
    return g


class ResearchPlanner:
    """One planner for every adapter. No domain names, predicates or formulas."""
    def __init__(self, adapter, registry):
        self.adapter,self.registry=adapter,registry

    def snapshot(self, graph):
        s=self.adapter.snapshot(graph)
        return s,validate_study(s,graph)

    @staticmethod
    def holds(lit, facts):
        f=facts[lit.fact]
        return f.status!='conflict' and bool(f.supports(lit.positive))

    def binding(self, study, op, facts):
        supports=[dict(fact=l.fact,positive=l.positive,supports=sorted(facts[l.fact].supports(l.positive))) for l in op.requires]
        # Unrelated graph additions do not license retrying an identical attempt.
        return json.loads(json.dumps(dict(study=study.identity,operation=asdict(op),premises=supports),allow_nan=False))

    def frontier(self, s, facts):
        needed={l.fact for route in s.goal if not any(self.holds(Literal(l.fact,not l.positive),facts) for l in route)
                for l in route if not self.holds(l,facts)}
        changed=True
        while changed:
            changed=False
            for op in s.operations:
                if not set(op.resolves+op.contributes)&needed:continue
                if any(self.holds(Literal(l.fact,not l.positive),facts) for l in op.requires):continue
                for lit in op.requires:
                    if not self.holds(lit,facts) and lit.fact not in needed:
                        needed.add(lit.fact);changed=True
        return needed

    def inspect(self, view):
        s,facts=self.snapshot(view.graph);needed=self.frontier(s,facts)
        attempted=set()
        for n in view.graph['nodes']:
            if 'research_step' not in n:continue
            r=n['research_step']
            if r['binding']['study']!=s.identity:continue
            require(r['key']==digest(r['binding']),'Corrupt shared attempt binding')
            attempted.add(r['key'])
        choices=[]
        for op in s.operations:
            key=digest(self.binding(s,op,facts));reasons=[]
            if not set(op.resolves+op.contributes)&needed:reasons.append('No unresolved target dependency needs this operation.')
            missing=[l.fact for l in op.requires if not self.holds(l,facts)]
            if missing:reasons.append('Required judgments are unavailable or contradicted: '+', '.join(missing)+'.')
            if key in attempted:reasons.append('This exact operation/input/premise binding was already attempted.')
            if not self.registry.available(op):reasons.append('No matching registered execution/evidence handler.')
            eligible=not reasons
            if eligible:reasons.append('Supported preconditions, an unresolved goal dependency, and an unattempted executable contract.')
            choices.append(dict(id=op.id,action=op.title,skill=op.skill,operation=op.operation,targets=list(op.targets),
                expected_gain=op.expected_insight,cost=str(op.cost)+' declared units',reason=' '.join(reasons),
                evidence_plan=op.evidence_contract,eligible=eligible,
                research_action=dict(snapshot=digest(asdict(s)),binding=self.binding(s,op,facts),key=key),
                possible_outcomes=copy.deepcopy(op.outcomes)))
        return s,facts,choices

    def decide(self, view):
        s,facts,choices=self.inspect(view)
        if any(f.get('stage')!='resume' for f in view.feedback):
            return Stop('blocked','A rejected proposal requires correction; the shared planner cannot bypass admission.')
        if any(f.status=='conflict' for f in facts.values()):
            return Stop('blocked','Conflicting supported judgments require investigation before completion.')
        for route in s.goal:
            if all(self.holds(l,facts) for l in route):
                if view.completion_criteria!=s.criteria:return Stop('partial','Evidence meets a scoped route, not the declared completion criterion.')
                supports=sorted({p for l in route for p in facts[l.fact].supports(l.positive)})
                return Stop('complete',s.criteria,supports)
        available=[c for c in choices if c['eligible']]
        if not available:
            if all(any(self.holds(Literal(l.fact,not l.positive),facts) for l in route) for route in s.goal):
                return Stop('partial','Every supplied goal route has a supported contradictory literal. '
                            'The requested positive goal is not established; the refutations remain available.')
            return Stop('partial','No admissible unattempted operation serves the remaining goal routes. '
                        'Unresolved questions remain unresolved; this is not global impossibility.')
        ops={op.id:op for op in s.operations}
        rank={'derive':0,'expand':1,'check':2}
        selected=min(available,key=lambda c:(rank[ops[c['id']].kind],ops[c['id']].cost,c['id']))
        return Plan(sorted(choices,key=lambda c:c['id']),selected['id'],
            'Apply supported deductions first, then explicit expansion, then checks; within each class use declared cost and ID. '
            'Eligibility is recomputed from current evidence. This heuristic does not predict success or optimal research value.')

    def operation(self, view, action):
        s,facts,_=self.inspect(view)
        op=next(o for o in s.operations if o.id==action['id'])
        require(action['research_action']==dict(snapshot=digest(asdict(s)),binding=self.binding(s,op,facts),
                    key=digest(self.binding(s,op,facts))),'Stale operation contract')
        require(self.registry.available(op),'Handler unavailable')
        require(all(self.holds(l,facts) for l in op.requires),'Unmet execution precondition')
        return s,facts,op

    def wrap(self, view, action, result):
        s,before,op=self.operation(view,action)
        require(isinstance(result,Result) and result.outcome in op.outcomes,'Undeclared execution outcome')
        after_graph=preview(view.graph,result.delta)
        successor,after=self.snapshot(after_graph)
        from .method_contract import check_effects
        changes,newfacts=check_effects(s,successor,op,result.outcome)
        binding=action['research_action']['binding'];key=digest(binding)
        record=dict(binding=binding,key=key,snapshot=action['research_action']['snapshot'],outcome=result.outcome,
                    changed_facts=changes,opened_facts=sorted(newfacts))
        # Receipt is a control record, not a theorem or a new scientific premise.
        context=next(n['context'] for n in view.graph['nodes'] if n['id']==op.targets[0])
        marker=dict(id='RS-'+key[:24],kind='construction',context=context,origin='Shared research kernel',
            title='Research operation recorded: '+op.id,
            content='Exact preconditions, expected outcomes and actual effects retained; this record is not itself a proof.',
            evidence_ids=list(result.evidence_ids),research_step=record)
        delta=copy.deepcopy(result.delta);delta.setdefault('add_nodes',[]).append(marker)
        return Result(result.outcome,result.summary,delta,list(result.evidence_ids))


class ResearchExecutor:
    def __init__(self, planner):self.planner=planner

    def execute(self, view, action, skill, workspace):
        _,_,op=self.planner.operation(view,action)
        try:result=self.planner.registry.handlers[op.handler].execute(view,op,skill,workspace)
        except Exception as exc:result=Result('tool_failure',type(exc).__name__+': '+str(exc))
        return self.planner.wrap(view,action,result)

    def revise(self, view, action, skill, result, feedback, workspace):return result


class ResearchReviewer:
    def __init__(self, planner):self.planner=planner

    def assess(self, rider, instructions, context):
        try:
            require(rider in {'question','assumptions','insight','justification'},'Unknown Rider')
            planned=self.planner.decide(context.view)
            require(context.proposal==asdict(planned),'Changed plan, applicability, selection or completion claim')
            if context.stage=='completion':
                require(isinstance(planned,Stop) and planned.status=='complete','Unsupported completion')
            else:
                require(isinstance(planned,Plan),'No executable plan')
                action=next(a for a in planned.candidates if a['id']==planned.selected)
                _,_,op=self.planner.operation(context.view,action)
                require(context.skill is not None and (context.skill.name,context.skill.operation)==(op.skill,op.operation),'Wrong loaded skill')
                if context.stage=='after':
                    require(isinstance(context.result,Result),'Missing result')
                    delta=copy.deepcopy(context.result.delta)
                    markers=[n for n in delta.get('add_nodes',[]) if 'research_step' in n]
                    require(len(markers)==1,'Missing or extra shared operation receipt')
                    delta['add_nodes']=[n for n in delta['add_nodes'] if 'research_step' not in n]
                    if not delta['add_nodes']:del delta['add_nodes']
                    raw=Result(context.result.outcome,context.result.summary,delta,list(context.result.evidence_ids))
                    if not(raw.outcome=='tool_failure' and not raw.delta and not raw.evidence_ids):
                        self.planner.registry.handlers[op.handler].validate(context.view,op,raw)
                    require(context.result==self.planner.wrap(context.view,action,raw),'Altered receipt or undeclared graph effect')
                else:require(context.stage=='before','Unknown review stage')
            notes=dict(question='The exact goal routes and fact meanings persist; completion needs every literal of one route.',
                assumptions='Preconditions require supported judgments of the requested polarity; conflict and absence never count as support.',
                insight='All declared alternatives retain reasons; only relevant, unattempted executable operations compete under the common policy.',
                justification='The registered domain validator checks evidence; the kernel checks effect scope, history, exact bindings and unresolved outcomes.')
            return Review('admit',notes[rider])
        except (KeyError,ValueError,TypeError,OSError,StopIteration) as exc:return Review('revise',str(exc))
