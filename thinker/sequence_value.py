"""Exact common policy trees for at most two observations under fixed models.

The unknown model is fixed for the entire trajectory. Optimization is ex ante:
branchwise minimax reoptimization is deliberately NOT substituted for evaluation
of a complete common policy. No prior over models or learned reliability is used.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import product
import json

from .research import digest, require
from .step_value import validate as validate_one, rational

POLICY_LIMIT = 20000


def validate(problem):
    require(isinstance(problem, dict), 'Problem must be an object')
    require(type(problem.get('version')) is int and problem['version'] == 2, 'Sequence input requires version 2')
    require(type(problem.get('horizon')) is int and problem['horizon'] in (1, 2), 'Sequence horizon must be 1 or 2')
    require(problem.get('observation_semantics') == 'independent_given_world_and_fixed_model',
            'Declare conditional independence and a fixed model along the trajectory')
    budget = rational(problem.get('budget')); require(budget >= 0, 'Budget must be nonnegative')
    base = {k:v for k,v in problem.items() if k not in ('budget','observation_semantics','research')}
    base.update(version=1, horizon=1)
    parsed = validate_one(base)
    research = problem.get('research')
    require(isinstance(research, dict) and set(research) == {'goal','target_question','purposes'}, 'Declare research goal, target question and experiment purposes')
    require(all(isinstance(research[k], str) and research[k].strip() for k in ('goal','target_question')), 'Missing research meaning')
    require(isinstance(research['purposes'], dict) and set(research['purposes']) == set(parsed[3])
            and all(isinstance(v,str) and v.strip() for v in research['purposes'].values()), 'Every observation needs an explicit research purpose')
    return (*parsed, budget)


def tree_record(tree):
    if tree[0] == 'answer': return dict(kind='answer', answer=tree[1])
    return dict(kind='observe', experiment=tree[1], branches={z:tree_record(child) for z,child in tree[2]})


def root_label(tree):
    return tree[0]+':'+tree[1]


def parse_policy(problem, record):
    """Validate every branch, including zero-probability branches."""
    _,answers,_,experiments,_,budget = validate(problem)
    def parse(node, remaining, funds, used):
        require(isinstance(node,dict), 'Policy node must be an object')
        if node.get('kind')=='answer':
            require(set(node)=={'kind','answer'} and node['answer'] in answers,'Invalid terminal answer')
            return ('answer',node['answer'])
        require(set(node)=={'kind','experiment','branches'} and node.get('kind')=='observe','Invalid observation node')
        q=node['experiment']
        require(remaining>0 and q in experiments and q not in used,'Invalid horizon, experiment or repeated experiment')
        spec=experiments[q]; require(spec['cost']<=funds,'Policy exceeds a path budget')
        require(isinstance(node['branches'],dict) and set(node['branches'])==set(spec['outcomes']),'Missing/extra policy branch')
        return ('observe',q,tuple((z,parse(node['branches'][z],remaining-1,funds-spec['cost'],used|{q})) for z in spec['outcomes']))
    return parse(record,problem['horizon'],budget,set())


def score(problem, policy):
    model=SequenceProblem(problem)
    require(model.models,'No models to score a policy')
    values=model.score(parse_policy(problem,policy))
    return dict(by_model={m:{**{k:str(v) for k,v in s.items()},'total':str(s['loss']+s['cost'])} for m,s in values.items()},
                risk=str(max(s['loss']+s['cost'] for s in values.values())))


def myopic_policy(problem):
    """Repeated one-observation planning, tested as a baseline, not robust DP."""
    require(bool(validate(problem)[4]), 'No models for a baseline policy')
    def build(history):
        state=update(problem,history)
        if not state['retained']:
            return dict(kind='answer',answer=sorted(problem['answers'])[0])
        sub=json.loads(json.dumps(problem)); used={h['experiment'] for h in history}
        sub['horizon']=1;sub['budget']=state['remaining_budget']
        sub['experiments']=[q for q in sub['experiments'] if q['id'] not in used]
        sub['research']['purposes']={q['id']:sub['research']['purposes'][q['id']] for q in sub['experiments']}
        sub['models']=[dict(id=m['id'],prior=state['retained'][m['id']]['posterior'],
            likelihood={q['id']:m['likelihood'][q['id']] for q in sub['experiments']})
            for m in sub['models'] if m['id'] in state['retained']]
        if len(history)==problem['horizon'] or not sub['experiments']:
            loss={a:max(sum(Fraction(m['prior'][w])*Fraction(sub['loss'][a][w]) for w in sub['worlds']) for m in sub['models']) for a in sub['answers']}
            return dict(kind='answer',answer=min(loss,key=lambda a:(loss[a],a)))
        choice=evaluate(sub)['optimal_policies'][0]['policy']
        if choice['kind']=='answer':return choice
        return dict(kind='observe',experiment=choice['experiment'],branches={z:build(history+[dict(experiment=choice['experiment'],outcome=z)]) for z in choice['branches']})
    return build([])


class SequenceProblem:
    def __init__(self, problem):
        self.problem = json.loads(json.dumps(problem))
        self.worlds, self.answers, self.loss, self.experiments, self.models, self.budget = validate(problem)
        self.horizon = problem['horizon']
        self.axes = tuple((m,w) for m in self.models for w in self.worlds)
        self._trees = lru_cache(None)(self._enumerate)
        self._vectors = lru_cache(None)(self._compute_vectors)
        self._count = lru_cache(None)(self._count_trees)

    def _count_trees(self, remaining, budget, used):
        count = len(self.answers)
        if remaining:
            for q,spec in self.experiments.items():
                if q not in used and spec['cost'] <= budget:
                    child = self._count(remaining-1, budget-spec['cost'], tuple(sorted((*used,q))))
                    count += child ** len(spec['outcomes'])
                    require(count <= POLICY_LIMIT, 'Exact policy-tree bound exceeded; no optimality claim')
        return count

    def _enumerate(self, remaining, budget, used):
        options = [('answer',a) for a in sorted(self.answers)]
        if remaining:
            for q,spec in sorted(self.experiments.items()):
                if q in used or spec['cost'] > budget: continue
                children = self._trees(remaining-1, budget-spec['cost'], tuple(sorted((*used,q))))
                for branch in product(children, repeat=len(spec['outcomes'])):
                    options.append(('observe',q,tuple(zip(spec['outcomes'],branch))))
        return tuple(options)

    def policies(self):
        self._count(self.horizon, self.budget, ())
        return self._trees(self.horizon, self.budget, ())

    def _compute_vectors(self, tree):
        if tree[0] == 'answer':
            return tuple((self.loss[tree[1]][w], Fraction(0)) for m,w in self.axes)
        q = tree[1]; child = {z:self._vectors(t) for z,t in tree[2]}
        return tuple((sum(self.models[m]['likelihood'][q][w][z]*child[z][i][0] for z in child),
                      self.experiments[q]['cost'] + sum(self.models[m]['likelihood'][q][w][z]*child[z][i][1] for z in child))
                     for i,(m,w) in enumerate(self.axes))

    def score(self, tree):
        vectors = dict(zip(self.axes,self._vectors(tree)))
        return {m:dict(loss=sum(model['prior'][w]*vectors[m,w][0] for w in self.worlds),
                       cost=sum(model['prior'][w]*vectors[m,w][1] for w in self.worlds))
                for m,model in self.models.items()}

    def optimize(self):
        if not self.models:
            return dict(status='incomplete',input_sha256=digest(self.problem),reason='No probabilistic models supplied; no sequence is recommended.')
        policies = self.policies(); rows = []; roots = {}
        for tree in policies:
            by_model = self.score(tree); worst = max(r['loss']+r['cost'] for r in by_model.values())
            rows.append((worst,tree,by_model))
            label = root_label(tree); roots[label] = min(roots.get(label,worst),worst)
        best = min(r[0] for r in rows); optimal = [r for r in rows if r[0]==best]
        # Display/execution representative only; all optima and root ties retained.
        optimal.sort(key=lambda r:json.dumps(tree_record(r[1]),sort_keys=True))
        baseline = min(r[0] for r in rows if r[1][0]=='answer')
        return dict(status='computed', input_sha256=digest(self.problem), horizon=self.horizon,
            budget=str(self.budget), policy_count=len(rows), stop_risk=str(baseline), risk=str(best), gain=str(baseline-best),
            optimal_roots=sorted(set(root_label(r[1]) for r in optimal)),
            root_risks={k:str(v) for k,v in sorted(roots.items())},
            optimal_policies=[dict(policy=tree_record(tree),by_model={m:{**{k:str(v) for k,v in s.items()},'total':str(s['loss']+s['cost'])} for m,s in by_model.items()}) for _,tree,by_model in optimal],
            policy_class='common deterministic trees; each experiment at most once; optional stop at every node',
            scope='Ex-ante finite-model guarantee for the whole committed policy. Not branchwise minimax optimality or universal interestingness.')


def evaluate(problem):
    return SequenceProblem(problem).optimize()


def update(problem, history):
    """Model-specific world posteriors and history likelihood, without model priors.

    A model is removed only when the recorded history has exactly zero
    probability in that model. Low probability is not falsification.
    """
    worlds,_,_,experiments,models,budget = validate(problem)
    require(isinstance(history,list) and len(history) <= problem['horizon'], 'History exceeds horizon')
    used = set(); spent = Fraction(0)
    for obs in history:
        require(isinstance(obs,dict) and set(obs)=={'experiment','outcome'}, 'Invalid observation record')
        q,z = obs['experiment'],obs['outcome']
        require(q in experiments and q not in used and z in experiments[q]['outcomes'], 'Unknown/repeated observation')
        used.add(q); spent += experiments[q]['cost']
    require(spent <= budget, 'History exceeds path budget')
    retained = {}; excluded = []
    for m,model in models.items():
        mass = {}
        for w in worlds:
            weight = model['prior'][w]
            for obs in history: weight *= model['likelihood'][obs['experiment']][w][obs['outcome']]
            mass[w] = weight
        likelihood = sum(mass.values())
        if likelihood:
            retained[m] = dict(history_probability=str(likelihood), posterior={w:str(v/likelihood) for w,v in mass.items()})
        else: excluded.append(m)
    return dict(status='consistent' if retained else 'model_mismatch',spent=str(spent),remaining_budget=str(budget-spent),
                retained=retained,excluded=excluded,
                scope='Per-model conditioning only; no inferred probability that a model is true.')


def follow(problem, policy, history):
    parse_policy(problem,policy)
    state = update(problem,history)
    require(state['status']=='consistent','Observed history contradicts every supplied model')
    node = policy
    for obs in history:
        require(node['kind']=='observe' and node['experiment']==obs['experiment'], 'History departs from the committed policy')
        node = node['branches'][obs['outcome']]
    return node,state
