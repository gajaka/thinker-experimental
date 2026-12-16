"""Independent exact oracle: enumerate outcome tapes and score whole policies.

No imports from the production sequence solver. This sums pre-sampled outcomes
for every experiment, including unused ones, under one fixed model per episode.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd
import json


def lcm(a,b):return a*b//gcd(a,b)


def policies(problem, depth=None, funds=None, used=()):
    depth=problem['horizon'] if depth is None else depth
    funds=F(problem['budget']) if funds is None else funds
    result=[dict(kind='answer',answer=a) for a in problem['answers']]
    if not depth:return result
    for q in problem['experiments']:
        if q['id'] in used or F(q['cost'])>funds:continue
        tails=policies(problem,depth-1,funds-F(q['cost']),used+(q['id'],))
        result.extend(dict(kind='observe',experiment=q['id'],branches=dict(zip(q['outcomes'],children)))
                      for children in product(tails,repeat=len(q['outcomes'])))
    return result


def traverse(policy,tape,costs):
    history=[];spent=0;node=policy
    while node['kind']=='observe':
        q=node['experiment'];spent+=costs[q]
        history.append(dict(experiment=q,outcome=tape[q]));node=node['branches'][tape[q]]
    return node['answer'],spent,history


class TapeOracle:
    def __init__(self,problem):
        self.problem=problem
        qids=[q['id'] for q in problem['experiments']]
        self.tapes=[dict(zip(qids,z)) for z in product(*(q['outcomes'] for q in problem['experiments']))]
        values=[F(q['cost']) for q in problem['experiments']]+[F(x) for row in problem['loss'].values() for x in row.values()]
        self.units=1
        for v in values:self.units=lcm(self.units,v.denominator)
        self.costs={q['id']:int(F(q['cost'])*self.units) for q in problem['experiments']}
        self.loss={a:{w:int(F(v)*self.units) for w,v in row.items()} for a,row in problem['loss'].items()}
        self.weights={};self.den={}
        for m in problem['models']:
            mass=[]
            for w in problem['worlds']:
                for tape in self.tapes:
                    p=F(m['prior'][w])
                    for q,z in tape.items():p*=F(m['likelihood'][q][w][z])
                    mass.append(p)
            assert sum(mass)==1
            den=1
            for v in mass:den=lcm(den,v.denominator)
            self.den[m['id']]=den
            self.weights[m['id']]=[int(v*den) for v in mass]

    def score(self,policy):
        traces=[traverse(policy,t,self.costs) for t in self.tapes]
        losses=[self.loss[a][w] for w in self.problem['worlds'] for a,c,h in traces]
        costs=[c for w in self.problem['worlds'] for a,c,h in traces]
        result={}
        for m,weights in self.weights.items():
            den=self.den[m]*self.units
            loss=F(sum(p*v for p,v in zip(weights,losses)),den)
            cost=F(sum(p*v for p,v in zip(weights,costs)),den)
            result[m]=dict(loss=str(loss),cost=str(cost),total=str(loss+cost))
        return result

    def solve(self):
        best=None;optimal=[];count=0
        for policy in policies(self.problem):
            count+=1;values=self.score(policy);risk=max(F(v['total']) for v in values.values())
            if best is None or risk<best:best,optimal=risk,[]
            if risk==best:optimal.append(policy)
        return dict(risk=str(best),policy_count=count,optimal_policies=optimal)

    def trajectories(self,policy):
        """Aggregate identical executed histories over unqueried tape entries."""
        result={};n=len(self.tapes)
        for m,weights in self.weights.items():
            for i,w in enumerate(self.problem['worlds']):
                for j,tape in enumerate(self.tapes):
                    weight=F(weights[i*n+j],self.den[m])
                    if not weight:continue
                    answer,spent,history=traverse(policy,tape,self.costs)
                    key=(m,w,json.dumps(history,sort_keys=True))
                    if key not in result:result[key]=dict(model=m,world=w,tape=tape,history=history,answer=answer,spent=str(F(spent,self.units)),mass=F(0))
                    result[key]['mass']+=weight
        return [{**v,'mass':str(v['mass'])} for v in result.values()]
