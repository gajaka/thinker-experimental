"""Independent finite-universe oracle: standard library only, no Thinker imports.

Assign outcomes to ALL experiments, weight each assignment given the world,
then execute the policy through that preassigned universe. Conditional path
counts recover transitions/beliefs; no compiler/posterior/Gaussian solver is used.
"""
from fractions import Fraction as F
from itertools import product


def history_key(history):
    return tuple((h['experiment'],h['outcome']) for h in history)


def encode(h): return [dict(experiment=a,outcome=z) for a,z in h]


def oracle(request):
    p,t = request['problem'],request['target']; qs = p['experiments']
    costs = {q['id']:F(q['cost']) for q in qs}
    tree = {}
    def paths(node,h):
        tree[h] = node
        if node['kind']=='observe':
            for z,child in node['branches'].items():paths(child,h+((node['experiment'],z),))
    paths(request['policy'],())
    support = {h:[[m['id'],w] for m in p['models'] for w in p['worlds']
                  if all(z in t['possible'][m['id']][a][w] for a,z in h)] for h in tree}
    resolved = {h:len({t['answer_by_world'][w] for _,w in pairs})==1 for h,pairs in support.items()}
    universes = {}
    for m in p['models']:
        records = []
        for w in p['worlds']:
            for zs in product(*(q['outcomes'] for q in qs)):
                weight = F(m['prior'][w]); assigned = dict(zip(costs,zs))
                for q,z in assigned.items():weight *= F(m['likelihood'][q][w][z])
                if not weight:continue
                h = (); trace = [h]; node = request['policy']
                while node['kind']=='observe':
                    a = node['experiment']; z = assigned[a]
                    h += ((a,z),);trace.append(h);node = node['branches'][z]
                records.append(dict(world=w,weight=weight,trace=trace))
        assert sum(r['weight'] for r in records)==1
        universes[m['id']] = records
    result = {}
    for m in p['models']:
        records = universes[m['id']]
        histories = [h for h in tree if any(h in r['trace'] for r in records)]
        rows = []
        for h in histories:
            denominator = sum(r['weight'] for r in records if h in r['trace'])
            edges = {k:F(0) for k in histories}
            for r in records:
                if h not in r['trace']:continue
                at = r['trace'].index(h); k = r['trace'][min(at+1,len(r['trace'])-1)]
                edges[k] += r['weight']/denominator
            beliefs = {}
            for name,rs in universes.items():
                mass = sum(r['weight'] for r in rs if h in r['trace'])
                if mass:
                    beliefs[name] = dict(history_probability=str(mass),posterior={
                        w:str(sum(r['weight'] for r in rs if h in r['trace'] and r['world']==w)/mass) for w in p['worlds']})
            rows.append(dict(history=encode(h),continuation=tree[h],terminal=tree[h]['kind']=='answer',
                resolved=resolved[h],logical_candidates=support[h],beliefs=beliefs,
                cost=str(costs[tree[h]['experiment']] if tree[h]['kind']=='observe' else 0),
                remaining_budget=str(F(p['budget'])-sum(costs[a] for a,_ in h)),
                transitions=[dict(history=encode(k),probability=str(v)) for k,v in edges.items()]))
        stats = {}
        for goal in ('finished','resolved'):
            hits = [(r['weight'], next((i for i,h in enumerate(r['trace']) if
                    (tree[h]['kind']=='answer' if goal=='finished' else resolved[h])), None)) for r in records]
            stats[goal] = dict(expected_steps='infinite' if any(time is None for _,time in hits)
                else str(sum(weight*time for weight,time in hits)),
                survival={str(n):str(sum(weight for weight,time in hits if time is None or time>n)) for n in range(3)})
        cost = sum(r['weight']*sum(costs[a] for a,_ in r['trace'][-1]) for r in records)
        result[m['id']] = dict(states=rows,analysis=stats,expected_cost=str(cost),weighted_atoms=len(records))
    return result


def compare_export(expected,exported):
    """Compare after aligning by history; never rely on internal state ordering."""
    assert set(expected)==set(exported['chains'])
    checked = 0
    for model,e in expected.items():
        chain = exported['chains'][model]; states = chain['states']
        expected_by_h = {history_key(s['history']):s for s in e['states']}
        actual_by_h = {history_key(s['history']):i for i,s in enumerate(states)}
        assert len(actual_by_h)==len(states) and set(expected_by_h)==set(actual_by_h)
        assert history_key(states[chain['start']]['history'])==()
        for h,i in actual_by_h.items():
            a = states[i]; b = expected_by_h[h]
            assert a['continuation']==b['continuation'],('policy',model,h)
            assert a['terminal']==chain['finished'][i]==b['terminal']
            assert a['resolved']==chain['resolved'][i]==b['resolved']
            assert {tuple(x) for x in a['logical_candidates']}=={tuple(x) for x in b['logical_candidates']}
            assert a['belief']['retained']==b['beliefs'],('belief',model,h)
            assert set(a['belief']['excluded'])==set(expected)-set(b['beliefs'])
            assert F(a['remaining_budget'])==F(b['remaining_budget'])
            assert F(chain['cost'][i])==F(b['cost'])
            for edge in b['transitions']:
                j = actual_by_h[history_key(edge['history'])]
                assert F(chain['transition'][i][j])==F(edge['probability']),('transition',model,h,j)
                checked += 1
    return checked
