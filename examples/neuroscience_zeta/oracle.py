"""Independent exact decision enumeration and held-out scoring; no Thinker imports."""
from fractions import Fraction as F
from itertools import product


def enumerate_risks(problem):
    answers = sorted(problem['answers']); worlds = problem['worlds']
    baseline = min(max(sum(F(m['prior'][w])*F(problem['loss'][a][w]) for w in worlds)
                       for m in problem['models']) for a in answers)
    result = {}
    for q in problem['experiments']:
        table = []
        for labels in product(answers, repeat=len(q['outcomes'])):
            response = dict(zip(q['outcomes'], labels)); by_model = {}
            for model in problem['models']:
                atoms = [F(model['prior'][w])*F(model['likelihood'][q['id']][w][z])*
                         F(problem['loss'][response[z]][w])
                         for w,z in product(worlds, q['outcomes'])]
                by_model[model['id']] = str(sum(atoms)+F(q['cost']))
            table.append(dict(policy=response, risks=by_model,
                              worst=str(max(map(F, by_model.values())))))
        minimum = min(F(r['worst']) for r in table)
        result[q['id']] = dict(worst_total_risk=str(minimum), net_gain=str(baseline-minimum),
                              policies=[r for r in table if F(r['worst']) == minimum], all_policies=table)
    return dict(stop_risk=str(baseline), experiments=result)


def compare(value, expected):
    assert value['stop_risk'] == expected['stop_risk']
    for action, e in expected['experiments'].items():
        actual = value['experiments'][action]
        for key in ('worst_total_risk', 'net_gain'): assert actual[key] == e[key]
        assert actual['optimal_policies'] == [dict(policy=p['policy'],risks=p['risks']) for p in e['policies']]


def score(rows, action, policy, cost):
    mistakes = {w:sum(policy[r['values'][action][w]] != w for r in rows)
                for w in ('baseline','stimulus')}
    paired = [sum(policy[r['values'][action][w]] != w for w in ('baseline','stimulus')) for r in rows]
    error = F(sum(mistakes.values()), 2*len(rows))
    return dict(trials=len(rows), epochs=2*len(rows), errors=mistakes,
                paired_trial_errors=paired, balanced_error=str(error),
                total_risk=str(error+F(cost)), net_gain=str(F(1,2)-error-F(cost)))
