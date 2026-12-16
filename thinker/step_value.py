"""Exact one-observation decision value under a finite set of possible models.

This is an enumerative reference for deterministic decision policies, not a
learned interest score, experiment executor or multistep research planner.
The same outcome-to-answer policy must be used under every possible model.
"""
from fractions import Fraction
from itertools import product

from .research import digest, require


LIMITS = dict(worlds=8, answers=4, experiments=8, outcomes=4, models=8,
              policy_evaluations=4096, rational_bits=128)


def rational(value):
    require(type(value) in (str, int), 'Use exact rational strings or integers, not floats or booleans')
    require(len(str(value)) <= 128, 'Rational literal too long')
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError):
        raise ValueError('Invalid rational literal') from None
    require(max(result.numerator.bit_length(), result.denominator.bit_length()) <= LIMITS['rational_bits'],
            'Rational exceeds the declared size bound')
    return result


def keys(obj, expected, label):
    require(isinstance(obj, dict) and set(obj) == set(expected), 'Unexpected or missing fields: ' + label)


def identifiers(items, kind, *, empty=False):
    require(isinstance(items, list) and (empty or items) and len(items) <= LIMITS[kind], 'Invalid number of ' + kind)
    require(all(isinstance(x, str) and x.strip() and len(x) <= 100 for x in items), 'Invalid identifier: ' + kind)
    require(len(set(items)) == len(items), 'Duplicate identifier: ' + kind)
    return tuple(items)


def distribution(values, names, label):
    keys(values, names, label)
    result = {k: rational(v) for k, v in values.items()}
    require(all(v >= 0 for v in result.values()) and sum(result.values()) == 1, 'Invalid probability distribution: ' + label)
    return result


def validate(problem):
    keys(problem, ('version', 'question', 'loss_unit', 'assumptions', 'horizon',
                   'worlds', 'answers', 'loss', 'experiments', 'models'), 'problem')
    require(type(problem['version']) is int and problem['version'] == 1, 'Unsupported version')
    require(type(problem['horizon']) is int and problem['horizon'] == 1, 'Only a one-observation horizon is supported')
    require(all(isinstance(problem[k], str) and problem[k].strip() for k in ('question', 'loss_unit')), 'Question and comparable loss/cost units are required')
    require(isinstance(problem['assumptions'], list) and problem['assumptions'] and
            all(isinstance(x, str) and x.strip() for x in problem['assumptions']), 'Declare the model assumptions')
    worlds = identifiers(problem['worlds'], 'worlds')
    answers = identifiers(problem['answers'], 'answers')
    keys(problem['loss'], answers, 'loss')
    loss = {}
    for a in answers:
        keys(problem['loss'][a], worlds, 'loss row')
        loss[a] = {w: rational(v) for w, v in problem['loss'][a].items()}
        require(all(v >= 0 for v in loss[a].values()), 'Loss must be nonnegative')
    require(isinstance(problem['experiments'], list) and all(isinstance(q, dict) for q in problem['experiments']), 'Invalid experiments')
    identifiers([q.get('id') for q in problem['experiments']], 'experiments')
    experiments = {}
    for q in problem['experiments']:
        keys(q, ('id', 'cost', 'outcomes'), 'experiment')
        cost = rational(q['cost']); require(cost >= 0, 'Cost must be nonnegative')
        experiments[q['id']] = dict(cost=cost, outcomes=identifiers(q['outcomes'], 'outcomes'))
    require(isinstance(problem['models'], list) and all(isinstance(m, dict) for m in problem['models']), 'Invalid models')
    identifiers([m.get('id') for m in problem['models']], 'models', empty=True)
    models = {}
    for m in problem['models']:
        keys(m, ('id', 'prior', 'likelihood'), 'model')
        prior = distribution(m['prior'], worlds, 'prior')
        keys(m['likelihood'], experiments, 'likelihood experiments')
        likelihood = {}
        for q, spec in experiments.items():
            keys(m['likelihood'][q], worlds, 'likelihood worlds')
            likelihood[q] = {w: distribution(m['likelihood'][q][w], spec['outcomes'], 'likelihood outcomes') for w in worlds}
        models[m['id']] = dict(prior=prior, likelihood=likelihood)
    work = sum(len(answers) ** len(q['outcomes']) for q in experiments.values()) * max(1, len(models))
    require(work <= LIMITS['policy_evaluations'], 'Policy enumeration exceeds the declared work bound')
    return worlds, answers, loss, experiments, models


def evaluate(problem):
    worlds, answers, loss, experiments, models = validate(problem)
    result = dict(version=1, input_sha256=digest(problem), horizon=1,
        policy_class='deterministic common outcome-to-answer policies',
        loss_unit=problem['loss_unit'], assumptions=problem['assumptions'],
        scope='Conditional worst-case expected loss over the supplied finite models. No experiment was executed; no global stopping claim.')
    if not models:
        return dict(result, status='incomplete', reason='No probabilistic model supplied; acquire or justify model information.',
                    recommended=[], experiments={})
    stop = {a: max(sum(m['prior'][w] * loss[a][w] for w in worlds) for m in models.values()) for a in answers}
    baseline = min(stop.values())
    details = {}
    for q, spec in experiments.items():
        optimal, best = [], None
        for choices in product(sorted(answers), repeat=len(spec['outcomes'])):
            policy = dict(zip(spec['outcomes'], choices))
            risks = {name: spec['cost'] + sum(m['prior'][w] * m['likelihood'][q][w][z] * loss[policy[z]][w]
                                             for w in worlds for z in spec['outcomes']) for name, m in models.items()}
            worst = max(risks.values())
            if best is None or worst < best:
                best, optimal = worst, []
            if worst == best:
                optimal.append(dict(policy=policy, risks={name: str(v) for name, v in risks.items()}))
        details[q] = dict(worst_total_risk=str(best), net_gain=str(baseline-best),
                          policy_count=len(answers)**len(spec['outcomes']), optimal_policies=optimal)
    gain = max(Fraction(v['net_gain']) for v in details.values())
    result.update(status='computed', stop_risk=str(baseline),
                  baseline_answers=sorted(a for a in answers if stop[a] == baseline), experiments=details,
                  recommended=sorted(q for q, v in details.items() if Fraction(v['net_gain']) == gain and gain > 0),
                  conclusion='positive_one_step_gain' if gain > 0 else 'no_positive_one_step_gain')
    return result
