"""Authored controls, not fitted probabilities or measured hardware results."""
import copy
from fractions import Fraction


def model(name, accuracy):
    def sensor(p):
        p = Fraction(p)
        return {'fast': {'pass': str(p), 'fail': str(1-p)},
                'slow': {'pass': str(1-p), 'fail': str(p)}}
    return dict(id=name, prior={'fast': '1/2', 'slow': '1/2'},
        likelihood={'quick_check': sensor(accuracy), 'reference_check': sensor('4/5'),
                    'unrelated_check': sensor('1/2')})


def cases():
    base = dict(version=1, horizon=1,
        question='Which one observation most reduces worst-case expected decision loss before choosing a deployment answer?',
        loss_unit='declared decision-loss units',
        assumptions=['Authored symmetric control: fast/slow are the only possible worlds.',
                     'Loss 10 for the wrong answer, zero for the correct one; measurement cost is in the same units.',
                     'Probabilities are declared for a methodological test, not measured or learned.',
                     'Exactly one observation, then one deterministic answer; the true model must be among the supplied models.'],
        worlds=['fast', 'slow'], answers=['use_A', 'use_B'],
        loss={'use_A': {'fast': 0, 'slow': 10}, 'use_B': {'fast': 10, 'slow': 0}},
        experiments=[dict(id='quick_check', cost=1, outcomes=['pass', 'fail']),
                     dict(id='reference_check', cost='3/2', outcomes=['pass', 'fail']),
                     dict(id='unrelated_check', cost='1/4', outcomes=['pass', 'fail'])],
        models=[model('nominal', '9/10')])
    result = {'known_model': base}
    uncertain = copy.deepcopy(base); uncertain['models'].append(model('degraded', '3/5'))
    result['uncertain_accuracy'] = uncertain
    ambiguous = copy.deepcopy(base); ambiguous['models'].append(model('reversed_quick_signal', '1/10'))
    result['unknown_orientation'] = ambiguous
    missing = copy.deepcopy(base); missing['models'] = []
    result['missing_models'] = missing
    return result
