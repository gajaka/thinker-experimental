"""Declared research controls: which of two methods is reliable is unknown."""
from copy import deepcopy
from fractions import Fraction as F


def problem(calibration_accuracy='9/10', calibration_cost='1/4', *, known=False, budget='2'):
    def signal(p):
        p = F(p)
        return {'fast':{'pass':str(p),'fail':str(1-p)},'slow':{'pass':str(1-p),'fail':str(p)}}
    def model(name, trusted):
        p=F(calibration_accuracy)
        calibration={w:{'A':str(p if trusted=='A' else 1-p),'B':str(1-p if trusted=='A' else p)} for w in ('fast','slow')}
        return dict(id=name, prior={'fast':'1/2','slow':'1/2'}, likelihood={
            'calibrate':calibration,'probe_A':signal('9/10' if trusted=='A' else '1/2'),
            'probe_B':signal('9/10' if trusted=='B' else '1/2'),'reference':signal('4/5')})
    return dict(version=2,horizon=2,budget=budget,
        observation_semantics='independent_given_world_and_fixed_model',
        question='Which sequence of observations is worth pursuing before answering the target question?',
        loss_unit='declared decision-loss units',
        assumptions=['Finite authored controls, not fitted reliability or hardware measurements.',
            'The physical world and unknown model remain fixed during one episode.',
            'Different observations are independent conditional on world and model.',
            'The loss and costs are explicit preferences; they do not define all scientific interestingness.'],
        worlds=['fast','slow'],answers=['deploy_candidate','keep_alternative'],
        loss={'deploy_candidate':{'fast':0,'slow':10},'keep_alternative':{'fast':10,'slow':0}},
        experiments=[dict(id='calibrate',cost=calibration_cost,outcomes=['A','B']),
            dict(id='probe_A',cost='1/2',outcomes=['pass','fail']),dict(id='probe_B',cost='1/2',outcomes=['pass','fail']),
            dict(id='reference',cost=1,outcomes=['pass','fail'])],
        models=[model('A_reliable','A')] if known else [model('A_reliable','A'),model('B_reliable','B')],
        research=dict(goal='Find observations that improve a justified answer and guide the next research step.',
            target_question='Is candidate A fast enough for the declared deployment task?',
            purposes=dict(calibrate='Investigate which inexpensive method is reliable on a known control; this may change the next investigation.',
                probe_A='Investigate the deployment question with method A.',probe_B='Investigate the deployment question with method B.',
                reference='Investigate the deployment question with the more costly reference method.')))


def cases():
    return dict(informative=problem(),uninformative=problem('1/2'),
                expensive=problem(calibration_cost=3,budget=4),known_method=problem(known=True),
                tight_budget=problem(budget='1/2'),perfect_calibration=problem(1))


def family():
    # Frozen before measurement: every combination, including ties and failures.
    return {f'p{p.replace("/","-")}_c{c.replace("/","-")}_b{b}':problem(p,c,budget=b)
            for p in ('1/2','3/4','9/10','1') for c in ('0','1/4','1','3') for b in ('1','2','4')}
