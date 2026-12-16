"""A finite diagnostic instrument model, authored for a scheduling experiment."""
from dataclasses import dataclass
from fractions import Fraction
from random import Random

from thinker.mdp import Action, FiniteMDP, Outcome, exact


@dataclass(frozen=True)
class State:
    candidates: tuple
    calibrated: bool = False


@dataclass(frozen=True)
class Parameters:
    setup_cost: int = 1
    read_cost: int = 1
    bit_cost: int = 1
    success: Fraction = Fraction(1)

    def __post_init__(self):
        if any(type(x) is not int or x < 0 for x in (self.setup_cost, self.read_cost, self.bit_cost)):
            raise ValueError('Costs must be nonnegative integers')
        if not 0 <= exact(self.success) <= 1:
            raise ValueError('Invalid read success probability')
        object.__setattr__(self, 'success', exact(self.success))


INITIAL = State(tuple(range(8)))


def transition(state, action, observation):
    """Observation semantics independent of the DP kernel builder."""
    if action == 'calibrate' and observation == 'ready' and not state.calibrated:
        return State(state.candidates, True)
    if action.startswith('bit:') and action in ('bit:0', 'bit:1', 'bit:2') and observation in ('0', '1'):
        bit = int(action[-1])
        candidates = tuple(x for x in state.candidates if ((x >> bit) & 1) == int(observation))
        if candidates and candidates != state.candidates:
            return State(candidates, state.calibrated)
    if action == 'read' and state.calibrated:
        if observation == 'failure':
            return state
        if observation in tuple('value:%d' % x for x in state.candidates):
            return State((int(observation.split(':')[1]),), True)
    raise ValueError('Observation is impossible or action is not applicable')


def build_model(params=Parameters()):
    """Uniform posterior on remaining configurations; independent read failures."""
    pending, losses, actions = [INITIAL], {}, {}
    while pending:
        s = pending.pop()
        if s in losses:
            continue
        losses[s] = len(s.candidates) - 1
        choices = {}
        if len(s.candidates) > 1:
            for bit in range(3):
                groups = [tuple(x for x in s.candidates if (x >> bit) & 1 == b) for b in (0, 1)]
                if all(groups):
                    choices['bit:%d' % bit] = Action(params.bit_cost, tuple(
                        Outcome(Fraction(len(g), len(s.candidates)), State(g, s.calibrated), str(b))
                        for b, g in enumerate(groups)))
            if not s.calibrated:
                choices['calibrate'] = Action(params.setup_cost, (Outcome(Fraction(1), State(s.candidates, True), 'ready'),))
            else:
                outcomes = [Outcome(params.success / len(s.candidates), State((x,), True), 'value:%d' % x)
                    for x in s.candidates if params.success > 0]
                if params.success < 1:
                    outcomes.append(Outcome(1 - params.success, s, 'failure'))
                choices['read'] = Action(params.read_cost, tuple(outcomes))
        actions[s] = choices
        pending.extend(o.target for a in choices.values() for o in a.outcomes)
    return FiniteMDP(losses, actions)


class Instrument:
    """Executor-only simulator: neither hidden value nor RNG goes to the planner."""
    def __init__(self, hidden, params, seed=0):
        if type(hidden) is not int or hidden not in range(8):
            raise ValueError('Hidden configuration must be in 0..7')
        self.hidden, self.params, self.seed = hidden, params, seed

    def observe(self, action, step):
        if action == 'calibrate':
            return 'ready'
        if action.startswith('bit:'):
            return str((self.hidden >> int(action[-1])) & 1)
        if action == 'read':
            p = self.params.success
            # Reproducible across process restarts, with exact rational sampling.
            rng = Random('%s:%d' % (self.seed, step))
            return 'value:%d' % self.hidden if rng.randrange(p.denominator) < p.numerator else 'failure'
        raise ValueError('Unknown instrument action')
