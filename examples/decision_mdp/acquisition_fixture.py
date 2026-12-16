"""Authored four-hypothesis cost contrast, explicitly not a published benchmark."""
from fractions import Fraction
from thinker.acquisition import AcquisitionProblem
from thinker.observation_design import Sensor


def cost_contrast():
    hypotheses = ('00', '01', '10', '11')
    baseline = {q: {h: 'same' for h in hypotheses} for q in ('q0', 'q1')}
    sensors = (
        Sensor('cheap', Fraction(1), True,
               {q: {h: h[i] for h in hypotheses} for i, q in enumerate(baseline)}),
        Sensor('direct', Fraction(2), True,
               {q: {h: h for h in hypotheses} for q in baseline}),
    )
    return AcquisitionProblem(baseline, sensors, dict.fromkeys(hypotheses, Fraction(1, 4)), 5, 2)
