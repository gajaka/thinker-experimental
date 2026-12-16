"""Authored mathematical diagnostics; not an autonomous Thinker research run.

Rational checks are exact Python arithmetic. Matrix exponentials are numerical
illustrations. Neither constitutes a new Lean proof or a neuroscience test.
"""

from fractions import Fraction as F
from pathlib import Path
import argparse
import hashlib
import json
import platform

import numpy as np
import scipy
from scipy.linalg import expm


def mat(rows):
    return [[F(x) for x in row] for row in rows]


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def sub(a, b):
    return [[x - y for x, y in zip(u, v)] for u, v in zip(a, b)]


def norm(a):
    return max(sum(abs(x) for x in row) for row in a)


def ident(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def kernel(q, step):
    k = [[F(i == j) + step * q[i][j] for j in range(len(q))] for i in range(len(q))]
    assert all(min(row) >= 0 and sum(row) == 1 for row in k)
    return k


def variance(p, loss):
    mean = sum(x * y for x, y in zip(p, loss))
    return sum(x * (y - mean) ** 2 for x, y in zip(p, loss))


def selection(p, q, loss, eta):
    mean = sum(x * y for x, y in zip(p, loss))
    mixing = mul([p], q)[0]
    return [m - eta * x * (y - mean) for m, x, y in zip(mixing, p, loss)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path('results/markov_gradient_flow_diagnostic.json'))
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    baseline_path = root / '.build/markov-gradient-flow/baseline-hashes.json'

    q = mat([[-3, 2, 1, 0], [2, -3, 0, 1], [1, 0, -3, 2], [0, 1, 2, -3]])
    c = mat([[1, 0], [1, 0], [0, 1], [0, 1]])
    qb = mat([[-1, 1], [1, -1]])
    loss = [F(0), F(0), F(1), F(1)]
    lb = [F(0), F(1)]
    assert mul(q, c) == mul(c, qb)
    assert mul(c, [[v] for v in lb]) == [[v] for v in loss]
    p = [F(4, 5), F(1, 10), F(1, 20), F(1, 20)]
    pb = mul([p], c)[0]
    mixing_risk = mul(mul([p], q), [[v] for v in loss])[0][0]
    var = variance(p, loss)
    flow_checks = []
    for eta in [F(0), F(1), F(10)]:
        dp = selection(p, q, loss, eta)
        assert mul([dp], c)[0] == selection(pb, qb, lb, eta)
        derivative = sum(x * y for x, y in zip(dp, loss))
        assert derivative == mixing_risk - eta * var
        flow_checks.append({'eta': str(eta), 'risk_derivative': str(derivative)})

    bad = mat([[-4, 2, 2, 0], [2, -3, 0, 1], [2, 0, -4, 2], [0, 1, 2, -3]])
    averaged = mat([[-F(3, 2), F(3, 2)], [F(3, 2), -F(3, 2)]])
    assert c[0] == c[1] and mul(bad, c)[0] != mul(bad, c)[1]
    k = kernel(bad, F(1, 4))
    kb = kernel(averaged, F(1, 4))
    delta = norm(sub(mul(k, c), mul(c, kb)))
    assert delta == F(1, 4)
    power, power_b = ident(4), ident(2)
    horizon_checks = []
    for n in range(13):
        difference = sub(mul(power, c), mul(c, power_b))
        actual = norm(mul(difference, [[v] for v in lb]))
        bound = F(n) * delta / 2  # half the oscillation of lb=(0,1)
        assert norm(difference) <= n * delta
        assert actual <= bound
        horizon_checks.append({'steps': n, 'actual_loss_error': str(actual), 'bound': str(bound)})
        power, power_b = mul(power, k), mul(power_b, kb)

    # Identical coarse states need opposite actions: advance versus stop (3/8).
    future_loss = mul(k, [[v] for v in loss])
    assert future_loss[0][0] == F(1, 2) > F(3, 8) > F(1, 4) == future_loss[1][0]
    assert mul(kb, [[v] for v in lb])[0][0] == F(3, 8)

    # Blind heat flow erases class information despite entropy dissipation.
    heat = np.array([[-1., 1.], [1., -1.]])
    heat_checks = []
    for t in [0., 0.1, 0.5, 1., 3.]:
        transition = expm(t * heat)
        bayes_error = 0.5 * np.minimum(transition[0], transition[1]).sum()
        expected = (1 - np.exp(-2 * t)) / 2
        assert abs(bayes_error - expected) < 1e-13
        positive = transition[0] > 0
        relative_entropy = np.sum(transition[0, positive] * np.log(2 * transition[0, positive]))
        heat_checks.append({'time': t, 'bayes_error': float(bayes_error), 'kl_to_uniform': float(relative_entropy)})
    assert all(a['kl_to_uniform'] > b['kl_to_uniform'] for a, b in zip(heat_checks, heat_checks[1:]))
    assert all(a['bayes_error'] < b['bayes_error'] for a, b in zip(heat_checks, heat_checks[1:]))

    # A single-energy alternative: Metropolis rates and Gibbs stationary law.
    base = np.array(q, dtype=float)
    costs = np.array(loss, dtype=float)
    temperature = 0.25
    rates = np.zeros_like(base)
    for i in range(4):
        for j in range(4):
            if i != j:
                rates[i, j] = base[i, j] * min(1., np.exp(-(costs[j] - costs[i]) / temperature))
        rates[i, i] = -rates[i].sum()
    pi0 = np.full(4, .25)
    target = pi0 * np.exp(-costs / temperature)
    target /= target.sum()
    coarse_rates = np.array([[-np.exp(-4), np.exp(-4)], [1., -1.]])
    indicator = np.array(c, dtype=float)
    assert np.allclose(target[:, None] * rates, (target[:, None] * rates).T, atol=1e-14)
    assert np.max(abs(target @ rates)) < 1e-14
    assert np.max(abs(rates @ indicator - indicator @ coarse_rates)) < 1e-14

    def energy(v):
        return float(v @ costs + temperature * np.sum(v * np.log(v / pi0)))

    trajectories = []
    for initial in [np.array(p, dtype=float), np.array([.4995, .4995, .0005, .0005])]:
        samples = [initial @ expm(t * rates) for t in np.linspace(0, 4, 101)]
        energies = [energy(v) for v in samples]
        assert max(b - a for a, b in zip(energies, energies[1:])) < 1e-12
        max_gap = max(float(np.max(abs(v @ indicator - (initial @ indicator) @ expm(t * coarse_rates))))
                      for t, v in zip(np.linspace(0, 4, 101), samples))
        assert max_gap < 1e-12
        trajectories.append({'initial_risk': float(initial @ costs), 'final_risk': float(samples[-1] @ costs),
                             'initial_free_energy': energies[0], 'final_free_energy': energies[-1],
                             'max_quotient_discrepancy': max_gap})
    assert trajectories[0]['final_risk'] < trajectories[0]['initial_risk']
    assert trajectories[1]['final_risk'] > trajectories[1]['initial_risk']

    preservation = {'status': 'NOT_CHECKED', 'reason': 'No original snapshot in this workspace.'}
    if baseline_path.exists():
        baseline = json.loads(baseline_path.read_text())
        changed = [path for path, digest in baseline.items()
                   if not (root/path).is_file() or hashlib.sha256((root/path).read_bytes()).hexdigest() != digest]
        assert not changed, changed
        preservation = {'status': 'PASS', 'files': len(baseline)}
    result = {
        'status': 'PASS', 'scope': 'Authored finite-model diagnostics, not an engine run or Lean proof.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'environment': {'python': platform.python_version(), 'numpy': np.__version__, 'scipy': scipy.__version__},
        'exact': {'quotient': True, 'mixed_flow': flow_checks, 'mixing_risk_derivative': str(mixing_risk),
                  'risk_variance': str(var), 'one_step_defect': str(delta),
                  'decision_witness': {'states': [0, 1], 'same_projection': [1, 0],
                                       'advance_risks': ['1/2', '1/4'], 'stop_cost': '3/8',
                                       'preferred_actions': ['stop', 'advance']},
                  'horizon_checks': horizon_checks},
        'numerical': {'blind_diffusion': heat_checks, 'gibbs_target_risk': float(target @ costs),
                      'energy_aware_trajectories': trajectories},
        'preservation': preservation,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'output': str(args.out),
                      'half_time_bayes_error': heat_checks[2]['bayes_error'],
                      'decision_witness': result['exact']['decision_witness'],
                      'gibbs_target_risk': result['numerical']['gibbs_target_risk'],
                      'preservation': preservation}, indent=2))


if __name__ == '__main__':
    main()
