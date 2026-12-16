#!/usr/bin/env python3
"""Independent finite-fiber oracle against the compiled Lean interface checker."""
import argparse
import copy
import hashlib
import itertools
import json
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / '.lake/build/bin/thinker_repair'


def call(request):
    p = subprocess.run([str(EXE)], input=json.dumps(request), capture_output=True, text=True, timeout=20)
    response = json.loads(p.stdout)
    assert p.returncode == (2 if response.get('status') == 'invalid_request' else 0), p.stderr
    return response


def groups(rows, columns):
    result = {}
    for row in rows:
        result.setdefault(tuple(row['features'][i] for i in columns), set()).add(row['target'])
    return result


def check(request):
    result = call(request)
    assert result.get('status') != 'invalid_request', result
    expected = all(len(v) == 1 for v in groups(request['rows'], request['columns']).values())
    assert result['sufficient'] == expected
    assert result['binding'] == request['binding'] and result['columns'] == request['columns']
    if expected:
        assert result['witness'] is None and result['witness_valid'] is None
    else:
        rows = {row['id']: row for row in request['rows']}
        a, b = (rows[i] for i in result['witness'])
        assert tuple(a['features'][i] for i in request['columns']) == tuple(b['features'][i] for i in request['columns'])
        assert a['target'] != b['target'] and result['witness_valid'] is True
        proposal = dict(request, mode='propose', witnesses=[result['witness']])
        got = call(proposal)
        expected_extensions = []
        for i in range(request['width']):
            if i not in request['columns'] and a['features'][i] != b['features'][i]:
                expected_extensions.append(request['columns'] + [i])
        assert got['candidates'] == expected_extensions
        assert got['status'] == 'unproved_proposals'
        return 1
    return 0


def main(out):
    rng = random.Random(20261113)
    cases, proposals = 0, 0
    for _ in range(100):
        width = rng.randrange(1, 7)
        rows = [dict(id=str(i), features=[rng.randrange(3) for _ in range(width)], target=rng.randrange(4))
                for i in range(rng.randrange(1, 15))]
        columns = [i for i in range(width) if rng.choice([False, True])]
        r = dict(schema='thinker-interface-repair-v1', binding='independent-software-test', mode='check',
                 width=width, rows=rows, columns=columns, witnesses=[], bound=10)
        proposals += check(r); cases += 1
    # Every Boolean target and feature map on three distinct worlds.
    for feature in itertools.product(range(2), repeat=3):
        for target in itertools.product(range(2), repeat=3):
            r = dict(schema='thinker-interface-repair-v1', binding='exhaustive-three-world-test', mode='check',
                width=1, rows=[dict(id=str(i), features=[feature[i]], target=target[i]) for i in range(3)],
                columns=[0], witnesses=[], bound=1)
            proposals += check(r); cases += 1
    invalid = [dict(r, columns=[1]), dict(r, columns=[0,0]), dict(r, rows=[]),
               dict(r, width=0), dict(r, mode='invent'), dict(r, witnesses=[['0','missing']]),
               dict(r, witnesses=[['0','0']]), dict(r, extra='not permitted')]
    duplicate = copy.deepcopy(r); duplicate['rows'][1]['id'] = '0'; invalid.append(duplicate)
    wrong_width = copy.deepcopy(r); wrong_width['rows'][0]['features'] = []; invalid.append(wrong_width)
    for request in invalid:
        assert call(request)['status'] == 'invalid_request'
    result = dict(status='PASS', differential_checks=cases, proposal_checks=proposals,
        rejection_checks=len(invalid), executable_sha256=hashlib.sha256(EXE.read_bytes()).hexdigest(),
        oracle='Independent Python grouping by feature tuple; no import of Thinker adapter or Lean evaluator.',
        scope='Executable correspondence on generated finite inputs, distinct from Lean proofs.')
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    main(parser.parse_args().out.resolve())
