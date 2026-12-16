#!/usr/bin/env python3
"""Thin skill CLI; all calculation lives in the shared project package."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from thinker.step_value import evaluate
from thinker.sequence_value import evaluate as evaluate_sequence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    problem = json.loads(args.input.read_text())
    result = evaluate_sequence(problem) if problem.get('version') == 2 else evaluate(problem)
    # Preserve existing inputs/results: use a fresh output path.
    with args.output.open('x') as output:
        output.write(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(result['status'])


if __name__ == '__main__':
    main()
